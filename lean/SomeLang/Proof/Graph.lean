import SomeLang.Mir

/-!
An extra check for missing loop annotations. It only inspects intraprocedural
edges. The proof rules execute the actual call and check the callee's result.
-/

namespace SomeLang.Proof

private abbrev Graph := List (Nat × List Nat)

private def edges (body : Body) : Graph :=
  body.blocks.zipIdx.map fun (b, i) => (i, b.term.successors)

/-- Remove sinks until only cycles and their predecessors remain. -/
private def peel : Nat → Graph → Graph
  | 0, graph => graph
  | n + 1, graph =>
    let remaining := graph.filter fun node =>
      node.2.any fun next => graph.any fun other => other.1 == next
    if remaining.length == graph.length then graph else peel n remaining

private def residual (graph : Graph) (cuts : List Nat) : Graph :=
  let rest := graph.filter fun (i, _) => !cuts.contains i
  peel rest.length rest

/-- The cuts cover a body when every cycle visits at least one listed block. -/
def covers (body : Body) (cuts : List Nat) : Bool :=
  let size := body.blocks.length
  let valid := fun i => i < size
  let graph := edges body
  valid body.entry && cuts.all valid && graph.all (fun (_, edges) => edges.all valid) &&
    (residual graph cuts).isEmpty

/-- Report a block on an uncovered cycle. Each surviving block has a
surviving successor. Following one deterministic successor per block
for the size of the graph skips any prefix that leads into a cycle. -/
def uncoveredCycle? (body : Body) (cuts : List Nat) : Option Nat := do
  let live := residual (edges body) cuts
  let first ← live.head?
  live.foldlM (fun i _ => do
    let targets ← live.lookup i
    targets.find? fun j => (live.lookup j).isSome) first.1

def uncoveredPoint? (p : Program) (cuts : List Nat) : Option Point := do
  let body ← p.bodies[p.entry]?
  let block ← uncoveredCycle? body cuts
  return ⟨p.entry, block, 0⟩

private def closed (inside : Nat → Prop) (graph : Graph) : Prop :=
  ∀ i, inside i → ∃ targets, (i, targets) ∈ graph ∧ ∃ j ∈ targets, inside j

private theorem peel_closed {inside : Nat → Prop} {graph : Graph}
    (keeps : closed inside graph) (n : Nat) : closed inside (peel n graph) := by
  induction n generalizing graph with
  | zero => exact keeps
  | succ n ih =>
    simp only [peel]
    split
    · exact keeps
    apply ih
    intro i hi
    obtain ⟨ts, row, j, edge, hj⟩ := keeps i hi
    obtain ⟨us, other, _⟩ := keeps j hj
    refine ⟨ts, List.mem_filter.mpr ⟨row, ?_⟩, j, edge, hj⟩
    exact List.any_eq_true.mpr ⟨j, edge, List.any_eq_true.mpr ⟨(j, us), other, by simp⟩⟩

/-- Every nonempty set of blocks with an internal successor at each block
contains a cut. In particular, take the set of blocks on any directed cycle. -/
theorem covers_intersects {body : Body} {cuts : List Nat} (check : covers body cuts = true)
    (inside : Nat → Prop) (nonempty : ∃ i, inside i)
    (step : ∀ i, inside i →
      ∃ b, body.blocks[i]? = some b ∧ ∃ j ∈ b.term.successors, inside j) :
    ∃ i ∈ cuts, inside i := by
  by_cases hit : ∃ i ∈ cuts, inside i
  · exact hit
  let rest := (edges body).filter fun (i, _) => !cuts.contains i
  have keeps : closed inside rest := by
    intro i hi
    obtain ⟨b, lookup, succ⟩ := step i hi
    have outside : i ∉ cuts := fun mem => hit ⟨i, mem, hi⟩
    refine ⟨b.term.successors, List.mem_filter.mpr ⟨?_, by simp [outside]⟩, succ⟩
    exact List.mem_map.mpr ⟨(b, i), List.mk_mem_zipIdx_iff_getElem?.mpr lookup, rfl⟩
  have empty : peel rest.length rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp check).2
  obtain ⟨i, hi⟩ := nonempty
  obtain ⟨_, mem, _⟩ := peel_closed keeps rest.length i hi
  simp [empty] at mem

private theorem surviving_row {n : Nat} {graph : Graph} (enough : graph.length ≤ n)
    {i : Nat} {ts : List Nat} (row : (i, ts) ∈ peel n graph) :
    (i, ts) ∈ graph ∧ ∃ j ∈ ts, ∃ us, (j, us) ∈ peel n graph := by
  induction n generalizing graph with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    simp [peel, empty] at row
  | succ n ih =>
    simp only [peel] at row ⊢
    split at row <;> rename_i same
    · rw [ite_eq_left same]
      have kept := List.length_filter_eq_length_iff.mp (eq_of_beq same) (i, ts) row
      obtain ⟨j, edge, found⟩ := List.any_eq_true.mp kept
      obtain ⟨⟨k, us⟩, other, eq⟩ := List.any_eq_true.mp found
      have : k = j := eq_of_beq eq
      subst k
      exact ⟨row, j, edge, us, other⟩
    · rw [ite_eq_right same]
      have smaller := Nat.lt_of_le_of_ne (List.length_filter_le _ graph)
        (fun e => same (beq_of_eq e))
      obtain ⟨orig, step⟩ := ih (by omega) row
      exact ⟨(List.mem_filter.mp orig).1, step⟩

/-- The check accepts every well-formed graph that has no cycle outside
the specified cuts. A surviving row would provide such a cycle. -/
theorem covers_of_intersects {body : Body} {cuts : List Nat}
    (entry : body.entry < body.blocks.length)
    (valid : ∀ i ∈ cuts, i < body.blocks.length)
    (targets : ∀ b ∈ body.blocks, ∀ j ∈ b.term.successors, j < body.blocks.length)
    (hits : ∀ inside : Nat → Prop, (∃ i, inside i) →
      (∀ i, inside i → ∃ b, body.blocks[i]? = some b ∧ ∃ j ∈ b.term.successors, inside j) →
      ∃ i ∈ cuts, inside i) : covers body cuts = true := by
  let rest := (edges body).filter fun (i, _) => !cuts.contains i
  let inside := fun i => ∃ ts, (i, ts) ∈ peel rest.length rest
  have survives {i ts} (row : (i, ts) ∈ peel rest.length rest) :=
    surviving_row (Nat.le_refl _) row
  have empty : peel rest.length rest = [] := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨⟨i, ts⟩, row⟩ := List.exists_mem_of_ne_nil _ bad
    have step : ∀ i, inside i →
        ∃ b, body.blocks[i]? = some b ∧ ∃ j ∈ b.term.successors, inside j := by
      rintro i ⟨ts, row⟩
      obtain ⟨mem, next⟩ := survives row
      obtain ⟨⟨b, k⟩, atK, eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
      cases eq
      exact ⟨b, List.mk_mem_zipIdx_iff_getElem?.mp atK, next⟩
    obtain ⟨j, cut, us, live⟩ := hits inside ⟨i, ts, row⟩ step
    have notCut := (List.mem_filter.mp (survives live).1).2
    simp [cut] at notCut
  unfold covers
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.isEmpty_iff.mpr empty⟩
  simp only [Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨entry, valid⟩, ?_⟩
  rintro _ h
  obtain ⟨⟨b, i⟩, atI, rfl⟩ := List.mem_map.mp h
  exact targets b (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atI))

-- Compute each body once per depth. Add the cost once per call site.
-- A callable selects one of its targets, so take the largest target cost.
private def costs (p : Program) : Nat → List Nat
  | 0 => []
  | depth + 1 =>
    let previous := costs p depth
    p.bodies.map fun b =>
      b.blocks.foldl (fun total block =>
        let cost := block.term.callees.foldl (fun n i => max n (previous[i]?.getD 0)) 0
        total + 1 + cost) 0

/-- Cost in blocks for one acyclic visit through the call graph.
A recursive call can need a contract or a separate induction. Reaching this
bound without an exit or a cut makes the generated obligation false. -/
def blockBound (p : Program) (depth body : Nat) : Nat :=
  (costs p depth)[body]?.getD 0

end SomeLang.Proof
