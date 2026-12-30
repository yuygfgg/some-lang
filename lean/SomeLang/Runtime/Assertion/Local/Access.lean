import SomeLang.Runtime.Assertion.Local.State

/-! Reads and cleanup of scalar frame slots outside every loan. -/
namespace SomeLang.Runtime.Assertion.Local

variable {α β : Type}

theorem bind_eval (op : Eval α) (k : α → Eval β) (s : State) :
    (op >>= k) s = match op s with
    | .ok (x, t) => k x t
    | .error fault => .error fault := by
  show Except.bind (op s) _ = _
  cases op s <;> rfl

theorem pure_eval (x : α) (s : State) : (pure x : Eval α) s = .ok (x, s) := rfl

theorem get_eval (s : State) : (get : Eval State) s = .ok (s, s) := rfl

theorem modify_eval (f : State → State) (s : State) : (modify f : Eval Unit) s = .ok ((), f s) := rfl

theorem forIn_skip (s : State) (xs : List α) (a : β) (f : α → β → Eval (ForInStep β))
    (skip : ∀ x ∈ xs, f x a s = .ok (.yield a, s)) :
    forIn xs a f s = .ok (a, s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, bind_eval, skip x (by simp)]
    exact ih fun y h => skip y (List.mem_cons_of_mem _ h)

def Plain (s : State) (k : Nat) : Prop :=
  ∃ c, s.cells.get? k = some c ∧ (c.value = none ∨ ∃ v, c.value = some (.scalar v))

def Free (s : State) (k : Nat) : Prop :=
  ∀ g ∈ s.loans, k ∉ g.target ∧ k ∉ g.addresses

variable {s : State} {k : Nat} {roots : List Nat}

private theorem collect_plain (kind : Footprint) (plain : ∀ i ∈ roots, Plain s i)
    {budget : Nat} (fits : roots.length ≤ budget) (acc : List Nat) :
    collect s kind budget roots acc ∅ = .ok (acc.reverse ++ roots) := by
  induction roots generalizing budget acc with
  | nil => simp [collect]
  | cons k ks ih =>
    cases budget with
    | zero => simp at fits
    | succ n =>
      obtain ⟨c, lookup, val⟩ := plain k (by simp)
      have noChildren : collectChildren s kind k ∅ c.value = ([], ∅) := by
        rcases val with empty | ⟨x, scalar⟩ <;> simp [*, collectChildren, children]
      rw [collect, lookup]
      simp only [noChildren, ite_self, List.nil_append]
      rw [ih (fun j h => plain j (List.mem_cons_of_mem _ h)) (by simpa using fits)]
      simp

theorem footprint_plain (kind : Footprint) (plain : ∀ i ∈ roots, Plain s i)
    (fits : roots.length ≤ s.cells.size) : footprint kind roots s = .ok (roots, s) := by
  simp only [footprint, bind_eval, get_eval, collect_plain kind plain fits, List.reverse_nil,
    List.nil_append]
  rfl

theorem access (plain : Plain s k) (free : Free s k) (pos : 0 < s.cells.size) (write : Bool) :
    checkAccess k write [] s = .ok ((), s) := by
  have region := footprint_plain .inlineCells (roots := [k]) (by simpa) pos
  simp only [checkAccess, bind_eval, get_eval]
  split
  · rfl
  simp only [bind_eval, region]
  rw [forIn_skip]
  · rfl
  intro g mem
  simp [intersects, (free g mem).1]
  rfl

theorem relocate (plain : Plain s k) (free : Free s k) (pos : 0 < s.cells.size) :
    checkRelocation [k] [] s = .ok ((), s) := by
  have region := footprint_plain .relocation (roots := [k]) (by simpa) pos
  simp only [checkRelocation, bind_eval, get_eval]
  split
  · rfl
  simp only [bind_eval, region]
  split
  · rename_i any
    obtain ⟨g, mem, hit⟩ := List.any_eq_true.mp any
    simp [intersects, (free g mem).2] at hit
  · rfl

theorem cleanup (plain : ∀ i ∈ roots, Plain s i) (free : ∀ i ∈ roots, Free s i)
    (fits : roots.length ≤ s.cells.size) : checkCleanup roots [] s = .ok ((), s) := by
  have region := footprint_plain .owned plain fits
  simp only [checkCleanup, tree, bind_eval, get_eval]
  split
  · rfl
  simp only [bind_eval, region]
  split
  · rename_i any
    obtain ⟨g, mem, hit⟩ := List.any_eq_true.mp any
    have no : ∀ i ∈ roots, i ∉ g.target ∧ i ∉ g.addresses := fun i h => free i h g mem
    simp [intersects] at hit
    grind
  · rfl

private theorem regions (plain : ∀ i ∈ roots, Plain s i) (pos : 0 < s.cells.size) :
    (roots.mapM fun root => do
      let cells ← tree [root]
      pure (root, cells, holdersIn s cells)) s =
    .ok (roots.map (fun k => (k, [k], holdersIn s [k])), s) := by
  induction roots with
  | nil => rfl
  | cons i is ih =>
    have head : tree [i] s = .ok ([i], s) := footprint_plain .owned (roots := [i]) (by simpa using plain i (by simp)) pos
    simp only [List.mapM_cons, bind_eval, head,
      ih (fun k h => plain k (List.mem_cons_of_mem _ h)), pure_eval, List.map_cons]

theorem order (plain : ∀ i ∈ roots, Plain s i) (free : ∀ i ∈ roots, Free s i)
    (pos : 0 < s.cells.size) (reverse : Bool) :
    cleanupOrder roots reverse s = .ok ((if reverse then roots.reverse else roots), s) := by
  simp only [cleanupOrder, bind_eval, get_eval]
  split
  · rfl
  simp only [bind_eval, regions plain pos]
  rw [forIn_skip]
  · cases roots <;> rfl
  intro g _
  let grants := s.loans.filter fun parent => (ancestors s.loans [g.id]).contains parent.id
  have missing : ((roots.map fun k => (k, [k], holdersIn s [k])).filter fun r =>
      grants.any fun grant =>
        intersects r.2.1 grant.target || intersects r.2.1 grant.addresses) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry present
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp present
    intro hit
    obtain ⟨grant, mem, hit⟩ := List.any_eq_true.mp hit
    have absent := free k inside grant (List.mem_filter.mp mem).1
    simp [intersects, absent] at hit
  rw [missing]
  split <;> rfl

end SomeLang.Runtime.Assertion.Local
