import SomeLang.Runtime.Assertion.Local.Cells

/-! Prove that the actual cleanup queue drains within the runtime budget. -/

namespace SomeLang.Runtime.Assertion.Local
open Extensions (hooks)

variable {c : Scope} {b pc i a : Nat} {ty : Ty} {x : Value} {xs ys zs : List Cell}
  {ws next : List Work} {n : Nat}

inductive Drains (c : Scope) (b pc : Nat) : List Cell → List Work → Nat → List Cell → Prop
  | advance (xs : List Cell) : Drains c b pc xs [.advance] 1 xs
  | step {w : Work} {ws next : List Work} {xs ys zs : List Cell} {n : Nat}
      (go : runWork hooks (c.state b pc xs (w :: ws)) = .ok (true, c.state b pc ys next))
      (rest : Drains c b pc ys next n zs) : Drains c b pc xs (w :: ws) (n + 1) zs

namespace Drains

theorem pending (h : Drains c b pc xs ws n ys) : ws.isEmpty = false := by
  cases h <;> rfl

private theorem sequence (h : Drains c b pc xs ws n ys)
    (act : Nat → Option Bool × Unit → Eval (ForInStep (Option Bool × Unit)))
    (last : ∀ i xs, act i (none, ()) (c.state b pc xs [.advance]) =
      .ok (.done (some true, ()), c.state b (pc + 1) xs))
    (step : ∀ i xs ws ys next, next.isEmpty = false →
      runWork hooks (c.state b pc xs ws) = .ok (true, c.state b pc ys next) →
      act i (none, ()) (c.state b pc xs ws) = .ok (.yield (none, ()), c.state b pc ys next))
    (ids : List Nat) (enough : n ≤ ids.length) :
    forIn ids (none, ()) act (c.state b pc xs ws) = .ok ((some true, ()), c.state b (pc + 1) ys) := by
  induction h generalizing ids with
  | advance =>
    cases ids with
    | nil => simp at enough
    | cons => rw [List.forIn_cons, bind_eval, last]; rfl
  | step go rest ih =>
    cases ids with
    | nil => simp at enough
    | cons i ids =>
      rw [List.forIn_cons, bind_eval, step _ _ _ _ _ rest.pending go]
      exact ih ids (by simpa using enough)

theorem complete (h : Drains c b pc xs ws n ys)
    (budget : n ≤ ws.length + 3 * (c.state b pc xs ws).cells.size + (c.state b pc xs ws).allocations.size) :
    flush hooks (c.state b pc xs ws) = .ok (true, c.state b (pc + 1) ys) := by
  simp only [flush, bind_eval, get_eval, head, h.pending, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range']
  rw [h.sequence]
  · rfl
  · intro i cells
    have last : runWork hooks (c.state b pc cells [.advance]) =
        .ok (true, c.state b (pc + 1) cells) := rfl
    simp only [bind_eval, last, get_eval, ↓reduceIte]
    simp [Scope.state, pure_eval]
  · intro i as tasks bs jobs cont go
    simp only [bind_eval, go, get_eval, ↓reduceIte]
    simp [Scope.state, cont, pure_eval]
  · simpa [Std.Legacy.Range.size]

private theorem pop (ws next : List Work) :
    updateTop (fun f => { f with work := next }) (c.state b pc xs ws) =
      .ok ((), c.state b pc xs next) := rfl

theorem push (more : List Work) :
    enqueue more (c.state b pc xs ws) = .ok ((), c.state b pc xs (more ++ ws)) := rfl

private theorem emptyQueue (tail : List Work) :
    queueRoots [] [] false tail (c.state b pc xs ws) =
      .ok ((), c.state b pc xs (tail ++ ws)) := by
  simp [queueRoots, cleanupOrder, List.filterM, List.filterAuxM, bind_eval, get_eval,
    push, pure_eval]

theorem clear (ok : c.Safe) (h : xs[i]? = some (slot a ty (some x))) (simple : Scope.scalarType ty)
    (rest : Drains c b pc (xs.set i (slot a ty none)) ws n ys) :
    Drains c b pc xs (.visit (c.base + i) [] :: ws) (n + 3) ys := by
  apply step (ys := xs) (next := .components (c.base + i) [] :: ws)
  · have regular : (c.state b pc xs ws).isDropReceiver (c.base + i) = false := by
      simp [State.isDropReceiver, show (c.state b pc xs ws).program = c.initial.program from rfl,
        Scope.lookup h, slot, ok.plain ty simple]
    simp only [runWork, head, bind_eval, pop]
    simp [visit, bind_eval, lookup h, get_eval, regular, slot, push, pure_eval]
    simp [Scope.state, ok.plain ty simple, pure_eval]
  apply step (ys := xs) (next := .finish (c.base + i) [] :: ws)
  · simp only [runWork, head, bind_eval, pop]
    simp only [components, bind_eval, read_value h, List.isEmpty_nil, ↓reduceIte, pure_eval, emptyQueue]
    rfl
  apply step _ rest
  simp only [runWork, head, bind_eval, pop]
  simp only [finish, bind_eval, take_value h, pure_eval]

theorem install (ok : c.Safe) (hi : i < c.width) (h : xs[i]? = some (slot a ty none))
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x) :
    Drains c b pc xs [.install (c.base + i) (.scalar x) [], .advance] 2
      (xs.set i (slot a ty (some x))) := by
  apply step _ (advance _)
  simp only [runWork, head, bind_eval, pop, install_value ok hi h false simple fits, pure_eval]

end Drains

def active (xs : List Cell) (i : Nat) : Bool :=
  xs[i]?.any fun c => c.live && c.value.isSome

def addresses (c : Scope) (is : List Nat) : List Nat := is.map (c.base + ·)

private theorem filter_aux {is : List Nat} (inside : ∀ i ∈ is, i < xs.length) (acc : List Nat) :
    List.filterAuxM (m := Eval) (fun id => do
      let v ← cell id
      pure (v.live && v.value.isSome)) (addresses c is) acc (c.state b pc xs ws) =
      .ok ((addresses c (is.filter (active xs))).reverse ++ acc, c.state b pc xs ws) := by
  induction is generalizing acc with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, tail⟩ := List.forall_mem_cons.mp inside
    have got := List.getElem?_eq_getElem hi
    rw [show addresses c (i :: is) = (c.base + i) :: addresses c is by rfl]
    simp only [List.filterAuxM, bind_eval, lookup got, pure_eval, List.filter_cons, active, got,
      Option.any_some]
    rw [ih tail]
    split <;> simp_all [addresses]

theorem queue (ok : c.Safe) {is : List Nat}
    (valid : ∀ i ∈ is, i < c.width ∧ ∃ a ty v, xs[i]? = some (slot a ty v))
    (fits : is.length ≤ c.width) (pos : 0 < c.width) (reverse : Bool) (tail : List Work) :
    let roots := addresses c (is.filter (active xs))
    let order := if reverse then roots.reverse else roots
    queueRoots (addresses c is) [] reverse tail (c.state b pc xs) =
      .ok ((), c.state b pc xs ((order.map (fun id => Work.visit id [])) ++ tail)) := by
  have inside : ∀ i ∈ is, i < xs.length := by
    intro j mem
    obtain ⟨_, a, ty, v, h⟩ := valid j mem
    exact (List.getElem?_eq_some_iff.mp h).choose
  let roots := addresses c (is.filter (active xs))
  have isolated : ∀ id ∈ roots, Plain (c.state b pc xs) id ∧ Free (c.state b pc xs) id := by
    intro id h
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, a, ty, v, got⟩ := valid i (List.mem_filter.mp mem).1
    exact ⟨plain got, free ok hi⟩
  have bound : roots.length ≤ (c.state b pc xs).cells.size := by
    rw [show roots.length = (is.filter (active xs)).length by simp [roots, addresses]]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans fits (Scope.large ok))
  have first := cleanup (fun i h => (isolated i h).1) (fun i h => (isolated i h).2) bound
  have second := order (fun i h => (isolated i h).1) (fun i h => (isolated i h).2)
    (Nat.lt_of_lt_of_le pos (Scope.large ok)) reverse
  simp only [queueRoots, List.filterM, bind_eval, filter_aux inside, List.append_nil, List.reverse_reverse, pure_eval]
  dsimp only [roots] at first second
  split <;> simp only [bind_eval, first, second, Drains.push, List.append_nil]

end SomeLang.Runtime.Assertion.Local
