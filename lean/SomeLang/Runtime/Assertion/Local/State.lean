import SomeLang.Runtime.Assertion.Segment

/-!
A checkpoint describes the live scalar cells in a slice of a frame.
The caller's heap, task state, loans and external world stay in the
checkpoint. These definitions do not execute any instructions.
-/

namespace SomeLang.Runtime.Assertion.Local

variable {α : Type}

private def overlay (m : NatIndex α) (base : Nat) : List α → NatIndex α
  | [] => m
  | x :: xs => (overlay m (base + 1) xs).insert base x

private theorem get_at (m : NatIndex α) (base i : Nat) (xs : List α) (inside : i < xs.length) :
    (overlay m base xs).get? (base + i) = some xs[i] := by
  induction xs generalizing base i with
  | nil => simp at inside
  | cons x xs ih =>
    rw [overlay, NatIndex.get?_insert]
    cases i with
    | zero => simp
    | succ i =>
      rw [ite_eq_right (by omega), show base + (i + 1) = base + 1 + i by omega, ih _ _ (by simpa using inside)]
      rfl

private theorem overlay_size (m : NatIndex α) (base : Nat) (xs : List α) :
    m.size ≤ (overlay m base xs).size := by
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := ih (base + 1)
    rw [overlay, NatIndex.size_insert]
    split <;> omega

private theorem overwrite (m : NatIndex α) (i : Nat) (a b : α) :
    (m.insert i a).insert i b = m.insert i b := by
  apply NatIndex.ext
  · simp [NatIndex.size_insert, NatIndex.get?_insert]
  · intro j
    by_cases e : i = j <;> simp [NatIndex.get?_insert, e]

private theorem distinct (m : NatIndex α) (i j : Nat) (a b : α) (ne : i ≠ j) :
    (m.insert i a).insert j b = (m.insert j b).insert i a := by
  apply NatIndex.ext
  · simp only [NatIndex.size_insert, NatIndex.get?_insert, ite_eq_right ne, ite_eq_right (Ne.symm ne)]
    split <;> split <;> simp_all
  · intro k
    simp only [NatIndex.get?_insert]
    grind

private theorem write_at (m : NatIndex α) (base i : Nat) (xs : List α) (y : α)
    (inside : i < xs.length) :
    (overlay m base xs).insert (base + i) y = overlay m base (xs.set i y) := by
  induction xs generalizing base i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero => exact overwrite _ _ _ _
    | succ i =>
      rw [overlay, distinct _ _ _ _ _ (by omega), show base + (i + 1) = base + 1 + i by omega,
        ih _ _ (by simpa using inside)]
      rfl

/-- Only scalar and vacant cells can match. Addresses and live bits matter. -/
private def same (x y : Cell) : Bool :=
  decide (x.allocation = y.allocation ∧ x.ty = y.ty ∧ x.live = y.live) &&
  match x.value, y.value with
  | none, none => true
  | some (.scalar a), some (.scalar b) => decide (a = b)
  | _, _ => false

private theorem same_eq {x y : Cell} (ok : same x y) : x = y := by
  rcases x with ⟨a, t, l, v⟩
  rcases y with ⟨b, u, k, w⟩
  simp only [same, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl, rfl, rfl⟩, values⟩ := ok
  split at values <;> simp_all

def matchesCells (m : NatIndex Cell) (base : Nat) : List Cell → Bool
  | [] => true
  | x :: xs => (m.get? base).any (same x) && matchesCells m (base + 1) xs

theorem overlay_eq {m : NatIndex Cell} {base : Nat} {xs : List Cell}
    (ok : matchesCells m base xs) : overlay m base xs = m := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    simp only [matchesCells, Bool.and_eq_true, Option.any_eq_true] at ok
    obtain ⟨⟨v, found, same⟩, more⟩ := ok
    rw [overlay, ih more, same_eq same]
    apply NatIndex.ext
    · simp [NatIndex.size_insert, found]
    · intro j
      rw [NatIndex.get?_insert]
      split <;> simp_all

/-- The slots of a fresh ordinary frame occupy consecutive cell numbers. -/
structure Scope where
  initial : State
  frame : Frame
  base : Nat
  width : Nat

namespace Scope

def code (c : Scope) : Body := c.initial.program.bodies[c.frame.body]?.getD default

/-- A scalar has no inline children and cannot own a user resource. -/
def scalarType : Ty → Bool
  | .int _ | .float _ | .bool | .unit => true
  | _ => false

private theorem noDrop {destructors : List (Ty × Nat)}
    (ok : destructors.all fun d => !scalarType d.1)
    (ty : Ty) (simple : scalarType ty) : destructors.lookup ty = none := by
  induction destructors with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨other, body⟩ := entry
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at ok
    have different : (ty == other) = false := by
      have no := ok.1
      cases ty <;> first | contradiction | cases other <;> first | rfl | contradiction
    simp [List.lookup, different, ih ok.2]

def safe (c : Scope) : Bool :=
  c.initial.result.isNone && c.initial.extra.ready.toList.isEmpty &&
  (c.initial.extra.tasks.get? c.initial.extra.current).any (·.status == .runnable) &&
  c.initial.program.destructors.all (fun d => !scalarType d.1) && c.initial.program.bodies[c.frame.body]?.isSome &&
  decide (c.width ≤ c.code.locals.length ∧ c.width ≤ c.initial.cells.size ∧
    (∀ i < c.width, c.frame.locals[i]? = some (c.base + i)) ∧
    (∀ g ∈ c.initial.loans, ∀ i < c.width,
      c.base + i ∉ g.target ∧ c.base + i ∉ g.addresses))

structure Safe (c : Scope) : Prop where
  active : c.initial.result = none
  alone : c.initial.extra.ready.toList.isEmpty
  runnable : (c.initial.extra.tasks.get? c.initial.extra.current).any (·.status == .runnable)
  plain : ∀ ty, scalarType ty → c.initial.program.destructors.lookup ty = none
  found : c.initial.program.bodies[c.frame.body]? = some c.code
  declared : c.width ≤ c.code.locals.length
  size : c.width ≤ c.initial.cells.size
  locals : ∀ i < c.width, c.frame.locals[i]? = some (c.base + i)
  disjoint : ∀ g ∈ c.initial.loans, ∀ i < c.width,
    c.base + i ∉ g.target ∧ c.base + i ∉ g.addresses

theorem safe_of_true {c : Scope} (ok : c.safe) : c.Safe := by
  simp only [safe, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨active, alone⟩, runnable⟩, plain⟩, someBody⟩, declared, count, slots, noLoans⟩ := ok
  refine ⟨active, alone, runnable, noDrop plain, ?_, declared, count, slots, noLoans⟩
  unfold code
  cases found : c.initial.program.bodies[c.frame.body]? <;> simp_all

def state (c : Scope) (block pc : Nat) (xs : List Cell) (work : List Work := []) : State :=
  { c.initial with
    cells := overlay c.initial.cells c.base xs
    stack := { c.frame with block, operation := pc, work } :: c.initial.stack.tail }

variable {c : Scope} {b pc i : Nat} {xs : List Cell} {ws : List Work}

theorem match_start (frame : c.initial.stack.head? = some c.frame) (work : c.frame.work = [])
    (eq : matchesCells c.initial.cells c.base xs) :
    c.state c.frame.block c.frame.operation xs = c.initial := by
  unfold state
  rw [overlay_eq eq]
  have restored : { c.frame with work := [] } :: c.initial.stack.tail = c.initial.stack := by
    rw [← work]
    change c.frame :: c.initial.stack.tail = c.initial.stack
    cases h : c.initial.stack <;> simp [h] at frame ⊢
    exact frame.symm
  rw [restored]

theorem lookup {v : Cell} (h : xs[i]? = some v) :
    (c.state b pc xs ws).cells.get? (c.base + i) = some v := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact get_at _ _ _ _ bound

theorem write {v : Cell} (h : xs[i]? = some v) (y : Cell) :
    let s := c.state b pc xs ws
    { s with cells := s.cells.insert (c.base + i) y } = c.state b pc (xs.set i y) ws := by
  dsimp only [state]
  rw [write_at _ _ _ _ _ (List.getElem?_eq_some_iff.mp h).choose]

theorem large (ok : c.Safe) : c.width ≤ (c.state b pc xs ws).cells.size :=
  Nat.le_trans ok.size (overlay_size ..)

end Scope

/-- Every step of a local segment stays inside the same activation. -/
structure Segment (s t : State) : Prop where
  silent : ∀ body site, Silent body site s t
  waiting : ∀ ret : Call.ReturnPoint, ret.suspended s = ret.suspended t
  resume : ∀ {body site} (ret : Call.ReturnPoint) {u}, ret.suspended s = true →
    Call.UntilReturn body site ret t u → Call.UntilReturn body site ret s u

theorem Segment.refl (s : State) : Segment s s := ⟨fun _ _ => .refl _, fun _ => rfl, fun {_ _} _ {_} _ h => h⟩

theorem Segment.trans {s t u : State} (x : Segment s t) (y : Segment t u) : Segment s u :=
  ⟨fun b i => (x.silent b i).trans (y.silent b i), fun r => (x.waiting r).trans (y.waiting r),
    fun {_ _} r {_} h rest => x.resume r h (y.resume r ((x.waiting r).symm.trans h) rest)⟩

/-- A segment with an exact cost can also justify a bounded runtime equation. -/
structure Timed (s t : State) (steps : Nat) : Prop extends Segment s t where
  run : Runtime.run steps (.running s) = .running t

theorem Timed.single {s t : State} (go : ∀ body site, SilentStep body site s t)
    (same : ∀ ret : Call.ReturnPoint, ret.suspended s = ret.suspended t) : Timed s t 1 :=
  ⟨⟨fun _ _ => .next (go _ _) (.refl _), same, fun {_ _} _ {_} wait rest => .next wait (go _ _) rest⟩,
    (go 0 0 none trivial).2⟩

theorem Timed.refl (s : State) : Timed s s 0 := ⟨.refl _, rfl⟩

-- Put the known prefix on the right so unification subtracts its cost.
theorem Timed.prepend {s t u : State} {m n : Nat} (x : Timed s t m) (y : Timed t u n) :
    Timed s u (n + m) :=
  ⟨x.toSegment.trans y.toSegment, by rw [Nat.add_comm n m, Runtime.run_add, x.run, y.run]⟩

theorem Segment.prepend {s t u : State} {m : Nat} (x : Timed s t m) (y : Segment t u) : Segment s u :=
  x.toSegment.trans y

end SomeLang.Runtime.Assertion.Local
