import SomeLang.Proof.Tactic.Contracts
import SomeLang.Std.Algorithm.Stability

/-!
Read the same slice cells before and after a call. The comparison key is
a property of the observed values. No premise identifies a comparator by
name, erases its captures, or assumes that it has no other effects.
-/

namespace SomeLang.Std.Algorithm
open Runtime.Assertion

/-- Restrict a key to the slice element types that it can order. -/
structure SortKey where
  accepts : Ty → Bool
  value : Value → Nat

/-- Offset signed integers by their minimum to preserve their order. -/
def integerKey : SortKey where
  accepts t := t matches .int _
  value
    | .int t n => (n - t.minValue).toNat
    | _ => 0

def sliceCells (key : SortKey) (s : Runtime.State) : Option (List Nat) := do
  let .call _ (.local slot :: _) .. ← s.currentTerm? | none
  let frame ← s.stack.head?
  let id ← frame.locals[slot]?
  let cell ← s.cells.get? id
  let .ref r ← cell.value | none
  guard (cell.live && r.mode == .exclusive)
  let view ← r.sequence
  guard (key.accepts view.element && view.start + view.length ≤ view.elements.size)
  return view.cells

def contents (s : Runtime.State) (ids : List Nat) : Option (List Value) :=
  ids.mapM fun id => do
    let .ok (.live (some value)) := s.observeCell id | none
    return value

def Effect (key : SortKey) (stable : Bool) (s t : Runtime.State) : Prop :=
  ∃ ids xs ys, sliceCells key s = some ids ∧ contents s ids = some xs ∧ contents t ids = some ys ∧
    OrderedBy key.value ys ∧ ys.Perm xs ∧
      (stable → Preserves key.value xs ys ∧ OriginalIndices key.value xs ys)

/-- Check the effects of a concrete call. A different
ordering or an unobservable value makes this certificate inapplicable. -/
def checkSort (key : SortKey) (stable : Bool) (fuel : Nat) (chunk : Chunk := .empty) :
    CheckCall := fun body site callee s =>
  match sliceCells key s with
  | none => none
  | some ids =>
    match contents s ids with
    | some xs => Call.checkThenUsing chunk body site callee fuel s fun t =>
      match contents t ids with
      | some ys => if checkOrder key.value stable xs ys then some t else none
      | none => none
    | none => none

theorem checkedSort (key : SortKey) (fuel : Nat) (stable : Bool) (chunk : Chunk := .empty) :
    Summary (checkSort key stable fuel chunk) (Effect key stable) := by
  constructor
  intro body site callee s t checked
  unfold checkSort at checked
  split at checked
  · contradiction
  rename_i ids arg
  split at checked
  · rename_i xs before
    obtain ⟨final, call, accepted⟩ := Call.ofCheckThenUsing checked
    split at accepted
    · rename_i ys after
      split at accepted
      · rename_i sorted
        cases accepted
        exact ⟨call, ids, xs, ys, arg, before, after,
          (checkOrder_iff key.value stable xs ys).mp sorted⟩
      · contradiction
    · contradiction
  · contradiction

end SomeLang.Std.Algorithm
