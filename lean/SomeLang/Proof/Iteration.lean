import SomeLang.Proof.Plan

/-! Locate auxiliary loop cuts and reconstruct slice iteration states. -/

namespace SomeLang.Proof.Plan

/-- Locate the exit of a while loop with a single body block. The
condition can span several blocks. Reject ambiguous branch shapes. -/
def whileExit? (p : Program) (header : Nat) : Option Nat := do
  let body ← p.bodies[p.entry]?
  let exits := body.blocks.filterMap fun block => do
    let .branch _ yes no := block.term | none
    let .goto next := (← body.blocks[yes]?).term | none
    guard (next == header)
    return no
  let [exit] := exits | none
  return exit

/-- Locate the temporary that holds the slice for the lifetime of the loop.
The element borrow must use the cursor from this header's range guard. -/
def sliceSlot (p : Program) (header : Nat) : Option (Nat × Ty) := do
  let (cursor, _, _) ← rangeSlots p header
  let body ← p.bodies[p.entry]?
  let .branch _ yes _ := (← body.blocks[header]?).term | none
  let block ← body.blocks[yes]?
  let slot : Nat ← block.ops.findSome? fun
    | .borrow _ ⟨slot, [.dereference, .indexCursor i]⟩ _ =>
      if i == cursor then some slot else none
    | _ => none
  let some ⟨ty, .temporary⟩ := body.locals[slot]? | none
  guard (ty matches .sharedSlice _ | .exclusiveSlice _)
  return (slot, ty)

/-- Reconstruct a slice iterator as well as the source bindings and range.
The state equality at each cut must prove the descriptor and both bounds. -/
def forSlice {α : Type} (p : Program) (header : Nat) (values : α → List Value)
    (slice : α → Value) (limits : α → Int × Int) (invariant : α → Prop)
    (rank : α → Nat := fun x => ((limits x).2 - (limits x).1).toNat)
    (guarded : (rangeSlots p header).isSome := by rfl)
    (indexed : (sliceSlot p header).isSome := by rfl) : Plan α :=
  let base := range p header values limits invariant rank guarded
  let (slot, ty) := (sliceSlot p header).get indexed
  { blocks := [header]
    invariant
    rank
    valid := fun program x => base.valid program x && (slice x).ty == ty
    rebuild := fun program x old =>
      let s := base.rebuild program x old
      { s with frame.locals := s.frame.locals.set slot (.present (slice x)) } }

end SomeLang.Proof.Plan
