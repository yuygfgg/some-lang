import SomeLang.Machine.Invariant
import SomeLang.Validate

/-! Stable heap payloads, array relocation, and owning handle boundaries. -/

namespace SomeLang.Tests.Owned

open SomeLang.Machine

private def intTy := Ty.int .i64
private def int (n : Int) := Value.int .i64 n
private def val (x : Int) := Slot.present (int x)
private def vec := Ty.array intTy
private def data (capacity : Nat) (xs : List Int) :=
  Value.array intTy capacity (.ofList (xs.map int))
private def owner := Slot.present (data 2 [10, 20])
private def layouts := [Layout.record 12 [(42, vec)]]
private def holder (v : Value) := Slot.present (.aggregate 0 none (.present v .nil))
private def whole (addr : Address) : Loan := ⟨.slice addr 0 2, .exclusive, []⟩
private def view (addr : Address) := Slot.present (.borrowed intTy (whole addr))
private def child (addr : Address) :=
  let target := { addr with path := addr.path ++ [0] }
  Slot.present (.borrowed intTy ⟨.cell target, .exclusive, (whole addr).chain⟩)

private def moveBody : Body where
  locals := [⟨vec, .parameter⟩, ⟨.exclusiveSlice intTy, .binding⟩,
    ⟨.exclusive intTy, .binding⟩, ⟨vec, .binding⟩,
    ⟨.aggregate 0, .binding⟩, ⟨.aggregate 0, .binding⟩, ⟨intTy, .returnValue⟩,
    ⟨.int .usize, .temporary⟩, ⟨.shared vec, .temporary⟩]
  entry := 0
  returnLocal := 6
  blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
    .storageLive 6, .storageLive 7, .constant (.int .usize 0) 7,
    .borrowExclusive ⟨0, [.subslice none none]⟩ 1,
    .borrowExclusive ⟨1, [.dereference, .index 7]⟩ 2,
    .store 3 (.local 0), .construct none [.local 3] 4, .move 4 5,
    .drop ⟨2, [.dereference]⟩ .assignmentOverwrite, .constant (int 99) ⟨2, [.dereference]⟩,
    .drop 2 .lastUse, .drop 1 .lastUse, .copy ⟨5, [.field 42, .index 7]⟩ 6], .ret⟩]
private def moves : Program := ⟨[moveBody], 0, layouts⟩
private def edit (xs : Slots) (op : Op) := operation moveBody xs op layouts
private def origin : Address := ⟨0, []⟩
private def aliased := [owner, view origin, child origin]

-- Both the child and its parent follow ownership, including a move of
-- the enclosing record. A loan of the handle itself forbids the move.
example : moves.validate = .ok () := by rfl
example : execute moves [data 2 [10, 20]] 19 = .stopped (.returned (int 99)) := by rfl
example : edit (aliased ++ [.vacant]) (.move 0 3) =
    .ok [.vacant, view ⟨3, []⟩, child ⟨3, []⟩, owner] := by rfl

-- A released parent that lent the whole handle still names its original
-- slot. Only the surviving child view follows the allocation.
private def derived (base : Nat) :=
  Slot.present (.borrowed intTy ⟨.slice ⟨base, []⟩ 0 2, .exclusive,
    [(.array origin, .exclusive)]⟩)

example : edit [owner, derived 0, .dead, .vacant] (.move 0 3) =
    .ok [.vacant, derived 3, .dead, owner] := by rfl
example : edit (aliased ++ [.vacant]) (.store 3 (.local 0)) =
    .ok [.vacant, view ⟨3, []⟩, child ⟨3, []⟩, owner] := by rfl
example : edit (aliased ++ [.dead, .vacant]) (.construct none [.local 0] 4) =
    .ok [.vacant, view ⟨4, [0]⟩, child ⟨4, [0]⟩, .dead, holder (data 2 [10, 20])] := by rfl
example : edit [owner, .dead, .dead, .vacant, .dead, .dead, .dead, .dead,
    .present (.borrowed vec ⟨.array origin, .shared, []⟩)] (.move 0 3) =
    .error .moveBlockedByLoan := by rfl
example : edit [owner, .dead, .dead, .vacant] (.copy 0 3) = .error .typeMismatch := by rfl
example : edit aliased (.drop 0 .explicitDrop) = .error .externalSurvivor := by rfl
example : edit aliased (.cleanup [0, 1, 2] .scopeExit) = .ok [.vacant, .vacant, .vacant] := by rfl
example : takeArgs moveBody aliased [.local 0] = .error .moveBlockedByLoan := by rfl

private def boxTy := Ty.boxed intTy
private def box (x : Int) := Slot.present (.boxed intTy (.present (int x) .nil))
private def boxRef (base : Nat) := Slot.present (.shared intTy ⟨base, [0]⟩)
private def boxBody : Body where
  locals := [⟨boxTy, .binding⟩, ⟨.shared intTy, .binding⟩, ⟨boxTy, .binding⟩,
    ⟨intTy, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[.storageLive 0, .storageLive 3], .intrinsic (.boxed (.constant (int 5))) 0 1⟩,
    ⟨[], .intrinsic (.unbox (.local 0)) 3 2⟩, ⟨[], .ret⟩]
private def boxes : Program := ⟨[boxBody], 0, []⟩
private def emptyBox := Slot.present (.boxed intTy (.vacant .nil))

example : boxes.validate = .ok () := by rfl
example : execute boxes [] 5 = .stopped (.returned (int 5)) := by rfl
example : operation boxBody [box 7, boxRef 0, .vacant] (.move 0 2) =
    .ok [.vacant, boxRef 2, box 7] := by rfl
example : operation boxBody [box 7, .dead, .dead, .vacant] (.move ⟨0, [.dereference]⟩ 3) =
    .ok [emptyBox, .dead, .dead, val 7] := by rfl
example : operation boxBody [emptyBox] (.constant (int 8) ⟨0, [.dereference]⟩) =
    .ok [box 8] := by rfl
example : intrinsic [] boxBody [box 7, boxRef 0, .dead, .vacant] (.unbox (.local 0)) 3 =
    .error .moveBlockedByLoan := by rfl
example : intrinsic [] boxBody [emptyBox, .dead, .dead, .vacant] (.unbox (.local 0)) 3 =
    .error .moved := by rfl

private def resizeBody : Body where
  locals := [⟨vec, .binding⟩, ⟨.exclusive vec, .temporary⟩, ⟨intTy, .temporary⟩,
    ⟨.unit, .returnValue⟩, ⟨intTy, .temporary⟩, ⟨.sharedSlice intTy, .binding⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[], .ret⟩]
private def editArray (xs : Slots) (op : Intrinsic) (dst := 3) :=
  intrinsic [] resizeBody xs op dst
private def lease : Loan := ⟨.array origin, .exclusive, []⟩
private def ref := Slot.present (.borrowed vec lease)
private def pinned (i n : Nat) :=
  Slot.present (.borrowed intTy ⟨.slice origin i n, .shared, lease.chain⟩)
private def push := Intrinsic.push (.local 1) (.local 2)
private def remove := Intrinsic.remove (.local 1) (.local 2)

example : editArray [.vacant] .array 0 = .ok [.present (data 0 [])] := by rfl
example : editArray [owner, ref, val 30, .vacant] push =
    .ok [.present (data 4 [10, 20, 30]), .vacant, .vacant, .present .unit] := by rfl
example : editArray [owner, ref, val 30, .vacant, .dead, pinned 1 1] push =
    .error .moveBlockedByLoan := by rfl
example : editArray [owner, ref, val 30, .vacant, .dead, pinned 2 0] push =
    .error .moveBlockedByLoan := by rfl
example : editArray [.present (data 4 [10, 20]), ref, val 30, .vacant, .dead, pinned 1 1] push =
    .ok [.present (data 4 [10, 20, 30]), .vacant, .vacant, .present .unit, .dead, pinned 1 1] := by rfl
example : editArray [owner, ref, val 1, .dead, .vacant, pinned 0 1] remove 4 =
    .ok [.present (data 2 [10]), .vacant, val 1, .dead, val 20, pinned 0 1] := by rfl
example : editArray [owner, ref, val 0, .dead, .vacant, pinned 1 1] remove 4 =
    .error .moveBlockedByLoan := by rfl
example : editArray [owner, ref, val 2, .dead, .vacant] remove 4 =
    .error (.abort .boundsFailure) := by rfl
example : editArray [owner, ref, val (-1), .dead, .vacant] remove 4 =
    .error (.abort .boundsFailure) := by rfl
example : editArray [owner, ref, .dead, .vacant] (.clear (.local 1)) =
    .ok [.present (data 2 []), .vacant, .dead, .present .unit] := by rfl
example : editArray [owner, ref, .dead, .vacant, .dead, pinned 0 1] (.clear (.local 1)) =
    .error .moveBlockedByLoan := by rfl

end SomeLang.Tests.Owned
