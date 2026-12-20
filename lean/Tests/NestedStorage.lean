import SomeLang.Machine.Invariant
import SomeLang.Validate

/-! Allocation boundaries, path changes and suspended callers. -/

namespace SomeLang.Tests.NestedStorage

open SomeLang.Machine

private def num := Ty.int .i64
private def int (v : Int) := Value.int .i64 v
private def boxTy := Ty.boxed num
private def box (v : Int) := Value.boxed num (.present (int v) .nil)
private def outerBox (v : Int) := Value.boxed boxTy (.present (box v) .nil)
private def root : Address := ⟨0, []⟩
private def lease : Loan := ⟨.array root, .exclusive, []⟩
private def handle (elem : Ty) := Slot.present (.borrowed (.array elem) lease)
private def ref (ty : Ty) (addr : Address) := Slot.present (.shared ty addr)
private def array (elem : Ty) (capacity : Nat) (items : List Value) :=
  Value.array elem capacity (.ofList items)

private def boxes : Body where
  locals := [⟨boxTy, .binding⟩, ⟨.shared num, .binding⟩, ⟨.boxed boxTy, .binding⟩,
    ⟨.shared boxTy, .binding⟩, ⟨boxTy, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [⟨[], .ret⟩]

private def wrap (xs : Slots) := intrinsic [] boxes xs (.boxed (.local 0)) 2
private def unwrap (xs : Slots) := intrinsic [] boxes xs (.unbox (.local 2)) 4

-- Removing the outer allocation moves the inner handle, not its payload.
example : wrap [.present (box 7), ref num ⟨0, [0]⟩, .vacant] =
    .ok [.vacant, ref num ⟨2, [0, 0]⟩, .present (outerBox 7)] := by rfl
example : unwrap [.vacant, ref num ⟨2, [0, 0]⟩, .present (outerBox 7), .dead, .vacant] =
    .ok [.vacant, ref num ⟨4, [0]⟩, .vacant, .dead, .present (box 7)] := by rfl
example : unwrap [.vacant, .dead, .present (outerBox 7), ref boxTy ⟨2, [0]⟩, .vacant] =
    .error .moveBlockedByLoan := by rfl
example : wrap [.present (box 7), .dead, .vacant, ref boxTy root] =
    .error .moveBlockedByLoan := by rfl

private def boxArray : Body where
  locals := [⟨.array boxTy, .binding⟩, ⟨.exclusive (.array boxTy), .temporary⟩,
    ⟨boxTy, .binding⟩, ⟨.unit, .returnValue⟩, ⟨.shared num, .binding⟩,
    ⟨.shared boxTy, .binding⟩, ⟨.shared num, .binding⟩, ⟨.shared num, .binding⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[], .ret⟩]

private def items (capacity : Nat) (values : List Int) :=
  Slot.present (array boxTy capacity (values.map box))
private def push (xs : Slots) :=
  intrinsic [] boxArray xs (.push (.local 1) (.local 2)) 3
private def remove (xs : Slots) (index : Int) :=
  intrinsic [] boxArray xs (.remove (.local 1) (.constant (.int .usize index))) 2
private def itemRef (i : Nat) (ty := num) (path : List Nat := [0]) :=
  Slot.present (.borrowed ty ⟨.cell ⟨0, i :: path⟩, .shared, lease.chain⟩)

-- The existing box keeps its allocation across growth. The incoming box
-- changes owners. The reference to the new item follows that move.
example : push [items 1 [10], handle boxTy, .present (box 20), .vacant,
      ref num ⟨2, [0]⟩, .dead, itemRef 0] =
    .ok [items 2 [10, 20], .vacant, .vacant, .present .unit,
      ref num ⟨0, [1, 0]⟩, .dead, itemRef 0] := by rfl
example : push [items 1 [10], handle boxTy, .present (box 20), .vacant,
      .dead, itemRef 0 boxTy []] = .error .moveBlockedByLoan := by rfl
example : push [items 2 [10], handle boxTy, .present (box 20), .vacant,
      .dead, itemRef 0 boxTy []] =
    .ok [items 2 [10, 20], .vacant, .vacant, .present .unit,
      .dead, itemRef 0 boxTy []] := by rfl
example : push [items 2 [10], handle boxTy, .present (box 20), .vacant,
      .dead, ref boxTy ⟨2, []⟩] = .error .moveBlockedByLoan := by rfl

-- All three references are updated from the old coordinates in one step.
-- The removed allocation stays live in the result and keeps its parent.
private def removedRef := Slot.present
  (.borrowed num ⟨.cell ⟨2, [0]⟩, .shared, lease.chain⟩)

example : remove [items 4 [10, 20, 30], handle boxTy, .vacant, .vacant,
      itemRef 0, .dead, itemRef 1, itemRef 2] 0 =
    .ok [items 4 [20, 30], .vacant, .present (box 10), .vacant,
      removedRef, .dead, itemRef 0, itemRef 1] := by rfl
example : remove [items 2 [10, 20], handle boxTy, .vacant, .vacant,
      .dead, itemRef 0 boxTy []] 1 =
    .ok [items 2 [10], .vacant, .present (box 20), .vacant,
      .dead, itemRef 0 boxTy []] := by rfl
example : remove [items 2 [10, 20], handle boxTy, .vacant, .vacant,
      .dead, itemRef 1 boxTy []] 0 = .error .moveBlockedByLoan := by rfl
example : intrinsic [] boxArray [items 2 [10, 20], handle boxTy, .dead, .vacant,
      itemRef 1] (.clear (.local 1)) 3 = .error .externalSurvivor := by rfl
example : intrinsic [] boxArray [items 2 [10, 20], handle boxTy, .dead, .vacant,
      .dead, itemRef 1 boxTy []] (.clear (.local 1)) 3 = .error .moveBlockedByLoan := by rfl
example : operation boxArray [items 4 [20, 30], .vacant, .present (box 10),
      .vacant, removedRef] (.drop 2 .explicitDrop) = .error .externalSurvivor := by rfl

private def delegate (owner : Ty) : Body where
  locals := [⟨owner, .binding⟩, ⟨.exclusive owner, .binding⟩, ⟨.exclusive num, .binding⟩,
    ⟨boxTy, .returnValue⟩, ⟨.int .usize, .temporary⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[], .ret⟩]

private def parent : Loan := ⟨.cell root, .exclusive, []⟩
private def exclusive (ty : Ty) (loan : Loan) := Slot.present (.borrowed ty loan)
private def nested (addr : Address) (via : Loan) :=
  exclusive num ⟨.cell addr, .exclusive, via.chain⟩

-- A non-sequence parent cannot exercise its suspended write grant, even
-- when the same handle could be moved directly after releasing the parent.
example : operation (delegate boxTy)
    [.present (box 8), exclusive boxTy parent, nested ⟨0, [0]⟩ parent, .vacant]
    (.move ⟨1, [.dereference]⟩ 3) = .error .suspendedAuthority := by rfl

-- A sequence delegates only the selected cells. The child's target is
-- behind the box, so removing the box handle does not relocate that cell.
example : operation (delegate (.array boxTy))
    [items 1 [8], handle boxTy, nested ⟨0, [0, 0]⟩ lease, .vacant, .present (.int .usize 0)]
    (.move ⟨1, [.dereference, .index 4]⟩ 3) =
    .ok [.present (.array boxTy 1 (.vacant .nil)), handle boxTy, nested ⟨3, [0]⟩ lease,
      .present (box 8), .present (.int .usize 0)] := by rfl

private def row := Ty.array num
private def matrix := Ty.array row
private def line (n : Int) := array num 1 [int n]
private def rows (ns : List Int) := Slot.present (array row 3 (ns.map line))
private def pairLayout := [Layout.tuple [.exclusiveSlice num, .exclusiveSlice num]]
private def pairAt (addr : Address) :=
  let parent : Loan := ⟨.slice addr 0 1, .exclusive, lease.chain⟩
  Slot.present (.aggregate 0 none (.ofList [
    .borrowed num ⟨.slice addr 0 0, .exclusive, parent.chain⟩,
    .borrowed num ⟨.slice addr 0 1, .exclusive, parent.chain⟩]))

private def table : Body where
  locals := [⟨matrix, .binding⟩, ⟨.exclusive matrix, .temporary⟩, ⟨row, .returnValue⟩,
    ⟨.aggregate 0, .binding⟩, ⟨.sharedSlice num, .binding⟩, ⟨.sharedSlice row, .binding⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[], .ret⟩]

private def removeFirst (xs : Slots) := intrinsic pairLayout table xs
  (.remove (.local 1) (.constant (.int .usize 0))) 2

-- A tuple holds two independent descendants. Both keep the translated
-- parent view, including the empty half. The outer owner stays at slot 0.
example : removeFirst [rows [1, 2, 3], handle row, .vacant, pairAt ⟨0, [2]⟩] =
    .ok [rows [2, 3], .vacant, .present (line 1), pairAt ⟨0, [1]⟩] := by rfl
example : removeFirst [rows [1, 2, 3], handle row, .vacant, pairAt ⟨0, [0]⟩] =
    .ok [rows [2, 3], .vacant, .present (line 1), pairAt ⟨2, []⟩] := by rfl
example : removeFirst [rows [1, 2, 3], handle row, .vacant, .dead,
      .present (.sharedSlice num ⟨0, [1]⟩ 1 0)] =
    .ok [rows [2, 3], .vacant, .present (line 1), .dead,
      .present (.sharedSlice num ⟨0, [0]⟩ 1 0)] := by rfl
example : removeFirst [rows [1, 2, 3], handle row, .vacant, .dead, .dead,
      .present (.sharedSlice row root 1 0)] = .error .moveBlockedByLoan := by rfl

private def recordLayouts := [Layout.record 42 [(5, boxTy), (8, num)]]
private def record (n : Int) := Value.aggregate 0 none (.ofList [box n, int n])
private def records (ns : List Int) :=
  Slot.present (array (.aggregate 0) 2 (ns.map record))
private def recordTable : Body := { table with
  locals := [⟨.array (.aggregate 0), .binding⟩, ⟨.exclusive (.array (.aggregate 0)), .temporary⟩,
    ⟨.aggregate 0, .returnValue⟩, ⟨.shared num, .binding⟩] }
private def extractRecord (path : List Nat) :=
  intrinsic recordLayouts recordTable
    [records [1, 2], handle (.aggregate 0), .vacant, itemRef 1 num path]
    (.remove (.local 1) (.constant (.int .usize 0))) 2

-- The same record has an inline field and an independently allocated field.
example : extractRecord [1] = .error .moveBlockedByLoan := by rfl
example : extractRecord [0, 0] =
    .ok [records [2], .vacant, .present (record 1), itemRef 0 num [0, 0]] := by rfl

-- The same callee can grow a row through a complete matrix reference or
-- a slice. The latter starts at index zero in the callee's private buffer.
private def appendRow (parameter : Ty) (index : Int) : Body where
  locals := [⟨parameter, .parameter⟩, ⟨num, .parameter⟩, ⟨.int .usize, .temporary⟩,
    ⟨.exclusive row, .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [
    ⟨[.storageLive 2, .storageLive 3, .storageLive 4, .constant (.int .usize index) 2,
      .borrowExclusive ⟨0, [.dereference, .index 2]⟩ 3],
      .intrinsic (.push (.local 3) (.local 1)) 4 1⟩,
    ⟨[], .ret⟩]

private def caller (window hole : Bool) : Body where
  locals := [⟨.exclusive matrix, .parameter⟩, ⟨num, .parameter⟩, ⟨.unit, .returnValue⟩,
    ⟨.int .usize, .temporary⟩, ⟨.exclusiveSlice row, .temporary⟩, ⟨.int .usize, .temporary⟩]
  entry := 0
  returnLocal := 2
  blocks := [
    ⟨[.storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
        .constant (.int .usize 1) 3, .constant (.int .usize 0) 5] ++
      (if hole then [.drop ⟨0, [.dereference, .index 3, .index 5]⟩ .explicitDrop] else []) ++
      (if window then [.borrowExclusive ⟨0, [.dereference, .subslice (some 3) none]⟩ 4] else []),
      .call 1 [.local (if window then 4 else 0), .local 1] 2 1⟩,
    ⟨[], .ret⟩]

private def growRow (window hole : Bool) : Program :=
  let target := if window then appendRow (.exclusiveSlice row) 0 else appendRow (.exclusive matrix) 1
  ⟨[caller window hole, target], 0, []⟩

private def input := array row 2 [line 1, line 2]
private def edited (window hole : Bool) := execute (growRow window hole) [.unique input, int 9] 32
private def expected (newRow : Value) :=
  Status.stopped (.returned .unit [.present (array row 2 [line 1, newRow])])
private def withHole := Value.array num 2 (.vacant (.present (int 9) .nil))

example : (growRow false true).validate = .ok () := by rfl
example : (growRow true true).validate = .ok () := by rfl
example : edited false false = expected (array num 2 [int 2, int 9]) := by rfl
example : edited true false = expected (array num 2 [int 2, int 9]) := by rfl
example : edited false true = expected withHole := by rfl
example : edited true true = expected withHole := by rfl

-- A pre-existing hole is legal only inside an execution, never in public inputs.
example : init (growRow false false) 1 [.unique (array row 1 [withHole]), int 9] =
    .stopped (.failed ⟨1, 0, 0⟩ .invalidLayout) := by rfl
example : init (growRow true false) 1 [.uniqueSlice row (.ofList [withHole]), int 9] =
    .stopped (.failed ⟨1, 0, 0⟩ .invalidLayout) := by rfl

end SomeLang.Tests.NestedStorage
