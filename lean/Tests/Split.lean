import SomeLang.Machine.Invariant
import SomeLang.Validate

/-!
Split a live slice at a relative index. Move and release each half
independently. Keep the original addresses when only a descriptor moves.
-/

namespace SomeLang.Tests.Split

open SomeLang.Machine

private def int := Ty.int .i64
private def slice := Ty.exclusiveSlice int
private def pair := Ty.aggregate 0
private def layouts := [Layout.tuple [slice, slice]]
private def number (x : Int) := Value.int .i64 x
private def index (x : Int) := Value.int .usize x
private def data (xs : List Int) := Fields.ofList (xs.map number)
private def owner := Slot.present (.array int 4 (data [10, 20, 30, 40]))
private def target : Address := ⟨0, []⟩
private def loan (addr : Address) (i n : Nat) : Loan := ⟨.slice addr i n, .exclusive, []⟩
private def view (l : Loan) := Value.borrowed int l
private def half (l : Loan) (i n : Nat) := view ⟨.slice l.region.address i n, .exclusive, l.chain⟩
private def split (l : Loan) (i k n : Nat) :=
  Slot.present (.aggregate 0 none (.ofList [half l i k, half l (i + k) (n - k)]))

private def body : Body where
  locals := [⟨.array int, .parameter⟩, ⟨slice, .temporary⟩, ⟨.int .usize, .parameter⟩,
    ⟨pair, .temporary⟩, ⟨pair, .binding⟩, ⟨.array int, .binding⟩, ⟨slice, .binding⟩,
    ⟨slice, .binding⟩, ⟨int, .returnValue⟩]
  entry := 0
  returnLocal := 8
  blocks := [⟨[.storageLive 1, .storageLive 3, .borrowExclusive ⟨0, [.subslice none none]⟩ 1],
    .intrinsic (.splitAt (.local 1) (.local 2)) 3 1⟩,
    ⟨[.storageLive 4, .storageLive 6, .storageLive 7, .storageLive 8, .move 3 4,
      .move ⟨4, [.tupleField 0]⟩ 6, .move ⟨4, [.tupleField 1]⟩ 7, .drop 6 .lastUse,
      .drop 7 .lastUse, .constant (number 9) 8], .ret⟩]
private def program : Program := ⟨[body], 0, layouts⟩
private def perform (s : Slot) (l : Loan) (k : Nat) :=
  intrinsic layouts body [s, .present (view l), .present (index k), .vacant]
    (.splitAt (.local 1) (.local 2)) 3
private def root := loan target 1 2
private def middle := split root 1 1 2

-- A split checks all selected cells. A vacancy outside the view is irrelevant.
example : perform owner root 0 = .ok [owner, .vacant, .present (index 0), split root 1 0 2] := by rfl
example : perform owner root 1 = .ok [owner, .vacant, .present (index 1), middle] := by rfl
example : perform owner root 2 = .ok [owner, .vacant, .present (index 2), split root 1 2 2] := by rfl
example : perform owner root 3 = .error (.abort .boundsFailure) := by rfl
example : perform owner (loan target 4 0) 0 =
    .ok [owner, .vacant, .present (index 0), split (loan target 4 0) 4 0 0] := by rfl
example : perform owner { root with mode := .shared } 1 = .error .sharedConflict := by rfl
example : perform (.present (.array int 4 (.vacant (data [20, 30, 40])))) root 1 =
    .ok [.present (.array int 4 (.vacant (data [20, 30, 40]))), .vacant,
      .present (index 1), middle] := by rfl
example : perform (.present (.array int 4 (.present (number 10) (.vacant (data [30, 40]))))) root 1 =
    .error .uninitialized := by rfl

private def start := [owner, Slot.vacant, .present (index 0), middle]
private def edit (xs : Slots) (op : Op) := operation body xs op layouts
private def left : Place := ⟨3, [.tupleField 0]⟩
private def first : Place := ⟨3, [.tupleField 0, .dereference, .index 2]⟩
private def secondOnly := Slot.present (.aggregate 0 none (.vacant (.present (half root 2 1) .nil)))
private def rightLive := start.set 3 secondOnly

example : edit start (.drop 0 .explicitDrop) = .error .externalSurvivor := by rfl
example : edit start (.drop left .lastUse) = .ok rightLive := by rfl
example : edit (start ++ [.vacant]) (.copy 3 4) = .error .exclusiveConflict := by rfl
example : edit (start ++ [.vacant]) (.move 3 4) =
    .ok [owner, .vacant, .present (index 0), .vacant, middle] := by rfl
example : edit (start ++ [.dead, .dead, .dead, .dead, .vacant]) (.copy first 8) =
    .ok (start ++ [.dead, .dead, .dead, .dead, .present (number 20)]) := by rfl
example : edit (start ++ [.dead, .vacant]) (.move 0 5) =
    .ok [.vacant, .vacant, .present (index 0), split (loan ⟨5, []⟩ 1 2) 1 1 2, .dead, owner] := by rfl
example : blockedBy body rightLive (.cell ⟨0, [1]⟩) .exclusive (layouts := layouts) = false := by rfl
example : blockedBy body rightLive (.cell ⟨0, [2]⟩) .shared (layouts := layouts) = true := by rfl
example : blockedBy body (start.set 3 (split (loan target 4 0) 4 0 0))
    (.array target) .exclusive (layouts := layouts) = true := by rfl
example : blockedBy body (start.set 3 (split (loan target 4 0) 4 0 0))
    (.cell ⟨0, [0]⟩) .exclusive (layouts := layouts) = false := by rfl
example : edit start (.cleanup [0, 3] .scopeExit) =
    .ok [.vacant, .vacant, .present (index 0), .vacant] := by rfl

-- The first field points into a heap payload. The second field points
-- into the same record's inline storage and still blocks a record move.
private def mixedLayouts := layouts ++ [Layout.inlineArray int 1,
  .record 4 [(10, .array int), (11, .aggregate 1)]]
private def mixed : Body where
  locals := [⟨.aggregate 2, .parameter⟩, ⟨pair, .binding⟩, ⟨.aggregate 2, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 2, .move 0 2], .ret⟩]
private def record := Slot.present (.aggregate 2 none (.ofList [
  .array int 1 (data [1]), .aggregate 1 none (data [2])]))
private def mixedPair (owner : Nat) (tail : Fields) :=
  Slot.present (.aggregate 0 none (.present (view (loan ⟨owner, [0]⟩ 0 1)) tail))

example : (Program.mk [mixed] 0 mixedLayouts).validate = .ok () := by rfl
example : operation mixed [record, mixedPair 0 (.present (view (loan ⟨0, [1]⟩ 0 1)) .nil),
    .vacant] (.move 0 2) mixedLayouts = .error .moveBlockedByLoan := by rfl
example : operation mixed [record, mixedPair 0 (.vacant .nil), .vacant] (.move 0 2)
    mixedLayouts = .ok [.vacant, mixedPair 2 (.vacant .nil), record] := by rfl

-- The caller retains the left half. The callee changes the right half.
private def change : Body where
  locals := [⟨slice, .parameter⟩, ⟨.int .usize, .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 1, .storageLive 2, .constant (index 0) 1,
    .drop ⟨0, [.dereference, .index 1]⟩ .assignmentOverwrite,
    .constant (number 99) ⟨0, [.dereference, .index 1]⟩], .ret⟩]

private def caller : Body where
  locals := [⟨slice, .parameter⟩, ⟨slice, .temporary⟩, ⟨.int .usize, .temporary⟩,
    ⟨pair, .temporary⟩, ⟨slice, .binding⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 5
  blocks := [
    ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
      .constant (index 1) 2, .borrowExclusive ⟨0, [.dereference, .subslice (some 2) none]⟩ 1,
      .drop 0 .lastUse], .intrinsic (.splitAt (.local 1) (.local 2)) 3 1⟩,
    ⟨[.move ⟨3, [.tupleField 1]⟩ 4], .call 1 [.local 4] 5 2⟩,
    ⟨[.drop 3 .lastUse], .ret⟩]
private def nested : Program := ⟨[caller, change], 0, layouts⟩

example : program.validate = .ok () := by rfl
example : execute program [.array int 4 (data [10, 20, 30, 40]), index 2] 14 =
    .running ⟨⟨0, 1, 10, [.present (.array int 4 (data [10, 20, 30, 40])), .vacant,
      .present (index 2), .vacant, .vacant, .dead, .vacant, .vacant, .present (number 9)]⟩, []⟩ := by rfl
example : execute program [.array int 4 (data [10, 20, 30, 40]), index 2] 15 =
    .stopped (.returned (number 9)) := by rfl
example : nested.validate = .ok () := by rfl
example : execute nested [.uniqueSlice int (data [10, 20, 30, 40])] 19 =
    .stopped (.returned .unit [.present (.buffer int (data [10, 20, 99, 40]))]) := by rfl

-- Only a local pair of two matching exclusive slices is supported.
private def rejected (p : Program) := p.validate.toOption.isNone
private def withLocal (d : Local) := Program.mk [{ body with locals := body.locals ++ [d] }] 0 layouts

example : rejected (withLocal ⟨pair, .parameter⟩) := by rfl
example : rejected (withLocal ⟨.array pair, .binding⟩) := by rfl
example : rejected (withLocal ⟨.shared pair, .temporary⟩) := by rfl
example : rejected { program with layouts := layouts ++ [.tuple [pair]] } := by rfl
example : rejected { program with layouts := [.tuple [slice, .sharedSlice int]] } := by rfl
example : rejected { program with layouts := [.tuple [slice, .exclusiveSlice .bool]] } := by rfl
example : rejected { program with bodies := [{ body with
    blocks := [⟨[.copy 3 4], .ret⟩] }] } := by rfl
example : rejected { program with bodies := [{ body with
    locals := body.locals.set 8 ⟨pair, .returnValue⟩, blocks := [⟨[], .ret⟩] }] } := by rfl

-- Returning or passing the pair fails even when a user runs raw MIR
-- without first checking the program. A vacant parameter cannot leak it.
example : result { body with returnLocal := 3 } start layouts = .error .typeMismatch := by rfl
example : passArgument body start (.aggregate 0 none (.ofList [half root 1 1, half root 2 1]))
    layouts = .error .badArguments := by rfl
example : checkUpdate layouts true middle = false := by rfl

end SomeLang.Tests.Split
