import SomeLang.Machine.Invariant
import SomeLang.Validate

/-! Callable tags select a body with the same hidden environment contract. -/

namespace SomeLang.Tests.Dispatch

open SomeLang.Machine

private def num := Ty.int .i64
private def int (n : Int) := Value.int .i64 n
private def env := Ty.aggregate 0
private def layouts := [Layout.callable [[num], []]]
private def counter (n : Int) := Value.aggregate 0 (some 0) (.ofList [int n])
private def plain := Value.aggregate 0 (some 1) .nil
private def capture : Place := ⟨0, [.dereference, .variantPayload 0 0]⟩

private def identity : Body where
  locals := [⟨.exclusive env, .parameter⟩, ⟨num, .parameter⟩, ⟨num, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 2, .copy 1 2], .ret⟩]

private def accumulate : Body := { identity with
  locals := identity.locals ++ [⟨num, .temporary⟩]
  blocks := [⟨[.storageLive 2, .storageLive 3, .copy capture 3,
    .drop capture .assignmentOverwrite, .binary .add (.local 3) (.local 1) capture,
    .copy capture 2], .ret⟩] }

private def applyTwice : Body where
  locals := [⟨env, .parameter⟩, ⟨num, .parameter⟩, ⟨.exclusive env, .temporary⟩,
    ⟨num, .returnValue⟩, ⟨num, .temporary⟩, ⟨num, .temporary⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5,
      .copy 1 5, .borrowExclusive 0 2], .invoke 0 [2, 1] [.local 2, .local 5] 4 1⟩,
    ⟨[.borrowExclusive 0 2], .invoke 0 [2, 1] [.local 2, .local 1] 3 2⟩,
    ⟨[], .ret⟩]

private def program : Program := ⟨[applyTwice, identity, accumulate], 0, layouts⟩

-- The tags are independent of body numbering. The second invocation
-- reads the capture that the first invocation wrote back to the caller.
example : program.validate = .ok () := by rfl
example : execute program [counter 7, int 2] 30 = .stopped (.returned (int 11)) := by rfl
example : execute program [plain, int 2] 30 = .stopped (.returned (int 2)) := by rfl
example : execute program [counter (2^63 - 1), int 1] 30 =
    .stopped (.failed ⟨2, 0, 4⟩ (.abort .arithmeticOverflow)) := by rfl
example : init program 0 [.aggregate 0 (some 1) (.ofList [int 7]), int 1] =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl
example : init program 0 [.aggregate 0 (some 2) .nil, int 1] =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl

private def dispatch (value : Value) (grant : Loan) (targets : List Nat := [2, 1]) :=
  invokeTarget layouts applyTwice [.present value, .present (int 2), .present (.borrowed env grant)]
    0 targets [.local 2, .local 1]
private def access : Loan := ⟨.cell ⟨0, []⟩, .exclusive, []⟩

example : dispatch (counter 8) access = .ok 2 := by rfl
example : dispatch plain access = .ok 1 := by rfl
example : dispatch plain access [2] = .error .invalidLayout := by rfl
example : dispatch plain {access with mode := .shared} = .error .exclusiveConflict := by rfl
example : dispatch plain {access with region := .cell ⟨1, []⟩} = .error .typeMismatch := by rfl
example : dispatch plain {access with region := .cell ⟨0, [0]⟩} = .error .typeMismatch := by rfl

private def rejected (p : Program) : Bool := p.validate matches .error _

private def cold (term : Term) : Program := { program with
  bodies := [{ applyTwice with blocks := applyTwice.blocks ++ [⟨[], term⟩] }, identity, accumulate] }

-- Validate every candidate, including unreachable invocations and unused tags.
example : rejected (cold (.invoke 0 [1, 2] [.local 2, .local 1] 3 2)) := by rfl
example : rejected (cold (.invoke 0 [2, 8] [.local 2, .local 1] 3 2)) := by rfl
example : rejected (cold (.invoke 0 [2] [.local 2, .local 1] 3 2)) := by rfl
example : rejected (cold (.invoke 0 [2, 1] [.local 1, .local 1] 3 2)) := by rfl
example : rejected (cold (.invoke 0 [2, 1] [.local 2] 3 2)) := by rfl
example : rejected (cold (.invoke 0 [2, 1] [.local 2, .local 1] 3 9)) := by rfl
example : rejected (cold (.invoke ⟨0, [.variantPayload 0 0]⟩ [2, 1]
    [.local 2, .local 1] 3 2)) := by rfl
example : rejected { program with layouts := [.callable []] } := by rfl
example : rejected { program with layouts := [.callable [[num], [.shared num]]] } := by rfl
example : rejected { program with layouts := [.callable [[num], [.boxed env]]] } := by rfl

private def ownedLayouts := [Layout.callable [[.boxed num]]]
private def boxed (n : Int) := Value.boxed num (.present (int n) .nil)

-- Moving a box into a capture and moving the closure itself preserve the
-- same borrowed allocation. The capture still owns the box after the move.
private def moveClosure (copy : Bool) : Program :=
  let body : Body := {
    locals := [⟨.boxed num, .parameter⟩, ⟨.shared num, .temporary⟩, ⟨env, .binding⟩,
      ⟨env, .temporary⟩, ⟨num, .returnValue⟩]
    entry := 0, returnLocal := 4
    blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
      .borrowShared ⟨0, [.dereference]⟩ 1, .construct (some 0) [.local 0] 2,
      if copy then .copy 2 3 else .move 2 3,
      .copy ⟨1, [.dereference]⟩ 4, .drop 1 .lastUse, .drop 3 .scopeExit], .ret⟩] }
  ⟨[body], 0, ownedLayouts⟩

example : (moveClosure false).validate = .ok () := by rfl
example : execute (moveClosure false) [boxed 14] 16 = .stopped (.returned (int 14)) := by rfl
example : rejected (moveClosure true) := by rfl
example : execute (moveClosure true) [boxed 14] 16 =
    .stopped (.failed ⟨0, 0, 6⟩ .typeMismatch) := by rfl

private def consume : Body where
  locals := [⟨.exclusive env, .parameter⟩, ⟨.boxed num, .temporary⟩, ⟨num, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 1, .storageLive 2, .move capture 1], .intrinsic (.unbox (.local 1)) 2 1⟩,
    ⟨[], .ret⟩]

private def takeCapture (again : Bool) : Program :=
  let body : Body := {
    locals := [⟨.boxed num, .parameter⟩, ⟨env, .binding⟩, ⟨.exclusive env, .temporary⟩,
      ⟨num, .returnValue⟩]
    entry := 0, returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .construct (some 0) [.local 0] 1,
        .borrowExclusive 1 2], .invoke 1 [1] [.local 2] 3 1⟩,
      if again then ⟨[.borrowExclusive 1 2], .invoke 1 [1] [.local 2] 3 2⟩ else ⟨[], .ret⟩,
      ⟨[], .ret⟩] }
  ⟨[body, consume], 0, ownedLayouts⟩

-- A consumed capture stays vacant in the caller. A later borrow cannot
-- silently reconstruct the consumed value.
example : (takeCapture false).validate = .ok () := by rfl
example : execute (takeCapture false) [boxed 42] 20 = .stopped (.returned (int 42)) := by rfl
example : execute (takeCapture true) [boxed 42] 20 =
    .stopped (.failed ⟨0, 1, 0⟩ .uninitialized) := by rfl

end SomeLang.Tests.Dispatch
