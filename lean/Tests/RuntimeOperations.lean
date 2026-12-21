import Lean.Elab.Command
import SomeLang.Runtime.Assertion

/-! Check hand-written programs against the same runtime as compiled MIR.
These cases exercise invalid arguments, call boundaries and ownership. -/

namespace SomeLang.Tests.RuntimeOperations

private def check (p : Program) (args : List Value) (expected : Outcome) : IO Unit := do
  let result := execute p args 64
  unless result == .stopped expected do
    throw <| IO.userError s!"expected {repr expected}, got {repr result}"

private def num := Ty.int .i64
private def int (n : Int) := Value.int .i64 n

namespace Calls

private def scalar : Body where
  locals := [⟨num, .parameter⟩, ⟨num, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .copy 0 1], .ret⟩]

private def caller : Body := { scalar with
  blocks := [⟨[.storageLive 1], .call (.direct 0) [.local 0] 1 1⟩, ⟨[], .ret⟩] }

private def call (target : Body) : Program :=
  { bodies := [target, caller], entry := 1, layouts := [] }

-- The first frame owns the moved argument until it returns. An abort
-- retains the callee's program point.
run_cmd do
  let p := call scalar
  for bad in [[], [.bool true], [int (2^63)]] do
    check p bad (.failed ⟨1, 0, 0⟩ .badArguments)
  check { p with entry := 2 } [] (.failed ⟨2, 0, 0⟩ .unknownBody)
  check p [int 7] (.returned (int 7))
  check (call {scalar with blocks := [⟨[], .abort⟩]}) [int 7]
    (.failed ⟨0, 0, 0⟩ (.abort .sourceAbort))
  check (call {scalar with blocks := [⟨[], .unreachable⟩]}) [int 7]
    (.failed ⟨0, 0, 0⟩ .unreachable)
  let .running s := Runtime.execute p [int 7] 2 | throwError "missing callee"
  unless s.stack.map (·.point) == [⟨0, 0, 0⟩, ⟨1, 0, 1⟩] do throwError "incorrect suspended caller"
  unless s.observeLocal 0 matches .ok (.live (some (.int .i64 7))) do throwError "argument lost"
  unless s.observeLocal 1 matches .ok .dead do throwError "result live before storageLive"
  let .running t := Runtime.run 3 (.running s) | throwError "missing continuation"
  unless t.point == ⟨1, 1, 0⟩ do throwError "returned to the wrong block"
  unless t.observeLocal 0 matches .ok (.live none) do throwError "moved argument still present"

private def floatBits : Program where
  bodies := [⟨[⟨.float .f32, .parameter⟩, ⟨.float .f32, .temporary⟩, ⟨.int .u32, .returnValue⟩], 0, 2,
    [⟨[.storageLive 1, .storageLive 2, .unary .neg (.local 0) 1],
      .call (.intrinsic .bitCast) [.local 1] 2 1⟩, ⟨[], .ret⟩]⟩]
  entry := 0
  layouts := []

run_cmd do
  check floatBits [.float .f32 0] (.returned (.int .u32 0x80000000))
  check floatBits [.float .f32 (2^32)] (.failed ⟨0, 0, 0⟩ .badArguments)
  let .running t := Runtime.execute floatBits [.float .f32 0] 4 | throwError "missing continuation"
  unless t.observeLocal 1 matches .ok (.live none) do throwError "bit_cast kept its argument"

private def destructor : Body :=
  ⟨[⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.unit, .returnValue⟩], 0, 1,
    [⟨[.storageLive 1], .ret⟩]⟩

private def cleanup (ops : List Op) : Program where
  entry := 0
  layouts := [.record 10 []]
  destructors := [(.aggregate 0, 1)]
  bodies := [
    ⟨[⟨.aggregate 0, .parameter⟩, ⟨.unit, .returnValue⟩], 0, 1,
      [⟨[.storageLive 1] ++ ops, .ret⟩]⟩, destructor]

-- A suspended drop retains its source point. An implicit drop on return
-- finishes the return in the step that drains the pending cleanup.
run_cmd do
  let args := [Value.aggregate 0 none .nil]
  for ops in [[], [Op.drop 0 .explicitDrop]] do
    let p := cleanup ops
    let .running s := Runtime.execute p args 2 | throwError "missing destructor"
    unless s.stack.map (·.point) == [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] do throwError "caller advanced too early"
    unless execute p args (5 + ops.length) == .stopped (.returned .unit) do
      throwError "cleanup did not resume the interrupted instruction"

private def failedCheck : Block :=
  ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool false))], .ret⟩

-- Both fields of the outer package refer to one inner payload. The
-- second release runs its destructor before the caller checks the site.
private def nestedShared : Program where
  entry := 0
  layouts := [.record 10 [], .tuple [], .tuple [.aggregate 1, .aggregate 1], .tuple []]
  resources := [(1, .shared (.aggregate 0)), (3, .shared (.aggregate 2))]
  destructors := [(.aggregate 0, 1)]
  bodies := [
    ⟨[⟨.aggregate 0, .temporary⟩, ⟨.aggregate 1, .binding⟩, ⟨.shared (.aggregate 1), .temporary⟩,
      ⟨.aggregate 1, .binding⟩, ⟨.aggregate 2, .temporary⟩, ⟨.aggregate 3, .binding⟩,
      ⟨.unit, .returnValue⟩], 0, 6, [
      ⟨(List.range 7).map .storageLive ++ [.construct none [] 0],
        .call (.intrinsic .sharedNew) [.local 0] 1 1⟩,
      ⟨[.borrowShared 1 2], .call (.intrinsic .sharedRetain) [.local 2] 3 2⟩,
      ⟨[.construct none [.local 1, .local 3] 4], .call (.intrinsic .sharedNew) [.local 4] 5 3⟩,
      ⟨[], .call (.intrinsic .sharedRelease) [.local 5] 6 4⟩,
      failedCheck]⟩, destructor]

-- An owned operand can also suspend a jump while its elements are dropped.
private def ownedLength : Program where
  entry := 0
  layouts := [.record 10 []]
  destructors := [(.aggregate 0, 1)]
  bodies := [
    ⟨[⟨.aggregate 0, .temporary⟩, ⟨.array (.aggregate 0), .temporary⟩, ⟨.int .usize, .returnValue⟩], 0, 2,
      [⟨[.storageLive 0, .storageLive 1, .storageLive 2, .construct none [] 0, .construct none [.local 0] 1],
        .call (.intrinsic .len) [.local 1] 2 1⟩, failedCheck]⟩, destructor]

run_cmd do
  -- Publication completes before the last owner's destructor starts.
  let .running waiting := Runtime.execute nestedShared [] 14 | throwError "missing release"
  unless waiting.point == ⟨0, 4, 0⟩ do throwError "the nested destructor ran during release"
  let .running cleanup := Runtime.step waiting | throwError "missing shared cleanup"
  unless cleanup.point == ⟨1, 0, 0⟩ do throwError "the last handle skipped its destructor"
  check nestedShared [] (.failed ⟨0, 4, 1⟩ (.assertionFailed 0))
  check ownedLength [] (.failed ⟨0, 1, 1⟩ (.assertionFailed 0))

-- The marker at the head of the new block must be visible to the scan.
example : Runtime.Assertion.inspect nestedShared 0 0 64 = some (.failed (.assertionFailed 0)) := by
  decide +kernel

example : Runtime.Assertion.inspect ownedLength 0 0 64 = some (.failed (.assertionFailed 0)) := by
  decide +kernel

end Calls

namespace Projection

private def layouts : List Layout :=
  [.tuple [.int .i64], .record 7 [(41, .aggregate 0), (12, .bool)],
    .enumTy 8 [(3, [.aggregate 1]), (4, [])]]

private def composite : Body where
  locals := [⟨.aggregate 0, .binding⟩, ⟨.aggregate 1, .binding⟩,
    ⟨.aggregate 2, .parameter⟩, ⟨.int .i64, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 3], .switchTag 2 [(3, 1), (4, 2)]⟩,
    ⟨[.move ⟨2, [.variantPayload 3 0, .field 41, .tupleField 0]⟩ 3], .ret⟩,
    ⟨[.constant (.int .i64 (-1)) 3], .ret⟩]

private def nested : Program := { bodies := [composite], entry := 0, layouts }
private def tuple (n : Int) : Value := .aggregate 0 none (.present (.int .i64 n) .nil)
private def record (nested : Fields) : Value := .aggregate 1 none nested
private def variant (v : Value) : Value := .aggregate 2 (some 3) (.present v .nil)
private def item (n : Int) : Value := variant (record (.ofList [tuple n, .bool false]))

run_cmd do
  check nested [item 9] (.returned (int 9))
  check nested [.aggregate 2 (some 4) .nil] (.returned (int (-1)))
  for v in [variant (record (.empty 2)), item (2^63)] do
    check nested [v] (.failed ⟨0, 0, 0⟩ .badArguments)

-- An index is evaluated at borrow time. Reassigning it cannot redirect
-- a later write through the reference.
private def indexed : Program where
  layouts := [.inlineArray num 2]
  entry := 0
  bodies := [{
    locals := [⟨.aggregate 0, .parameter⟩, ⟨.int .usize, .parameter⟩,
      ⟨.exclusive num, .temporary⟩, ⟨.aggregate 0, .returnValue⟩]
    entry := 0, returnLocal := 3
    blocks := [⟨[.storageLive 2, .storageLive 3, .borrowExclusive ⟨0, [.index 1]⟩ 2,
      .drop 1 .assignmentOverwrite, .constant (.int .usize 0) 1,
      .drop ⟨2, [.dereference]⟩ .assignmentOverwrite, .constant (int 9) ⟨2, [.dereference]⟩,
      .drop 2 .lastUse, .move 0 3], .ret⟩]
  }]

run_cmd do
  let data := fun i => Value.aggregate 0 none (.ofList [int 7, int i])
  check indexed [data 8, .int .usize 1] (.returned (data 9))
  check indexed [data 8, .int .usize 2] (.failed ⟨0, 0, 2⟩ (.abort .boundsFailure))

end Projection

namespace Dispatch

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
      .copy 1 5, .borrowExclusive 0 2], .call (.callable 0 [2, 1]) [.local 2, .local 5] 4 1⟩,
    ⟨[.borrowExclusive 0 2], .call (.callable 0 [2, 1]) [.local 2, .local 1] 3 2⟩,
    ⟨[], .ret⟩]

private def program : Program :=
  { bodies := [applyTwice, identity, accumulate], entry := 0, layouts }

-- The closure tag selects the body. A repeated call reads the previous
-- invocation's update through the same environment cell.
run_cmd do
  check program [counter 7, int 2] (.returned (int 11))
  check program [plain, int 2] (.returned (int 2))
  check program [counter (2^63 - 1), int 1] (.failed ⟨2, 0, 4⟩ (.abort .arithmeticOverflow))
  for bad in [Value.aggregate 0 (some 1) (.ofList [int 7]), .aggregate 0 (some 2) .nil] do
    check program [bad, int 1] (.failed ⟨0, 0, 0⟩ .badArguments)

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
  { bodies := [body], entry := 0, layouts := ownedLayouts }

private def consume : Body where
  locals := [⟨.exclusive env, .parameter⟩, ⟨.boxed num, .temporary⟩, ⟨num, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 1, .storageLive 2, .move capture 1], .call (.intrinsic .unbox) [.local 1] 2 1⟩,
    ⟨[], .ret⟩]

private def takeCapture (again : Bool) : Program :=
  let body : Body := {
    locals := [⟨.boxed num, .parameter⟩, ⟨env, .binding⟩, ⟨.exclusive env, .temporary⟩,
      ⟨num, .returnValue⟩]
    entry := 0, returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .construct (some 0) [.local 0] 1,
        .borrowExclusive 1 2], .call (.callable 1 [1]) [.local 2] 3 1⟩,
      if again then ⟨[.borrowExclusive 1 2], .call (.callable 1 [1]) [.local 2] 3 2⟩ else ⟨[], .ret⟩,
      ⟨[], .ret⟩] }
  { bodies := [body, consume], entry := 0, layouts := ownedLayouts }

run_cmd do
  check (moveClosure false) [boxed 14] (.returned (int 14))
  check (moveClosure true) [boxed 14] (.failed ⟨0, 0, 6⟩ .exclusiveConflict)
  check (takeCapture false) [boxed 42] (.returned (int 42))
  check (takeCapture true) [boxed 42] (.failed ⟨0, 1, 0⟩ .uninitialized)

end Dispatch

namespace Vacancy

private def layouts : List Layout := [
  .enumTy 10 [(8, [.unit]), (9, [.int .i64])],
  .record 11 [(5, .int .i64), (7, .int .i64)]]

private def errorValue (n : Int) := Value.aggregate 0 (some 9) (.ofList [int n])
private def resultDecl := Local.mk (.aggregate 0) .returnValue
private def marked := LocalRole.vacantParameter 9

private def consume : Body where
  locals := [⟨.exclusive num, marked⟩, resultDecl, ⟨num, .temporary⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .storageLive 2, .move ⟨0, [.dereference]⟩ 2,
    .drop 0 .lastUse, .construct (some 9) [.local 2] 1], .ret⟩]

-- Write back to the originally selected field. The caller repairs that
-- field without changing its sibling.
private def pair (x y : Int) := Value.aggregate 1 none (.ofList [int x, int y])
private def partialPair := Value.aggregate 1 none (.vacant (.present (int 8) .nil))
private def field : Place := ⟨0, [.field 5]⟩

private def repair : Body where
  locals := [⟨.aggregate 1, .parameter⟩, ⟨.exclusive (.int .i64), .temporary⟩,
    ⟨.aggregate 0, .temporary⟩, ⟨.aggregate 1, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 1, .storageLive 2, .borrowExclusive field 1], .call (.direct 0) [.local 1] 2 1⟩,
    ⟨[.constant (int 9) field, .storageLive 3, .move 0 3], .ret⟩]

private def partialError : Body where
  locals := [⟨.exclusive (.aggregate 1), marked⟩, resultDecl]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .drop ⟨0, [.dereference, .field 5]⟩ .explicitDrop,
    .construct (some 9) [.constant (int 2)] 1], .ret⟩]

run_cmd do
  let one : Program := { bodies := [consume], entry := 0, layouts }
  check one [.unique (int 7)] (.returned (errorValue 7) [.vacant])
  let partialResult := { one with bodies := [partialError] }
  check partialResult [.unique (pair 7 8)] (.returned (errorValue 2) [.present partialPair])
  check partialResult [.unique partialPair] (.failed ⟨0, 0, 0⟩ .badArguments)
  let repairs := { one with bodies := [consume, repair], entry := 1 }
  let .running s := Runtime.execute repairs [pair 7 8] 10 | throwError "missing repair"
  let .ok observed := s.observeLocal 0 | throwError "missing pair"
  unless observed == .present partialPair do throwError "wrong field consumed"
  check repairs [pair 7 8] (.returned (pair 9 8))

end Vacancy

namespace Split

private def int := Ty.int .i64
private def slice := Ty.exclusiveSlice int
private def pair := Ty.aggregate 0
private def layouts := [Layout.tuple [slice, slice]]
private def number (x : Int) := Value.int .i64 x
private def index (x : Int) := Value.int .usize x
private def data (xs : List Int) := Fields.ofList (xs.map number)

private def body : Body where
  locals := [⟨.array int, .parameter⟩, ⟨slice, .temporary⟩, ⟨.int .usize, .parameter⟩,
    ⟨pair, .temporary⟩, ⟨pair, .binding⟩, ⟨.array int, .binding⟩, ⟨slice, .binding⟩,
    ⟨slice, .binding⟩, ⟨int, .returnValue⟩]
  entry := 0
  returnLocal := 8
  blocks := [⟨[.storageLive 1, .storageLive 3, .borrowExclusive ⟨0, [.subslice none none]⟩ 1],
    .call (.intrinsic .splitAt) [.local 1, .local 2] 3 1⟩,
    ⟨[.storageLive 4, .storageLive 6, .storageLive 7, .storageLive 8, .move 3 4,
      .move ⟨4, [.tupleField 0]⟩ 6, .move ⟨4, [.tupleField 1]⟩ 7, .drop 6 .lastUse,
      .drop 7 .lastUse, .constant (number 9) 8], .ret⟩]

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
      .drop 0 .lastUse], .call (.intrinsic .splitAt) [.local 1, .local 2] 3 1⟩,
    ⟨[.move ⟨3, [.tupleField 1]⟩ 4], .call (.direct 1) [.local 4] 5 2⟩,
    ⟨[.drop 3 .lastUse], .ret⟩]

run_cmd do
  let split : Program := { bodies := [body], entry := 0, layouts }
  let xs := data [10, 20, 30, 40]
  for i in [0, 2, 4] do
    check split [.array int 4 xs, index i] (.returned (number 9))
  check split [.array int 4 xs, index 5] (.failed ⟨0, 0, 3⟩ (.abort .boundsFailure))
  let nested : Program := { bodies := [caller, change], entry := 0, layouts }
  check nested [.uniqueSlice int xs] (.returned .unit [.present (.buffer int (data [10, 20, 99, 40]))])

end Split

namespace Nested

private def array (elem : Ty) (capacity : Nat) (items : List Value) :=
  Value.array elem capacity (.ofList items)
private def row := Ty.array num
private def matrix := Ty.array row
private def line (n : Int) := array num 1 [int n]

-- The same call grows a row through the whole array or a subslice.
-- In both cases the second row retains any preexisting hole.
private def appendRow (parameter : Ty) (index : Int) : Body where
  locals := [⟨parameter, .parameter⟩, ⟨num, .parameter⟩, ⟨.int .usize, .temporary⟩,
    ⟨.exclusive row, .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [
    ⟨[.storageLive 2, .storageLive 3, .storageLive 4, .constant (.int .usize index) 2,
      .borrowExclusive ⟨0, [.dereference, .index 2]⟩ 3],
      .call (.intrinsic .push) [.local 3, .local 1] 4 1⟩,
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
      .call (.direct 1) [.local (if window then 4 else 0), .local 1] 2 1⟩,
    ⟨[], .ret⟩]

private def growRow (window hole : Bool) : Program :=
  let target := if window then appendRow (.exclusiveSlice row) 0 else appendRow (.exclusive matrix) 1
  { bodies := [caller window hole, target], entry := 0, layouts := [] }

run_cmd do
  let input := array row 2 [line 1, line 2]
  let withHole := Value.array num 2 (.vacant (.present (int 9) .nil))
  for window in [false, true] do
    for hole in [false, true] do
      let newRow := if hole then withHole else array num 2 [int 2, int 9]
      check (growRow window hole) [.unique input, int 9]
        (.returned .unit [.present (array row 2 [line 1, newRow])])
    let target := { growRow window false with entry := 1 }
    let bad := if window then Value.uniqueSlice row (.ofList [withHole])
      else .unique (array row 1 [withHole])
    check target [bad, int 9] (.failed ⟨1, 0, 0⟩ .badArguments)

end Nested

end SomeLang.Tests.RuntimeOperations
