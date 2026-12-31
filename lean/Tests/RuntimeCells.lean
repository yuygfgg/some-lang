import SomeLang.Runtime
import SomeLang.Runtime.Assertion
import Lean

/-! Check the cell-based MIR machine independently of the compiler bridge. -/

namespace SomeLang.Runtime.Tests

private def number : Ty := .int .i64
private def ptr : Ty := .exclusive number
private def n (x : Int) : Value := .int .i64 x
private def deref (i : Nat) : Place := ⟨i, [.dereference]⟩

private def relay : Body := {
  locals := [⟨ptr, .parameter⟩, ⟨ptr, .returnValue⟩]
  returnLocal := 1
  entry := 0
  blocks := [⟨[.storageLive 1, .borrow .exclusive (deref 0) 1], .ret⟩] }

private def returned : Program := {
  layouts := []
  entry := 0
  bodies := [{
    locals := [⟨number, .parameter⟩, ⟨number, .returnValue⟩, ⟨ptr, .temporary⟩,
      ⟨ptr, .temporary⟩, ⟨number, .temporary⟩]
    returnLocal := 1
    entry := 0
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
        .borrow .exclusive 0 2], .call (.direct 1) [.local 2] 3 1⟩,
      ⟨[.copy (deref 3) 4, .drop (deref 3) .assignmentOverwrite,
        .binary .add (.local 4) (.constant (n 2)) (deref 3),
        .drop 3 .explicitDrop, .copy 0 1], .ret⟩] }, relay] }

private def counter : Place := ⟨0, [.dereference, .field 7, .dereference]⟩

private def hook : Body := {
  locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.unit, .returnValue⟩,
    ⟨number, .temporary⟩, ⟨number, .temporary⟩]
  returnLocal := 1
  entry := 0
  blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3,
    .copy counter 2, .copy ⟨0, [.dereference, .field 8]⟩ 3, .drop counter .assignmentOverwrite,
    .binary .add (.local 2) (.local 3) counter], .ret⟩] }

private def partialRecord : Program := {
  layouts := [.record 1 [(7, ptr), (8, number)], .record 2 [(90, .aggregate 0), (91, .aggregate 0)]]
  destructors := [(.aggregate 0, 1), (.aggregate 1, 2)]
  entry := 0
  bodies := [{
    locals := [⟨number, .parameter⟩, ⟨number, .returnValue⟩, ⟨ptr, .temporary⟩,
      ⟨.aggregate 1, .binding⟩]
    returnLocal := 1
    entry := 0
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .borrow .exclusive 0 2,
        .construct none [.local 2, .constant (n 5)] ⟨3, [.field 90]⟩,
        .drop 3 .explicitDrop, .copy 0 1], .ret⟩] }, hook, {
    locals := [⟨.exclusive (.aggregate 1), .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[], .abort⟩] }] }

private def sharedCopy : Program := {
  layouts := []
  entry := 0
  bodies := [{
    locals := [⟨number, .parameter⟩, ⟨.unit, .returnValue⟩, ⟨.shared number, .temporary⟩,
      ⟨.shared number, .temporary⟩, ⟨ptr, .temporary⟩]
    returnLocal := 1
    entry := 0
    blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
      .borrow .shared 0 2, .copy 2 3, .drop 2 .lastUse, .borrow .exclusive 0 4], .ret⟩] }] }

private def assertion : Program := {
  layouts := []
  entry := 0
  bodies := [{
    locals := [⟨.bool, .parameter⟩, ⟨.unit, .returnValue⟩]
    returnLocal := 1
    entry := 0
    blocks := [⟨[.proofStart 9, .proofAssert 9 (.local 0)], .ret⟩] }] }

-- A handle may mention a type with no constructor in this graph. A
-- fabricated write must fail before such a value could reach cleanup.
private def typeOnly : Program := {
  layouts := [.enumTy 42 []]
  resources := [(0, .typeOnly)]
  entry := 0
  bodies := [{
    locals := [⟨.aggregate 0, .binding⟩, ⟨.unit, .returnValue⟩]
    returnLocal := 1
    entry := 0
    blocks := [⟨[.storageLive 0, .constant (n 3) 0], .ret⟩] }] }

example {p : Program} {id : Nat} (mark : p.resources.lookup id = some .typeOnly) :
    ¬ Assertion.Independent p (.aggregate id) := by
  intro valid
  cases valid with
  | aggregate plain _ _ => simp [mark] at plain

private def constants : Eval (Reference × Reference × Reference) := do
  let .ref a ← literal (.bytes [0, 255, 17]) | throw .typeMismatch
  let .ref b ← literal (.bytes [0, 255, 17]) | throw .typeMismatch
  let .ref c ← literal (.bytes [0, 255]) | throw .typeMismatch
  return (a, b, c)

-- Children occur newest first. Narrowing must retain the parent's order
-- even when the children delegate cells in the opposite order.
private def narrowParent : Bool :=
  let grant (id : Nat) (cells parents : List Nat) : Grant :=
    { id, mode := .exclusive, target := cells, addresses := cells, parents, holders := [id] }
  let parent := { grant 0 [8, 5, 3] [] with sequence := true }
  let left := grant 1 [8] [0]
  let right := grant 2 [3] [0]
  let initial : State := { program := returned, loans := [right, left, parent] }
  match endHolder 0 initial with
  | .error _ => false
  | .ok (_, s) =>
    s.loans == [right, left, { parent with holders := [], target := [8, 3], addresses := [8, 3] }]

#guard narrowParent
example : narrowParent = true := by decide +kernel

-- The first column of a ragged block and the remaining columns have
-- disjoint footprints. Cell numbers need not follow storage order.
private def laneFootprints : Bool :=
  let source := whole 0 0 0 #[8, 5, 3, 9, 7, 1, 6, 4] number
  let lane := { source with length := 3, stride := 3 }
  let rest := { source with start := 1, length := 5, stride := 3, lanes := some 2 }
  lane.cells == [8, 9, 6] && rest.cells == [5, 3, 7, 1, 4] && !intersects lane.cells rest.cells

#guard laneFootprints
example : laneFootprints = true := by decide +kernel

-- The bridge reserves empty layouts for resources. Such a layout does
-- not make an empty record into a valid task, atomic or generator.
private def resourceInput (kind : Resource) (ty : Ty) : Program := {
  layouts := [if kind == .generator 1 then .tuple [] else .record 42 [],
              .tuple [.aggregate 0]]
  resources := [(0, kind)]
  entry := 0
  bodies := [{
    locals := [⟨ty, .parameter⟩, ⟨.unit, .returnValue⟩]
    returnLocal := 1
    entry := 0
    blocks := [⟨[], .ret⟩] }] }

private def check (p : Program) (inputs : List Value) (expected : SomeLang.Outcome) : IO Unit := do
  let .stopped result := execute p inputs 1000 | throw <| IO.userError "execution exhausted fuel"
  let .ok value := result.erase | throw <| IO.userError "could not project runtime result"
  unless value == expected do
    throw <| IO.userError s!"expected {repr expected}, got {repr value}"

run_cmd do
  check returned [n 40] (.returned (n 42))
  check partialRecord [n 37] (.returned (n 42))
  check sharedCopy [n 0] (.failed ⟨0, 0, 7⟩ .sharedConflict)
  check assertion [.bool true] (.returned .unit)
  check assertion [.bool false] (.failed ⟨0, 0, 1⟩ (.assertionFailed 9))
  check typeOnly [] (.failed ⟨0, 0, 1⟩ .invalidLayout)
  let initial : State := { program := typeOnly }
  let .ok ((a, b, c), s) := constants initial | throwError "byte literal failed"
  unless a.cell == b.cell && a.holder != b.holder && a.cell != c.cell &&
      s.byteConstants.length == 2 && s.loans.isEmpty do
    throwError "byte strings must share storage and have separate occurrences"
  for x in [Value.int .u8 (-1), .int .u8 256, .int .i64 42] do
    unless literal (.frozenSlice (.int .u8) (.present x .nil)) initial matches
        .error .badArguments do
      throwError "accepted an invalid byte literal"
  let fake := Value.aggregate 0 none .nil
  for kind in [Resource.task .unit, .atomic number, .generator 1] do
    for arg in [fake, .unique fake, .aggregate 1 none (.ofList [fake]),
        .array (.aggregate 0) 1 (.ofList [fake])] do
      let p := resourceInput kind arg.ty
      unless init p [arg] matches .stopped (.failed _ .badArguments) do
        throwError "accepted a fabricated {repr kind} input"
    let empty := Value.array (.aggregate 0) 0 .nil
    unless init (resourceInput kind empty.ty) [empty] matches .running _ do
      throwError "empty storage requires no resource handle"

end SomeLang.Runtime.Tests
