import SomeLang.Runtime
import Lean.Elab.Command

/-!
Run pure MIR without the compiler. Some fixtures intentionally violate
the source ownership rules to check fault paths in the machine.
-/

namespace SomeLang.Runtime.ExtensionTests

private def tags : Tags := {
  optionSome := 10, optionNone := 11, resultOk := 20, resultErr := 21
  parseInvalid := 22, layoutSourceMismatch := 30, layoutMismatch := 31
  layoutIncompleteCoverage := 32 }

private def fails (p : Program) (expected : Fault) : Bool :=
  match execute p [] 256 with
  | .stopped (.failed _ error) => error == expected
  | _ => false

private def checkResult (status : Status) (expected : Value) : Bool :=
  match run 256 status with
  | .stopped out@(.returned _ s) =>
    let e := s.extra
    e.generators.isEmpty && e.matrices.isEmpty && e.views.isEmpty && e.atomics.isEmpty &&
      e.packages.isEmpty && e.outstanding.isEmpty && e.groups.isEmpty && e.tasks.size == 1 &&
      s.loans.isEmpty && (match out.erase with
        | .ok (.returned v []) => v == expected
        | _ => false)
  | _ => false

-- The child returns the cancellation flag as observed at one instruction.
private def cancellation : Program where
  entry := 0
  layouts := [.callable [[]], .tuple []]
  resources := [(1, .task .bool)]
  bodies := [
    { locals := [⟨.aggregate 0, .temporary⟩, ⟨.aggregate 1, .binding⟩,
                 ⟨.shared (.aggregate 1), .temporary⟩, ⟨.unit, .temporary⟩, ⟨.bool, .returnValue⟩]
      entry := 0, returnLocal := 4
      blocks := [
        ⟨[.storageLive 0, .construct (some 0) [] 0, .storageLive 1,
          .storageLive 2, .storageLive 3, .storageLive 4], .call (.spawn [1]) [.local 0] 1 1⟩,
        ⟨[.borrow .shared 1 2], .call (.intrinsic .requestCancel) [.local 2] 3 2⟩,
        ⟨[], .call .join [.local 1] 4 3⟩, ⟨[], .ret⟩] },
    { locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.bool, .returnValue⟩]
      entry := 0, returnLocal := 1
      blocks := [⟨[.storageLive 1], .call (.intrinsic .cancelRequested) [] 1 1⟩, ⟨[], .ret⟩] }]

private def choose (id : Nat) : Status → Status
  | .running s => step s (some id)
  | stopped => stopped

private def afterSpawn := run 7 (init cancellation [])

#guard checkResult afterSpawn (.bool false)
#guard checkResult (choose 0 (choose 0 afterSpawn)) (.bool true)

private def deadlocked : Extra where
  tasks := (default : Extra).tasks.insert 0 { status := .waiting 0 }

#guard deadlocked.runnable.isEmpty
#guard deadlocked.dispatch [] none matches .error .stalled

run_cmd do
  let .running s := afterSpawn | throwError "spawn did not schedule its child"
  unless s.extra.runnable == [1, 0] do throwError "incorrect task order"
  unless step s (some 99) matches .stopped (.failed _ .invalidIdentity) do
    throwError "unknown task was selected"
  let .running parked := choose 0 (choose 0 (choose 0 afterSpawn))
    | throwError "join did not park"
  unless (parked.extra.tasks.get? 0).any (·.status == .waiting 1) do
    throwError "parent is not waiting for the child"
  unless step parked (some 0) matches .stopped (.failed _ .invalidIdentity) do
    throwError "a waiting task was selected"
  unless checkResult (.running parked) (.bool true) do throwError "join did not resume"

private def unjoined : Program where
  entry := 0
  layouts := [.tuple []]
  resources := [(0, .taskGroup)]
  bodies := [{
    locals := [⟨.aggregate 0, .binding⟩, ⟨.unit, .returnValue⟩]
    entry := 0, returnLocal := 1
    blocks := [⟨[.storageLive 0], .call (.intrinsic .taskGroupNew) [] 0 1⟩, ⟨[], .ret⟩] }]

#guard fails unjoined .externalSurvivor

private def overflow : Program where
  entry := 0
  layouts := [.tuple []]
  resources := [(0, .atomic (.int .u8))]
  bodies := [{
    locals := [⟨.aggregate 0, .binding⟩, ⟨.shared (.aggregate 0), .temporary⟩,
               ⟨.int .u8, .returnValue⟩]
    entry := 0, returnLocal := 2
    blocks := [
      ⟨[.storageLive 0], .call (.intrinsic .atomicNew) [.constant (.int .u8 255)] 0 1⟩,
      ⟨[.storageLive 1, .storageLive 2, .borrow .shared 0 1],
        .call (.intrinsic .atomicFetchAdd) [.local 1, .constant (.int .u8 1)] 2 2⟩,
      ⟨[], .ret⟩] }]

#guard fails overflow (.abort .arithmeticOverflow)

-- The Option still owns the claim. Dropping the result without publishing
-- must fail even when another handle keeps the package alive.
private def unpublished : Program where
  entry := 0
  tags
  layouts := [.tuple [], .tuple [], .enumTy 0 [(10, [.aggregate 1]), (11, [])]]
  resources := [(0, .shared (.int .i64)), (1, .claim (.int .i64))]
  bodies := [{
    locals := [⟨.aggregate 0, .binding⟩, ⟨.shared (.aggregate 0), .temporary⟩,
               ⟨.aggregate 2, .binding⟩, ⟨.unit, .returnValue⟩]
    entry := 0, returnLocal := 3
    blocks := [
      ⟨[.storageLive 0], .call (.intrinsic .sharedNew) [.constant (.int .i64 1)] 0 1⟩,
      ⟨[.storageLive 1, .storageLive 2, .borrow .shared 0 1],
        .call (.intrinsic .sharedTryClaim) [.local 1] 2 2⟩,
      ⟨[.drop 2 .explicitDrop], .ret⟩] }]

#guard fails unpublished .exclusiveConflict

-- A live yielded reference pins the generator and suspends further resumes.
private def lending (beforeResume : List Op) (receiver : Nat) : Program where
  entry := 0
  tags
  layouts := [.tuple [], .enumTy 0 [(10, [.exclusive (.int .i64)]), (11, [])]]
  resources := [(0, .generator 1)]
  bodies := [
    { locals := [⟨.aggregate 0, .binding⟩, ⟨.aggregate 1, .binding⟩,
                 ⟨.aggregate 1, .temporary⟩, ⟨.aggregate 1, .returnValue⟩, ⟨.aggregate 0, .binding⟩]
      entry := 0, returnLocal := 3
      blocks := [
        ⟨[.storageLive 0, .storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4],
          .call (.generatorConstructor 1) [] 0 1⟩,
        ⟨[], .call (.generatorResume 0) [] 1 2⟩,
        ⟨beforeResume, .call (.generatorResume receiver) [] 2 3⟩,
        ⟨[], .call (.generatorResume receiver) [] 3 4⟩,
        ⟨[], .ret⟩] },
    { locals := [⟨.unit, .returnValue⟩, ⟨.int .i64, .binding⟩,
                 ⟨.exclusive (.int .i64), .temporary⟩]
      entry := 0, returnLocal := 0
      blocks := [
        ⟨[.storageLive 1, .storageLive 2, .constant (.int .i64 5) 1, .borrow .exclusive 1 2],
          .suspend (.local 2) 1 [1, 2]⟩,
        ⟨[], .completeGenerator⟩] }]

#guard fails (lending [] 0) .externalSurvivor
#guard fails (lending [.move 0 4] 4) .moveBlockedByLoan
#guard fails (lending [.drop 0 .explicitDrop] 0) .externalSurvivor
#guard checkResult (init (lending [.drop 1 .explicitDrop, .move 0 4] 4) [])
  (.aggregate 1 (some 11) .nil)

private def packages (claimed : Bool) : State :=
  let handle : Cell := { allocation := 0, ty := .aggregate 0, value := some (.handle .shared 0) }
  let payload : Cell := { allocation := 1, ty := .int .i64, value := some (.scalar (.int .i64 9)) }
  let group : Package := { payload := 2, references := if claimed then 3 else 2, claimed }
  { program := default
    cells := ((∅ : NatIndex Cell).insert 0 handle |>.insert 1 handle |>.insert 2 payload)
    extra := { packages := (default : Extra).packages.insert 0 group } }

#guard ((tree [0] (packages false)).toOption.map Prod.fst) == some [0]
#guard ((tree [0, 0] (packages false)).toOption.map Prod.fst) == some [0, 0]
#guard ((tree [0, 1] (packages false)).toOption.map Prod.fst) == some [0, 1, 2]
#guard ((tree [0, 1] (packages true)).toOption.map Prod.fst) == some [0, 1]

-- The child targets the payload. Its parent still pins the claim in cell 0.
private def reborrow : State :=
  let claim : Cell := { allocation := 0, ty := .aggregate 1, value := some (.handle .claim 0) }
  let item : Reference := { cell := 2, allocation := 1, mode := .exclusive, authority := [1], holder := 7 }
  let slot : Cell := { allocation := 0, ty := .exclusive (.int .i64), value := some (.ref item) }
  let s := packages true
  { s with
    cells := (s.cells.insert 0 claim).insert 1 slot
    loans := [
      { id := 1, mode := .exclusive, target := [2], addresses := [2], parents := [0], holders := [7] },
      { id := 0, mode := .exclusive, target := [0], addresses := [0], parents := [], holders := [] }] }

#guard ((cleanupOrder [0, 1] false reborrow).toOption.map Prod.fst) == some [1, 0]

private def rows (ids : Array Nat) : RowView := {
  source := 7, layout := .indices ids
  dependencies := [{ cell := 1, allocation := 3, mode := .exclusive, authority := [2], holder := 6 }] }

private def splitOwners : Extra where
  views := ((default : Extra).views.insert 0 (rows #[1])).insert 1 (rows #[0, 2])

#guard (splitOwners.internalViewHolders [0]).isEmpty
#guard splitOwners.internalViewHolders [0, 1] == [6]
#guard (rows #[1]).combine (rows #[1]) 3 false matches .error .permissionInvariant
#guard (rows #[1]).combine (rows #[2]) 3 true matches .error .permissionInvariant
#guard (rows #[1]).combine {rows #[0] with source := 9} 2 true matches .error .invalidIdentity
#guard ((rows #[1]).combine (rows #[0, 2]) 3 true).toOption.map (·.layout.rows) == some #[0, 1, 2]

private def even := RowLayout.indices #[0, 2]

#guard even.compact tags 3 0 2 2 matches .ok (.stride 0 2 2)
#guard even.compact tags 3 0 1 2 matches .error 32
#guard even.compact tags 3 0 2 1 matches .error 31
#guard even.compact tags 3 0 2 0 matches .error 31
#guard even.compact tags 3 0 (2^64 - 1) 2 matches .error 31

end SomeLang.Runtime.ExtensionTests
