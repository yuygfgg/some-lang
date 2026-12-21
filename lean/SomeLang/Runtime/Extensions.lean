import SomeLang.Runtime.Atomic
import SomeLang.Runtime.Generator
import SomeLang.Runtime.Matrix
import SomeLang.Runtime.Shared
import SomeLang.Runtime.Task

/-! Resource operations use the ordinary MIR stack and cleanup machinery. -/

namespace SomeLang.Runtime.Extensions

def release (kind : HandleKind) (id : Nat) : Eval Release :=
  match kind with
  | .generator => dropGenerator id
  | .atomic => dropAtomic id
  | .shared => dropPackage id
  | .claim => throw .exclusiveConflict
  | .task | .taskGroup => throw .externalSurvivor
  | .matrix => dropMatrix id
  | .rowView => dropView id

/-- Commit publication before a destructor can suspend this task.
Run the last owner's cleanup between publication and the next instruction. -/
private def releasePackage (roots allocations : List Nat) : Eval Unit := do
  if roots.isEmpty then return
  scheduleCleanup roots (allocations.map Work.release)
  if ← hasUserCleanup roots then enqueue [.boundary]

private def intrinsic (op : Intrinsic) (args : List Operand) (dst next : Nat) : Eval Unit := do
  match op with
  | .ffiIsNull =>
    let [arg] := args | throw .badArguments
    let .pointer id ← consume arg | throw .typeMismatch
    installLocal dst (.scalar (.bool (id == 0)))
  | .taskGroupNew | .taskGroupWait | .requestCancel | .cancelRequested =>
    return ← taskIntrinsic op args dst next
  | .atomicNew | .atomicLoad | .atomicStore | .atomicExchange
  | .atomicCompareExchange | .atomicFetchAdd | .atomicFetchSub => atomic op args dst
  | .sharedNew | .sharedRetain | .sharedTryClaim | .claimMut | .sharedPublish | .sharedRelease =>
    let (roots, allocations) ← shared op args dst
    releasePackage roots allocations
  | .matrixFromValues | .matrixRows | .rowCount | .columnCount | .splitRows
  | .takeRow | .appendRows | .tryRowLayout | .elementMut | .recombineRows =>
    matrixIntrinsic op args dst
  | _ => throw .badArguments
  jump next

def call (target : Target) (args : List Operand) (dst next : Nat) : Eval Unit :=
  match target with
  | .generatorConstructor body => newGenerator body args dst next
  | .generatorResume receiver => resumeGenerator receiver dst next
  | .spawn bodies => spawn bodies args false dst next
  | .spawnIn bodies => spawn bodies args true dst next
  | .join => joinTask args dst next
  | .intrinsic op => intrinsic op args dst next
  | _ => throw .badArguments

def hooks : Hooks where
  call
  suspend
  completeGenerator
  finishGenerator
  returnTask
  finishTask
  release
  schedule := fun choice => schedule choice
  selectTask
  checkOwnerReturn

end SomeLang.Runtime.Extensions
