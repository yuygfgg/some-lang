import SomeLang.Runtime.Core
import SomeLang.Runtime.Arguments

/-!
A spawned closure moves into storage owned by its task. A join parks
without consuming its operand. Completion wakes the waiter, which then
retries the same instruction and moves the result out.
-/

namespace SomeLang.Runtime.Extensions

private def currentTask : Eval Nat := return (← get).extra.current

private def setGroup (id : Nat) (group : TaskGroup) : Eval Unit :=
  modifyExtra fun e => { e with groups := e.groups.insert id group }

private def ownedGroup (id : Nat) : Eval TaskGroup := do
  let group ← object Extra.groups id
  unless group.parent == (← currentTask) do throw .invalidIdentity
  return group

private def newGroup (dst : Nat) : Eval Unit := do
  let id ← freshHandle
  let owner := (← top).id
  register owner
  setGroup id { owner, parent := ← currentTask }
  installLocal dst (.handle .taskGroup id)

private def enroll (arg : Operand) : Eval Completion :=
  useReference arg .exclusive fun r => do
    let id ← handleId .taskGroup (← read r.cell)
    let group ← ownedGroup id
    setGroup id { group with active := group.active + 1 }
    return .group id

private def park (status : TaskStatus) : Eval Unit := do
  let id ← currentTask
  let t ← getTask id
  setTask id { t with status }

private def waitGroup (arg : Operand) (dst next : Nat) : Eval Unit := do
  let id ← handleId .taskGroup (← operand arg)
  let group ← ownedGroup id
  if group.active != 0 then return ← park (.waitingGroup id)
  let _ ← consume arg
  modifyExtra fun e => { e with groups := e.groups.erase id }
  discharge group.owner
  installUnit dst
  jump next

def taskIntrinsic (op : Intrinsic) (args : List Operand) (dst next : Nat) : Eval Unit := do
  match op, args with
  | .taskGroupNew, [] => newGroup dst
  | .taskGroupWait, [arg] => return ← waitGroup arg dst next
  | .requestCancel, [arg] =>
    useReference arg .shared fun r => do
      let id ← handleId .task (← read r.cell)
      let task ← getTask id
      setTask id { task with cancelled := true }
    installUnit dst
  | .cancelRequested, [] =>
    let task ← getTask (← currentTask)
    installLocal dst (.scalar (.bool task.cancelled))
  | _, _ => throw .badArguments
  jump next

def spawn (targets : List Nat) (args : List Operand) (grouped : Bool)
    (dst next : Nat) : Eval Unit := do
  let (worker, completion) ← match grouped, args with
    | false, [.local worker] => pure (worker, Completion.handle (← top).id none)
    | true, [group, .local worker] => pure (worker, ← enroll group)
    | _, _ => throw .badArguments
  let source ← localCell worker
  let body ← closureTarget source targets
  let frame ← freshFrame body .entry
  let [env] ← parameters frame | throw .badArguments
  let id := frame.id
  let environment ← newRoot (← cell source).ty
  relocate source environment
  put env (.ref (← borrow { cell := environment } .exclusive))
  match completion with
  | .handle owner _ =>
    register owner
    installLocal dst (.handle .task id)
  | .group _ => installUnit dst
  | .root => throw .invalidIdentity
  setTask id {
    stack := [{ frame with resume := .task id }]
    completion, environment := some environment }
  modifyExtra fun e => { e with ready := e.ready.enqueue id }
  jump next

def joinTask (args : List Operand) (dst next : Nat) : Eval Unit := do
  let [arg] := args | throw .badArguments
  let id ← handleId .task (← operand arg)
  let task ← getTask id
  let .handle owner waiter := task.completion | throw .invalidIdentity
  let .completed result := task.status | do
    if waiter.isSome then throw .invalidIdentity
    let parent ← currentTask
    setTask id { task with completion := .handle owner (some parent) }
    return ← park (.waiting id)
  let _ ← consume arg
  let c ← cell result
  if c.ty == .unit then installUnit dst
  else relocate result (← localCell dst)
  if c.ty == .unit && c.value.isSome then
    let _ ← take result
  releaseAllocation c.allocation
  modifyExtra fun e => { e with tasks := e.tasks.erase id }
  discharge owner
  jump next

/-- The handle retains the return cell until join. A grouped task has
no result recipient, so it drops its result after the environment. -/
def returnTask (id : Nat) : Eval Unit := do
  let f ← top
  unless f.id == id && id == (← currentTask) do throw .invalidIdentity
  checkOwnerReturn f.id
  let task ← getTask id
  let some env := task.environment | throw .invalidIdentity
  let result ← localCell (← bodyAt f.body).returnLocal
  let c ← cell result
  if c.ty != .unit && c.value.isNone then throw .uninitialized
  -- Local destructors run before the environment's destructor. Otherwise
  -- the locals stay visible until the task releases the activation.
  let locals := f.locals.toList.erase result
  let roots := if ← hasUserCleanup locals then env :: locals else locals ++ [env]
  let roots := match task.completion with
    | .group _ => result :: roots
    | _ => roots
  scheduleCleanup roots [.finishTask id result]

def finishTask (id result : Nat) : Eval Unit := do
  let frame ← popFrame
  let task ← getTask id
  let some env := task.environment | throw .invalidIdentity
  releaseAllocation (← cell env).allocation
  setTask id { task with status := .completed result, environment := none }
  match task.completion with
  | .root => throw .invalidIdentity
  | .handle _ waiter =>
    releaseFrame { frame with locals := frame.locals.filter (· != result) }
    if let some parent := waiter then wake parent (.waiting id)
  | .group groupId =>
    releaseFrame frame
    let group ← object Extra.groups groupId
    if group.active == 0 then throw .permissionInvariant
    setGroup groupId { group with active := group.active - 1 }
    if group.active == 1 && (← getTask group.parent).status == .waitingGroup groupId then
      wake group.parent (.waitingGroup groupId)

end SomeLang.Runtime.Extensions
