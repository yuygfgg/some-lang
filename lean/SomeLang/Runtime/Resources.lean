import SomeLang.Runtime.State
import SomeLang.Runtime.Scheduler

/-! Common operations on persistent resources and runnable tasks. -/

namespace SomeLang.Runtime.Extensions

def modifyExtra (f : Extra → Extra) : Eval Unit :=
  modify fun s => { s with extra := f s.extra }

def object {α : Type} (table : Extra → Std.TreeMap Nat α) (id : Nat) : Eval α := do
  let some value := (table (← get).extra).get? id | throw .invalidIdentity
  return value

def freshHandle : Eval Nat := do
  let id := (← get).extra.nextHandle
  modifyExtra fun e => { e with nextHandle := id + 1 }
  return id

def handleId (kind : HandleKind) (value : Datum) : Eval Nat := do
  let .handle actual id := value | throw .typeMismatch
  unless actual == kind do throw .typeMismatch
  return id

/-- A resource can release owned values and, after their destructors,
the allocations that held them. -/
abbrev Release := List Nat × List Nat

def schedule (choice : Option Nat := none) : Eval Unit := do
  let s ← get
  if s.result.isSome then return
  let (extra, stack) ← liftFault (s.extra.dispatch s.stack choice)
  set { s with extra, stack }

def selectTask (id : Nat) : Eval Unit := schedule (some id)

/-- The obligation belongs to the creating activation even when a
different activation consumes the task or group. -/
def checkOwnerReturn (activation : Nat) : Eval Unit := do
  if (← get).extra.outstanding.contains activation then throw .externalSurvivor

def register (owner : Nat) : Eval Unit :=
  modifyExtra fun e =>
    { e with outstanding := e.outstanding.insert owner (e.outstanding.getD owner 0 + 1) }

def discharge (owner : Nat) : Eval Unit := do
  let count ← object Extra.outstanding owner
  modifyExtra fun e =>
    { e with outstanding := if count == 1 then e.outstanding.erase owner
                            else e.outstanding.insert owner (count - 1) }

def getTask (id : Nat) : Eval TaskInfo := object Extra.tasks id

def setTask (id : Nat) (task : TaskInfo) : Eval Unit :=
  modifyExtra fun e => { e with tasks := e.tasks.insert id task }

def wake (id : Nat) (reason : TaskStatus) : Eval Unit := do
  let task ← getTask id
  unless task.status == reason do throw .invalidIdentity
  setTask id { task with status := .runnable }
  modifyExtra fun e => { e with ready := e.ready.enqueue id }

end SomeLang.Runtime.Extensions
