import SomeLang.Runtime.Foreign

/-!
Destruction is resumable. A destructor receives a real exclusive reference
to the old value. It may call other functions, mutate fields or abort.
The pending work belongs to the caller and follows that task's stack.
-/

namespace SomeLang.Runtime

private def runDestructor (id body : Nat) (auth : List Nat) : Eval Unit := do
  let f ← freshFrame body (.cleanup id)
  let [dst] ← parameters f | throw .badArguments
  let r ← borrow { cell := id, authority := auth } .exclusive
  put dst (.ref r)
  pushFrame f

def visit (id : Nat) (auth : List Nat) : Eval Unit := do
  let c ← cell id
  if !c.live || c.value.isNone then return
  if (← get).isDropReceiver id then throw .exclusiveConflict
  enqueue [.components id auth]
  let some body := (← get).program.destructors.lookup c.ty | return
  -- A partially initialized value has no receiver for the source hook.
  -- Its remaining fields still enter the component cleanup.
  let fields ← footprint .inlineCells [id]
  let cells := (← get).cells
  if fields.all (fun k => (cells.get? k).any fun part => part.live && part.value.isSome) then
    runDestructor id body auth

def components (hooks : Hooks) (id : Nat) (auth : List Nat) : Eval Unit := do
  let v ← read id
  unless auth.isEmpty do
    shrink auth ((← footprint .access [id]).erase id)
      ((← footprint .inlineCells [id]).erase id)
  let (roots, allocations) ← match v with
    | .aggregate _ fields => pure (fields, [])
    | .array a _ _ elements => pure (elements.toList, [a])
    | .boxed payload => do pure ([payload], [(← cell payload).allocation])
    | .handle kind key => hooks.release kind key
    | _ => pure ([], [])
  queueRoots roots auth false (.finish id auth :: allocations.map Work.release)

def finish (id : Nat) : Eval Unit := do
  match ← take id with
  | .ref r => endHolder r.holder
  | .aggregate _ fields =>
    for child in fields do releaseCell child
  | _ => pure ()

def runWork (hooks : Hooks) : Eval Bool := do
  let item :: rest := (← top).work | throw .invalidPoint
  updateTop fun f => { f with work := rest }
  match item with
  | .visit id auth => visit id auth
  | .components id auth => components hooks id auth
  | .finish id _ => finish id
  | .release a => releaseAllocation a
  | .retire id => updateCell id fun c => { c with live := false }
  | .install id value auth => install { cell := id, authority := auth } value
  | .finishTask id result => hooks.finishTask id result
  | .finishGenerator id dst next => hooks.finishGenerator id dst next
  | .advance => advance
  | .boundary => return false
  return true

/-- Structural cleanup belongs to its triggering instruction. The queue can
visit, inspect and finish each owned cell and release each allocation once.
A source destructor pushes a new activation. An explicit boundary
returns control to the scheduler without changing the program point. -/
def flush (hooks : Hooks) : Eval Bool := do
  let f ← top
  if f.work.isEmpty then return true
  let budget := f.work.length + 3 * (← get).cells.size + (← get).allocations.size
  for _ in [:budget] do
    unless ← runWork hooks do return false
    let some current := (← get).stack.head? | return false
    if current.id != f.id then return false
    if current.work.isEmpty then return true
  throw .permissionInvariant

/-- A reused compiler temporary can contain an old call result. The current
instruction retries only after that result and all its fields have gone. -/
def prepareDestination (src : Location) : Eval Bool := do
  if !src.temporary || (← cell src.cell).value.isNone then return false
  scheduleCleanup [src.cell]
  return true

def dropLocation (p : Location) : Eval Unit := do
  p.requireWritable
  let c ← cell p.cell
  if c.live && c.value.isSome then
    unless p.authority.isEmpty do checkAccess p.cell true p.authority
    queueRoots [p.cell] p.authority false

def store (dst : Nat) (arg : Operand) : Eval Unit := do
  let id ← localCell dst
  let value ← takeOperand arg (← cell id).allocation
  if (← cell id).value.isSome then
    scheduleCleanup [id] [.install id value]
  else
    install { cell := id } value

private def retireCallerResult (dst : Nat) : Eval Bool := do
  let _ :: caller :: _ := (← get).stack | throw .invalidPoint
  let some decl := (← bodyAt caller.body).locals[dst]? | throw .unknownLocal
  let some id := caller.locals[dst]? | throw .unknownLocal
  prepareDestination { cell := id, temporary := decl.role == .temporary }

/-- A moved result must not retain a loan on the retiring activation.
References into its caller and independently owned heap cells survive. -/
def returnFrame (hooks : Hooks) : Eval Unit := do
  let f ← top
  hooks.checkOwnerReturn f.id
  match f.resume with
  | .generator .. => hooks.completeGenerator
  | .task id => hooks.returnTask id
  | _ =>
    let body ← bodyAt f.body
    let ret ← localCell body.returnLocal
    let ty := (← cell ret).ty
    let roots := f.locals.toList.erase ret
    let alive ← roots.filterM fun id => do return (← cell id).value.isSome
    unless alive.isEmpty do
      queueRoots alive [] false
      unless ← flush hooks do return
    checkCleanup roots
    match f.resume with
    | .entry =>
      let value ← if ty == .unit then pure (.scalar .unit) else read ret
      modify fun s => { s with result := some value }
    | .cleanup _ =>
      unless ty == .unit do throw .typeMismatch
      if (← cell ret).value.isSome then
        let .scalar .unit ← take ret | throw .typeMismatch
      let _ ← popFrame
      releaseFrame f
    | .callback => Foreign.resume f ret
    | .caller dst next =>
      if ← retireCallerResult dst then
        unless ← flush hooks do return
      let _ ← popFrame
      if ty == .unit then
        if (← cell ret).value.isSome then
          let .scalar .unit ← take ret | throw .typeMismatch
        installUnit dst
      else
        relocate ret (← localCell dst)
      releaseFrame f
      jump next
    | _ => throw .invalidPoint

end SomeLang.Runtime
