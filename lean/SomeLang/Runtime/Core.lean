import SomeLang.Runtime.Place

/-! Calling conventions and cleanup queues shared by ordinary and suspended frames. -/

namespace SomeLang.Runtime

/-- Extension operations use the same store and loans as ordinary MIR. -/
structure Hooks where
  call : Target → List Operand → Nat → Nat → Eval Unit
  suspend : Operand → Nat → List Nat → Eval Unit
  completeGenerator : Eval Unit
  finishGenerator : Nat → Nat → Nat → Eval Unit
  returnTask : Nat → Eval Unit
  finishTask : Nat → Nat → Eval Unit
  release : HandleKind → Nat → Eval (List Nat × List Nat)
  schedule : Option Nat → Eval Unit
  selectTask : Nat → Eval Unit
  checkOwnerReturn : Nat → Eval Unit

def parameters (frame : Frame) : Eval (List Nat) := do
  let body ← bodyAt frame.body
  unless frame.locals.size == body.locals.length do throw .invalidLayout
  return (body.locals.zip frame.locals.toList).filterMap fun (decl, id) =>
    if decl.role.isParameter then some id else none

def installParameters (frame : Frame) (args : List Operand) : Eval Unit := do
  let params ← parameters frame
  unless args.length == params.length do throw .badArguments
  for param in params, arg in args do
    put param (← takeOperand arg (← cell param).allocation)

def startCall (body : Nat) (args : List Operand) (dst next : Nat) : Eval Unit := do
  let f ← freshFrame body (.caller dst next)
  installParameters f args
  pushFrame f

def closureTarget (id : Nat) (targets : List Nat) : Eval Nat := do
  let .aggregate (some tag) _ ← read id | throw .typeMismatch
  let .callable envs ← layoutAt (← cell id).ty | throw .invalidLayout
  unless envs.length == targets.length do throw .invalidLayout
  let some body := targets[tag]? | throw .unknownBody
  return body

def callClosure (callee : Place) (targets : List Nat) (args : List Operand)
    (dst next : Nat) : Eval Unit := do
  let owner ← resolve callee
  let some env := args.head? | throw .badArguments
  let .ref r ← operand env | throw .badArguments
  validateReference r
  unless r.cell == owner.cell && r.mode == .exclusive && r.sequence.isNone do
    throw .badArguments
  startCall (← closureTarget owner.cell targets) args dst next

def enqueue (items : List Work) : Eval Unit :=
  updateTop fun f => { f with work := items ++ f.work }

-- Several handles in one cleanup can release the last reference together.
-- Inspect every shared payload here. The ownership walk still follows
-- only the last handle when it checks permissions.
private def cleanupChildren (s : State) : Datum → List Nat
  | .handle .shared key => (s.extra.packages.get? key).toList.map (·.payload)
  | value => children s .owned value

private def enqueueFresh (work : List Nat × NatIndex Unit) (id : Nat) : List Nat × NatIndex Unit :=
  if work.2.contains id then work else (id :: work.1, work.2.insert id ())

def hasUserCleanup (roots : List Nat) : Eval Bool := do
  let s ← get
  if s.program.destructors.isEmpty then return false
  -- Each cell enters the worklist at most once, even in a shared cycle.
  let mut work := roots.foldl enqueueFresh ([], ∅)
  for _ in [:s.cells.size] do
    let (id :: rest, seen) := work | return false
    work := (rest, seen)
    let c ← cell id
    unless c.live do continue
    let some value := c.value | continue
    if (s.program.destructors.lookup c.ty).isSome then return true
    work := (cleanupChildren s value).foldl enqueueFresh work
  unless work.1.isEmpty do throw .permissionInvariant
  return false

private def topological :
    Nat → List Nat → List (Nat × Nat) → Except Fault (List Nat)
  | _, roots, [] => .ok roots
  | 0, _, _ :: _ => .error .externalSurvivor
  | n + 1, roots, edges@(_ :: _) => do
    let some id := roots.find? fun id => edges.all (·.2 != id)
      | throw .externalSurvivor
    let rest ← topological n (roots.erase id) (edges.filter (·.1 != id))
    return id :: rest

/-- A root holding a live reference must run its destructor before the
root it borrows. Independent locals use reverse declaration order.
Independent components use declaration order. -/
def cleanupOrder (roots : List Nat) (reverse := true) : Eval (List Nat) := do
  let priority := if reverse then roots.reverse else roots
  let s ← get
  if s.loans.isEmpty || roots.length ≤ 1 then return priority
  let regions ← roots.mapM fun root => do
    let cells ← tree [root]
    return (root, cells, holdersIn s cells)
  let mut edges := []
  for g in s.loans do
    if g.holders.isEmpty then continue
    -- A reborrow can change targets. A reference to a package payload
    -- still depends on the claim that granted access to it.
    let ids := ancestors s.loans [g.id]
    let grants := s.loans.filter fun parent => ids.contains parent.id
    let owners := regions.filter fun r => grants.any fun grant =>
      intersects r.2.1 grant.target || intersects r.2.1 grant.addresses
    for (owner, _, _) in owners do
      for (holder, _, holders) in regions do
        if owner != holder && intersects holders g.holders then edges := (holder, owner) :: edges
  liftFault (topological roots.length priority edges)

def queueRoots (roots : List Nat) (auth : List Nat) (reverse : Bool)
    (tail : List Work := []) : Eval Unit := do
  let roots ← roots.filterM fun id => do
    let c ← cell id
    return c.live && c.value.isSome
  unless roots.isEmpty do checkCleanup roots auth
  let order ← cleanupOrder roots reverse
  enqueue ((order.map fun id => Work.visit id auth) ++ tail)

def scheduleCleanup (roots : List Nat) (tail : List Work := []) : Eval Unit :=
  queueRoots roots [] true tail

def releaseFrame (frame : Frame) : Eval Unit := do
  let mut allocations : Std.TreeSet Nat := ∅
  for k in frame.locals do
    allocations := allocations.insert (← cell k).allocation
  for a in allocations do releaseAllocation a

end SomeLang.Runtime
