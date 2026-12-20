import SomeLang.Runtime.Core
import SomeLang.Runtime.Arguments

/-!
A generator owns a persistent allocation. Each resume borrows its locals
for one activation. Yielding transfers the result to the caller without
destroying the generator's locals.
-/

namespace SomeLang.Runtime.Extensions

private def saveGenerator (id : Nat) (g : Generator) : Eval Unit :=
  modifyExtra fun e => { e with generators := e.generators.insert id g }

private def yieldedLoans (v : Operand) : Eval (List (Nat × Nat)) := do
  let .local slot := v | return []
  let s ← get
  if s.loans.isEmpty then return []
  let holders := holdersIn s (← tree [← localCell slot])
  return s.loans.flatMap fun g =>
    g.holders.filterMap fun h => if holders.contains h then some (g.id, h) else none

-- Track the exact occurrence that crossed the yield. Shared references
-- into external storage may survive. A shared child of an exclusive
-- reference still suspends the exclusive authority.
private def checkYielded (g : Generator) : Eval Unit := do
  if g.outward.isEmpty then return
  let s ← get
  let cells ← tree g.locals.toList
  let internal := internalViewHolders s cells
  for (grant, holder) in g.outward do
    if internal.contains holder then continue
    unless s.loans.any (fun l => l.id == grant && l.holders.contains holder) do continue
    for id in ancestors s.loans [grant] do
      let some l := s.loans.find? (·.id == id) | throw .externalSurvivor
      if l.mode == .exclusive || intersects l.target cells || intersects l.addresses cells then
        throw .externalSurvivor

def newGenerator (body : Nat) (args : List Operand) (dst next : Nat) : Eval Unit := do
  let p := (← get).program
  unless p.resource? (← localTy dst) == some (.generator body) do throw .typeMismatch
  let decl ← bodyAt body
  let allocation ← newAllocation
  let locals ← freshLocals body allocation
  -- Construction only installs parameters. The first resume allocates
  -- the first activation identity and starts the body.
  installParameters { id := (← top).id, body, block := decl.entry, locals } args
  let active := decl.locals.zipIdx.filterMap fun (d, i) =>
    if d.role.isParameter then some i else none
  let id ← freshHandle
  saveGenerator id { allocation, body, block := decl.entry, locals, active }
  installLocal dst (.handle .generator id)
  jump next

private def exhausted (dst next : Nat) : Eval Unit := do
  optionResult dst none
  jump next

def resumeGenerator (receiver : Place) (dst next : Nat) : Eval Unit := do
  let source ← resolve receiver
  let id ← match ← read source.cell with
    | .ref r => do
      unless r.mode == .exclusive do throw .exclusiveConflict
      validateReference r
      let _ ← take source.cell
      let id ← handleId .generator (← read r.cell)
      endHolder r.holder
      pure id
    | .handle .generator id => do
      source.requireWritable
      checkAccess source.cell true source.authority
      pure id
    | _ => throw .typeMismatch
  let g ← object Extra.generators id
  if g.running then throw .exclusiveConflict
  checkYielded g
  if g.completed then return ← exhausted dst next
  saveGenerator id { g with running := true, outward := [] }
  let activation ← freshActivation
  pushFrame {
    id := activation, body := g.body, block := g.block
    locals := g.locals, resume := .generator id dst next }

def suspend (yielded : Operand) (continuation : Nat) (active : List Nat) : Eval Unit := do
  let f ← top
  let .generator id dst next := f.resume | throw .invalidIdentity
  let g ← object Extra.generators id
  unless g.running && g.body == f.body do throw .invalidIdentity
  let some caller := (← get).stack[1]? | throw .invalidPoint
  let some output := caller.locals[dst]? | throw .unknownLocal
  let outward ← yieldedLoans yielded
  let value ← takeOperand yielded (← cell output).allocation
  build output (some (← get).program.tags.optionSome) [value]
  saveGenerator id { g with block := continuation, active, outward, running := false }
  let _ ← popFrame
  jump next

def completeGenerator : Eval Unit := do
  let f ← top
  let .generator id dst next := f.resume | throw .invalidIdentity
  let g ← object Extra.generators id
  unless g.running && g.body == f.body do throw .invalidIdentity
  checkYielded g
  checkOwnerReturn f.id
  scheduleCleanup g.locals.toList [.finishGenerator id dst next]

def finishGenerator (id dst next : Nat) : Eval Unit := do
  let g ← object Extra.generators id
  releaseAllocation g.allocation
  saveGenerator id { g with
    completed := true, running := false, locals := #[], active := [], outward := [] }
  let _ ← popFrame
  exhausted dst next

def dropGenerator (id : Nat) : Eval Release := do
  let g ← object Extra.generators id
  if g.running then throw .exclusiveConflict
  checkYielded g
  modifyExtra fun e => { e with generators := e.generators.erase id }
  if g.completed then return ([], [])
  let roots := g.locals.toList.zipIdx.filterMap fun (cell, i) =>
    if g.active.contains i then some cell else none
  return (roots.reverse, [g.allocation])

end SomeLang.Runtime.Extensions
