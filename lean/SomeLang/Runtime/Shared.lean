import SomeLang.Runtime.Arguments

/-!
A shared package has one payload allocation. Each handle and each live
claim keeps it alive. A successful publication restores access before the
claim releases its reference to the package.
-/

namespace SomeLang.Runtime.Extensions

private def setPackage (id : Nat) (package : Package) : Eval Unit :=
  modifyExtra fun e => { e with packages := e.packages.insert id package }

def dropPackage (id : Nat) : Eval Release := do
  let p ← object Extra.packages id
  if p.references > 1 then
    setPackage id { p with references := p.references - 1 }
    return ([], [])
  if p.claimed then throw .exclusiveConflict
  modifyExtra fun e => { e with packages := e.packages.erase id }
  return ([p.payload], [(← cell p.payload).allocation])

private def newPackage (arg : Operand) (dst : Nat) : Eval Unit := do
  let some (.shared ty) := (← get).program.resource? (← localTy dst) | throw .typeMismatch
  let payload ← newRoot ty
  put payload (← takeOperand arg (← cell payload).allocation)
  checkPackageFull payload
  let id ← freshHandle
  setPackage id { payload }
  installLocal dst (.handle .shared id)

private def acquire (arg : Operand) (dst : Nat) (claim : Bool) : Eval Unit :=
  useReference arg .shared fun r => do
    let id ← handleId .shared (← read r.cell)
    let p ← object Extra.packages id
    if claim && p.claimed then return ← optionResult dst none
    setPackage id { p with references := p.references + 1, claimed := p.claimed || claim }
    if claim then optionResult dst (some (.handle .claim id))
    else installLocal dst (.handle .shared id)

private def claimMut (arg : Operand) (dst : Nat) : Eval Unit :=
  useReference arg .exclusive fun r => do
    let id ← handleId .claim (← read r.cell)
    let p ← object Extra.packages id
    unless p.claimed do throw .exclusiveConflict
    let view ← borrow { cell := p.payload, authority := r.authority } .exclusive
    installLocal dst (.ref view)

private def publish (arg : Operand) : Eval Nat := do
  let id ← handleId .claim (← consume arg)
  let p ← object Extra.packages id
  unless p.claimed do throw .exclusiveConflict
  checkPackageFull p.payload
  checkCleanup [p.payload]
  setPackage id { p with claimed := false }
  return id

def shared (op : Intrinsic) (args : List Operand) (dst : Nat) : Eval Release := do
  let [arg] := args | throw .badArguments
  match op with
  | .sharedNew => newPackage arg dst
  | .sharedRetain => acquire arg dst false
  | .sharedTryClaim => acquire arg dst true
  | .claimMut => claimMut arg dst
  | .sharedPublish | .sharedRelease =>
    let id ← if op == .sharedPublish then publish arg else do
      handleId .shared (← consume arg)
    installUnit dst
    return ← dropPackage id
  | _ => throw .badArguments
  return ([], [])

end SomeLang.Runtime.Extensions
