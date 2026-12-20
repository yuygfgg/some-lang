import SomeLang.Runtime.Arguments

/-! A single MIR instruction observes and updates an atomic cell. -/

namespace SomeLang.Runtime.Extensions

private def atomicArgument (arg : Operand) : Eval Value := do
  let .scalar value ← consume arg | throw .typeMismatch
  unless value matches .int .. | .bool _ do throw .typeMismatch
  return value

private def setAtomic (id : Nat) (value : Value) : Eval Unit :=
  modifyExtra fun e => { e with atomics := e.atomics.insert id value }

def dropAtomic (id : Nat) : Eval Release := do
  let _ ← object Extra.atomics id
  modifyExtra fun e => { e with atomics := e.atomics.erase id }
  return ([], [])

def atomic (op : Intrinsic) (args : List Operand) (dst : Nat) : Eval Unit := do
  let first :: rest := args | throw .badArguments
  if op == .atomicNew then
    unless rest.isEmpty do throw .badArguments
    let value ← atomicArgument first
    let some (.atomic ty) := (← get).program.resource? (← localTy dst) | throw .typeMismatch
    unless ty == value.ty do throw .typeMismatch
    let id ← freshHandle
    setAtomic id value
    return ← installLocal dst (.handle .atomic id)
  useReference first .shared fun r => do
    let id ← handleId .atomic (← read r.cell)
    let old ← object Extra.atomics id
    let values ← rest.mapM atomicArgument
    unless values.all (·.ty == old.ty) do throw .typeMismatch
    match op, values with
    | .atomicLoad, [] => installLocal dst (.scalar old)
    | .atomicStore, [value] =>
      setAtomic id value
      installUnit dst
    | .atomicExchange, [value] =>
      setAtomic id value
      installLocal dst (.scalar old)
    | .atomicCompareExchange, [expected, desired] =>
      let matched := old == expected
      if matched then setAtomic id desired
      result dst matched (.scalar old)
    | .atomicFetchAdd, [delta] | .atomicFetchSub, [delta] =>
      let arithmetic := if op == .atomicFetchAdd then BinaryOp.add else .sub
      let value ← liftFault (Numeric.binary arithmetic old delta)
      setAtomic id value
      installLocal dst (.scalar old)
    | _, _ => throw .badArguments

end SomeLang.Runtime.Extensions
