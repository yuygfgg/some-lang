import SomeLang.Runtime.Resources
import SomeLang.Runtime.Storage

/-! Intrinsic operands and destinations shared by the resource operations. -/

namespace SomeLang.Runtime.Extensions

def consume (arg : Operand) : Eval Datum := do
  match arg with
  | .constant v => literal v
  | .local slot => takeOperand arg (← cell (← localCell slot)).allocation

def takeReference (arg : Operand) (mode : RefMode) : Eval Reference := do
  let .ref r ← consume arg | throw .typeMismatch
  validateReference r
  if mode == .exclusive && r.mode != .exclusive then throw .sharedConflict
  checkAccess r.cell (mode == .exclusive) r.authority
  return r

/-- An intrinsic consumes its reference operand. Any child borrow made by
the operation keeps the parent grant alive after the holder disappears. -/
def useReference (arg : Operand) (mode : RefMode) (op : Reference → Eval α) : Eval α := do
  let r ← takeReference arg mode
  let value ← op r
  endHolder r.holder
  return value

def installLocal (dst : Nat) (value : Datum) : Eval Unit := do
  install { cell := ← localCell dst } value

def optionResult (dst : Nat) (value : Option Datum) : Eval Unit := do
  let tags := (← get).program.tags
  let tag := if value.isSome then tags.optionSome else tags.optionNone
  build (← localCell dst) (some tag) value.toList

def result (dst : Nat) (ok : Bool) (payload : Datum) : Eval Unit := do
  let tags := (← get).program.tags
  build (← localCell dst) (some (if ok then tags.resultOk else tags.resultErr)) [payload]

end SomeLang.Runtime.Extensions
