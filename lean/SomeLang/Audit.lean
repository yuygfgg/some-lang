import Lean

/-!
Check a named theorem against a reviewed contract. Check each dependency,
including the computation behind an allowed native decision.
-/

namespace SomeLang.Audit

open Lean Elab Command

-- Read the host policy once. A proof file cannot relax it with set_option.
initialize nativeDecideEnabled : Bool ← do
  match ← IO.getEnv "SOME_PROOF_NATIVE_DECIDE" with
  | none | some "1" => return true
  | some "0" => return false
  | _ => throw <| IO.userError "SOME_PROOF_NATIVE_DECIDE must be 0 or 1"

-- The same axiom can occur in many auxiliary theorems. Keep the result
-- local to the checked environment, including across tactic rollback.
private initialize decisions : EnvExtension NameSet ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Only a closed decision that evaluates to true can justify a native proof. -/
def decision? (type : Expr) : Option Expr := do
  guard nativeDecideEnabled
  let_expr Eq ty lhs rhs := type | none
  guard (ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``Decidable.decide 2)
  guard (!lhs.hasFVar && !lhs.hasMVar && !lhs.hasLooseBVars)
  return lhs

def nativeAxiom? (ax : AxiomVal) : Option Expr := do
  let .str (.str (.str _ "_native") tactic) suffix := ax.name | none
  guard (!ax.isUnsafe && (tactic == "native_decide" || tactic == "decide") &&
      (suffix == "ax" || suffix.startsWith "ax_"))
  decision? ax.type

/-- Lean introduces a closed Boolean equation for each native_decide or
decide +native. Validate the equation independently of its name. -/
def checkNativeDecision (name : Name) (compiled : Option Environment := none) : CoreM Bool := do
  let env ← getEnv
  if (decisions.getState env).contains name then return true
  let some (.axiomInfo ax) := env.find? name | return false
  let some lhs := nativeAxiom? ax | return false
  let result ← withoutModifyingEnv <| withOptions (debug.skipKernelTC.set · false) do
    -- Kernel replay omits compiled code for file-local definitions. Use
    -- the original code only to evaluate the kernel-checked expression.
    if let some original := compiled then setEnv original
    (Meta.nativeEqTrue `some_check lhs).run'
  let .success _ := result | throwError "native decision {name} evaluated to false"
  modifyEnv fun e => decisions.modifyState e (·.insert name)
  return true

def checkTheorem (name : Name) (compiled : Option Environment := none) : CoreM Unit := do
  unless (← getConstInfo name).isTheorem do throwError "{name} is not a theorem"
  let extra ← (← collectAxioms name).filterM fun ax => do
    if #[`propext, `Quot.sound, `Classical.choice].contains ax then return false
    return !(← checkNativeDecision ax compiled)
  unless extra.isEmpty do throwError "{name} depends on nonstandard axioms {extra}"

/-- Check the entire statement, including all quantified inputs and hypotheses. -/
elab "#check_mir_proof " id:ident " : " spec:term : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels name)
    let expected ← Term.elabType spec
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwErrorAt spec "specify the complete contract"
    unless ← Meta.isDefEq actual expected do
      throwErrorAt spec "{name} has type\n  {actual}\nexpected\n  {expected}"
    checkTheorem name

end SomeLang.Audit
