import Lean

/-!
Check a named theorem against a reviewed contract. Reject nonstandard axioms
in any dependency, including unproved goals and compiler-assisted decisions.
-/

namespace SomeLang.Audit

open Lean Elab Command

def checkTheorem (name : Name) : CoreM Unit := do
  unless (← getConstInfo name).isTheorem do throwError "{name} is not a theorem"
  let extra := (← collectAxioms name).filter fun ax =>
    !#[`propext, `Quot.sound, `Classical.choice].contains ax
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
