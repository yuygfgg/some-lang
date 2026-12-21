import SomeLang.Proof.Tactic.Contracts
import SomeLang.Proof.Tactic.Execute
import SomeLang.Proof.Assertion.Inputs

/-!
Every assertion tactic proves the same runtime proposition. Use a call
summary only when its theorem justifies the next full runtime state.
-/

namespace SomeLang.Proof
open Lean Elab Tactic Meta

private def runtimeGoal (target : Expr) : Bool :=
  target.isAppOf ``Runtime.AssertionHoldsAt || target.isAppOf ``Runtime.AssertionHoldsWith ||
    target.isAppOf ``Runtime.AssertionHolds

-- An external reply can lead to several more calls in the same
-- operation. An explicit bound always takes precedence.
private def scanBudget (target : Expr) (requested : Option NumLit) : Nat :=
  match requested with
  | some n => n.getNat
  | none => if target.isAppOf ``Runtime.AssertionHoldsWith then 1536 else 256

-- Return a concrete counterexample or bound failure to the caller.
-- A checker that cannot reduce raises an exception and permits a retry.
private def checkScan (goal : MVarId) (p body site world shortcut : Expr)
    (fuel : Nat) (external : Bool) : TacticM (Option Expr) := do
  let symbolic ← Inputs.introduceInputs shortcut fuel
  unless symbolic do
    let rule := mkApp6 (mkConst ``Runtime.AssertionHoldsAt.ofScanWith)
      p body site world shortcut (toExpr fuel)
    let [scan, empty, present] ← goal.apply rule
      | throwError "expected a runtime scan"
    let [] ← evalTacticAt (← `(tactic| rfl)) empty
      | throwError "expected a parameterless runtime entry"
    let [] ← evalTacticAt (← `(tactic| rfl)) present
      | throwError "the selected assertion has no start in this body"
    replaceMainGoal [scan]
  if external || symbolic then
    External.verifyScan p world external symbolic
    return none
  let scan ← getMainGoal
  -- Inspect the same equation that the kernel will check for reflexivity.
  -- Do not repeat a failed reduction just to obtain a diagnostic.
  let_expr Eq _ lhs rhs := (← instantiateMVars (← scan.getType))
    | throwError "expected a runtime scan equation"
  let result ← External.reduce lhs
  if result.isAppOf ``Option.none then
    scan.assign (← mkEqRefl rhs)
    replaceMainGoal []
    return none
  let_expr Option.some _ issue := result
    | throwError "the runtime scan needs a symbolic proof"
  return some issue

-- Retry on a stuck checker. A concrete failure is already conclusive.
-- More summaries can help a scan that ran out of caller steps.
private def trySummaries (body site : Expr) (run : Expr → TacticM (Option Expr)) :
    List Expr → TacticM (Option Expr)
  | [] => run (mkApp2 (mkConst ``Runtime.Assertion.Shortcut.none) body site)
  | rules :: rest => do
    let saved ← saveState
    try
      let some issue ← withoutRecover <| run (mkApp3 (mkConst ``Runtime.Assertion.calls) rules body site)
        | return none
      if rest.isEmpty || !(← External.reduce issue).isAppOf ``Runtime.Assertion.Issue.exhausted then
        return some issue
    catch err =>
      trace[some_auto] "call summaries did not close the goal: {err.toMessageData}"
    saved.restore
    trySummaries body site run rest

private def runtimeAssertion (target : Expr) (fuel : Nat) (rules : List Expr) : TacticM Unit := do
  unless runtimeGoal target do throwError "expected a runtime assertion"
  let initial ← saveState
  let external := target.isAppOf ``Runtime.AssertionHoldsWith
  if external then evalTactic (← `(tactic| apply External.allOracles))
  withMainContext do
    let goal ← getMainGoal
    let_expr Runtime.AssertionHoldsAt p body site world := (← instantiateMVars (← whnf (← goal.getType)))
      | throwError "expected a runtime assertion"
    let run := fun shortcut => checkScan goal p body site world shortcut fuel external
    let some issue ← trySummaries body site run rules | return
    let issue ← External.reduce issue
    match_expr issue with
    | Runtime.Assertion.Issue.initialization =>
      throwError "mir_assert requires a parameterless runtime entry that starts successfully"
    | Runtime.Assertion.Issue.exhausted =>
      initial.restore
      if ← Runtime.Assertion.tryCycle p body site world fuel then return
      throwError "a legal schedule reached the {fuel}-step bound. Use `mir_assert fuel n` \
        with a larger n or prove the assertion in Lean"
    | Runtime.Assertion.Issue.reentry =>
      throwError "the assertion restarted before the previous evaluation completed"
    | Runtime.Assertion.Issue.earlyReturn =>
      throwError "the program returned while the assertion was still pending"
    | Runtime.Assertion.Issue.failed fault =>
      let reason ← External.reduce fault
      let some name := reason.getAppFn.constName? | throwError "could not identify the runtime failure"
      let mut label := name.toString
      if let some detail := reason.getAppArgs[0]? then
        if let .ok value := Kernel.whnf (← getEnv) (← getLCtx) detail then
          label := label ++ " " ++ (← ppExpr value).pretty
      throwError "a legal schedule stopped with {label} during assertion evaluation"
    | _ => throwError "could not identify the runtime failure"

/-- Scan the actual program without registered summaries. The bound
applies to each legal schedule. Use a manual invariant for unbounded runs. -/
syntax "mir_assert" (ppSpace colGt &"fuel" num)? : tactic

elab_rules : tactic
| `(tactic| mir_assert $[fuel $fuel:num]?) => withMainContext do
  let target ← VCG.contractTarget (← getMainTarget)
  runtimeAssertion target (scanBudget target fuel) []

/-- Prefer explicitly supplied theorems, then registered contracts.
A failed match always leaves the ordinary runtime check available. -/
syntax "some_auto" (ppSpace colGt &"fuel" num)? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| some_auto $[fuel $fuel:num]? $[using [$specs:term,*]]?) =>
  withMainContext <| VCG.withSearch do
    let target ← VCG.contractTarget (← getMainTarget)
    let goal ← getMainGoal
    let explicit ← (specs.map (·.getElems) |>.getD #[]).mapM fun term =>
      elabTermForApply term (mayPostpone := false)
    let budget := scanBudget target fuel
    if ← VCG.tryEntry goal target explicit budget then return ← replaceMainGoal []
    if target.isAppOf ``Runtime.Assertion.Accepted then
      return ← replaceMainGoal (← VCG.solveVisit (← goal.change target) budget)
    if runtimeGoal target then
      let rules ← VCG.callRules target.getAppArgs[0]! explicit
      unless rules.isEmpty do Inspection.requireVerification
      return ← runtimeAssertion target budget rules
    if VCG.resultGoal target then
      replaceMainGoal [← goal.change target]
      return ← evalTactic (← `(tactic| mir_vcg $[fuel $fuel:num]?))
    if fuel.isSome then throwError "fuel requires a runtime goal"
    let [] ← VCG.solve goal (← `(tactic| first | omega | grind | skip))
      | throwError "some_auto could not prove the goal"
    replaceMainGoal []

end SomeLang.Proof
