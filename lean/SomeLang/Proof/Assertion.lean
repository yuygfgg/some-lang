import SomeLang.Proof.Tactic.Contracts
import SomeLang.Proof.Tactic.Execute
import SomeLang.Proof.Tactic.Loop
import SomeLang.Proof.Assertion.Inputs
import SomeLang.Proof.Assertion.Slice
import SomeLang.Proof.Family

/-!
Every assertion tactic proves the same runtime proposition. Shortcuts
must cover all further visits and all unfinished evaluations.
-/

namespace SomeLang.Proof
open Lean Elab Tactic Meta

-- An external reply can lead to several more calls in the same
-- operation. An explicit bound always takes precedence.
private def scanBudget (target : Expr) (requested : Option NumLit) : Nat :=
  match requested with
  | some n => n.getNat
  | none => if VCG.externalGoal target then 1536 else 256

-- The fast pass can discharge a symbolic guard from the context. Leave
-- all case splits to the ordinary search on precise states.
private def checkScan (goal : MVarId) (p body site world shortcut : Expr)
    (fuel : Nat) (external fast : Bool) : TacticM (Option Expr) := do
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
  if symbolic || (external && !fast) then
    External.verifyScan p world (external && !fast) symbolic (split := !fast)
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

-- Keep a failed precise summary's diagnostic. An abstract result can
-- fail on a path that the original program cannot take.
private def trySummaries (run : List Expr → TacticM (Option Expr)) :
    List (List Expr) → TacticM (Option Expr)
  | [] => run []
  | rules :: rest => do
    let saved ← saveState
    try
      let some issue ← withoutRecover <| run rules | return none
      unless rules.any (·.isAppOf ``Runtime.Assertion.Rule.ofFrame) do
        if rest.isEmpty then return some issue
        unless (← External.reduce issue).isAppOf ``Runtime.Assertion.Issue.exhausted do
          return some issue
    catch err =>
      trace[some_auto] "call summaries did not close the goal: {err.toMessageData}"
    saved.restore
    trySummaries run rest

private inductive Strategy where
  | scan | slice | auto

private def shortcut (p body site : Expr) (tail fast : Bool) (rules : List Expr) :
    MetaM Expr := do
  if !tail && !fast && rules.isEmpty then
    return mkApp2 (mkConst ``Runtime.Assertion.Shortcut.none) body site
  let mut choices ← if fast then pure (mkApp3 (mkConst ``Slice.frames) p body site)
    else mkListLit (mkConst ``Runtime.Assertion.Rule) []
  if tail then
    choices ← mkAppM ``List.cons #[mkApp (mkConst ``Runtime.Assertion.Suffix.rule) p, choices]
  for rule in rules.reverse do choices ← mkAppM ``List.cons #[rule, choices]
  return mkApp3 (mkConst ``Runtime.Assertion.calls) choices body site

-- Opaque program data can prevent the heuristic from reducing. It must
-- never prevent a registered or hand-written proof from applying.
private def proposed (test : Expr) : MetaM Bool := do
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) test | return false
  return value.isConstOf ``Bool.true

-- A step bound limits one schedule. Avoid a native enumeration of the
-- entire schedule tree when a program can create another runnable task.
private def singleTaskEntry (p : Runtime.Program) : Bool :=
  (Runtime.Assertion.parameterTypes p).isEmpty && p.bodies.all fun b =>
    b.blocks.all fun block =>
      match block.term with
      | .call (.spawn ..) .. | .call (.spawnIn ..) .. => false
      | _ => true

-- Execute a closed scan before adding noncomputable frame rules. A
-- failure still gets the ordinary path and runtime diagnostic.
private def tryNativeScan (goal : MVarId) (statement p : Expr) (fuel : Nat) : TacticM Bool := do
  unless Audit.nativeDecideEnabled do return false
  if statement.hasFVar || statement.hasMVar then return false
  unless ← proposed (mkApp (mkConst ``singleTaskEntry) p) do return false
  VCG.closes goal (← `(tactic| (apply Runtime.AssertionHoldsAt.ofScan $(quote fuel); native_decide)))

-- Reachability stops at the requested event. An assertion shortcut only
-- preserves visits, so it cannot justify reaching a new program point.
private def checkScope (goal : MVarId) (target : Expr) (fuel : Nat)
    (external : Bool) (strategy : Strategy) : TacticM Unit := do
  let (p, world, rule) ← match_expr target with
    | Runtime.RequireHoldsAt p body site world => do
      let tail ← match strategy with
        | .scan => pure false
        | _ => proposed (mkApp3 (mkConst ``Slice.hasTail) p body site)
      let shortcut ← shortcut p body site tail false []
      pure (p, world, mkApp6 (mkConst ``Runtime.RequireHoldsAt.ofInputScans)
        p body site world shortcut (toExpr fuel))
    | Runtime.ReachHoldsAt p body site root world =>
      pure (p, world, mkApp6 (mkConst ``Runtime.ReachHoldsAt.ofInputScans)
        p body site root world (toExpr fuel))
    | Runtime.SelectedHoldsAt p body site tags kind world =>
      let rule := mkApp2 (mkConst ``Runtime.Assertion.Shortcut.none) body site
      pure (p, world, mkApp8 (mkConst ``Runtime.SelectedHoldsAt.ofInputScans)
        p body site tags kind world rule (toExpr fuel))
    | _ => throwError "expected a precondition, reachability or selected entry goal"
  Inputs.enterScan goal rule
  let types ← External.reduce (mkApp (mkConst ``Runtime.Assertion.parameterTypes) p)
  let split := match strategy with | .slice => false | _ => true
  External.verifyScan p world external (!types.isAppOf ``List.nil) split

private def runtimeAssertion (target : Expr) (fuel : Nat) (strategy : Strategy)
    (explicit : Array Expr := #[]) : TacticM Unit := do
  unless VCG.assertionType target do throwError "expected a runtime assertion"
  let initial ← saveState
  let external := VCG.externalGoal target
  if external then External.specializeOracle
  withMainContext do
    let goal ← getMainGoal
    let statement ← instantiateMVars (← whnf (← goal.getType))
    let_expr Runtime.AssertionHoldsAt p body site world := statement
      | return ← checkScope goal statement fuel external strategy
    let rules : VCG.CallRules ← match strategy with
      | .auto => VCG.callRules p explicit
      | _ => pure {}
    unless rules.all.isEmpty do Inspection.requireVerification
    if let .auto := strategy then
      -- Preserve explicit and registered call summaries in the proof.
      if !external && rules.all.isEmpty then
        if ← tryNativeScan goal statement p fuel then return ← replaceMainGoal []
        if ← Loop.tryAssertion goal p body site world fuel then return ← replaceMainGoal []
    let (tail, frames) ← match strategy with
      | .scan => pure (false, false)
      | .slice => pure (true, true)
      | .auto => do
        let tail ← proposed (mkApp3 (mkConst ``Slice.hasTail) p body site)
        let frames ← proposed (mkApp4 (mkConst ``Slice.hasFrames) p body site (toExpr external))
        pure (tail, frames)
    if tail then trace[some_auto] "checking for a suffix with no later visit"
    let run := fun fast rules => do
      let shortcut ← shortcut p body site tail fast rules
      checkScan goal p body site world shortcut fuel external fast
    if frames then
      -- An opaque user summary must not block the built-in frame rules.
      let candidates := if rules.all.isEmpty then [[]] else [rules.all, []]
      for candidate in candidates do
        let saved ← saveState
        let result ← observing? <| withoutRecover do
          guard (← run true candidate).isNone
        if result.isSome then
          trace[some_auto] "proved the assertion by backward slicing"
          return
        saved.restore
      if let .slice := strategy then
        throwError "the slice did not close within {fuel} steps. Use `some_auto` to check the original paths"
      trace[some_auto] "retrying with precise results"
    let some issue ← trySummaries (run false) rules.alternatives | return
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
  runtimeAssertion target (scanBudget target fuel) .scan

/-- Try the built-in slice rules without splitting symbolic branches. -/
syntax "mir_slice" (ppSpace colGt &"fuel" num)? : tactic

elab_rules : tactic
| `(tactic| mir_slice $[fuel $fuel:num]?) => withMainContext do
  let target ← VCG.contractTarget (← getMainTarget)
  runtimeAssertion target (scanBudget target fuel) .slice

/-- Prefer explicitly supplied theorems, then registered contracts.
A failed match always leaves the ordinary runtime check available. -/
syntax "some_auto" (ppSpace colGt &"fuel" num)? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| some_auto $[fuel $fuel:num]? $[using [$specs:term,*]]?) => do
  -- Open a parameterized entry and its law hypotheses before selecting
  -- a contract. Keep the introduced proof parameters in the main context.
  withMainContext do
    let target ← VCG.contractTarget (← getMainTarget)
    if target.isForall && VCG.assertionType target.getForallBody then
      -- A template command needs only the type of a generated declaration.
      -- Defer before opening the symbolic program.
      if target.bindingDomain!.isAppOf ``Family.Instance then
        Inspection.requireVerification
      let goal ← (← getMainGoal).change target
      let (_, rest) ← goal.introNP target.getForallArity
      replaceMainGoal [rest]
  withMainContext <| VCG.withSearch do
    let target ← VCG.contractTarget (← getMainTarget)
    let goal ← getMainGoal
    if ← withReducible goal.assumptionCore then return ← replaceMainGoal []
    let explicit ← (specs.map (·.getElems) |>.getD #[]).mapM fun term =>
      elabTermForApply term (mayPostpone := false)
    let budget := scanBudget target fuel
    if ← VCG.tryEntry goal target explicit budget then return ← replaceMainGoal []
    if target.isAppOf ``Runtime.Assertion.Accepted then
      return ← replaceMainGoal (← VCG.solveVisit (← goal.change target) budget)
    if VCG.assertionType target then return ← runtimeAssertion target budget .auto explicit
    if VCG.resultGoal target then
      let result ← goal.change target
      if ← Loop.tryReturn result target budget then return ← replaceMainGoal []
      replaceMainGoal [result]
      return ← evalTactic (← `(tactic| mir_vcg $[fuel $fuel:num]?))
    if fuel.isSome then
      if VCG.lawGoal (← getEnv) target then
        throwError "some_auto could not prove the law from the available theorems"
      throwError "fuel requires a runtime goal"
    if ← Inputs.resumeScan target then return
    let [] ← VCG.solve goal (← `(tactic| first | omega | grind | skip))
      | throwError "some_auto could not prove the goal"
    replaceMainGoal []

end SomeLang.Proof
