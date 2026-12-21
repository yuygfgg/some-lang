import SomeLang.Proof.Assertion.Counter
import SomeLang.Proof.Assertion.Inputs
import SomeLang.Proof.Phase
import SomeLang.Proof.Assertion.External

/-!
Start with `some_auto`. To refer to function parameters
in a plan, first apply `AssertionHolds.ofInputs`, then introduce the parameters
and their range hypotheses. The tactic follows calls on the interpreter
stack so an inner activation cannot satisfy the outer assertion.
-/

namespace SomeLang.Proof
open Lean Elab Tactic Meta

-- Keep a symbolic Boolean as a branch until the path solver can decide it.
@[scoped cbv_eval] private theorem check_bool (site : Nat) (b : Bool) :
    Machine.checkAssertion site (.bool b) =
      if b then .ok () else .error (.assertionFailed site) := by cases b <;> rfl

-- Split a symbolic branch before the evaluator indexes the block list.
-- A short-circuit operand can branch while an assertion is still pending.
@[scoped cbv_eval] private theorem scan_branch (p : Program) (site : Nat) (cuts : List Nat)
    (cut : State → Prop) (fuel : Nat) (watch : Option Nat) (body yes no op : Nat)
    (xs : List Slot) (stack : List Caller) (c : Prop) [Decidable c] :
    Assertion.scan p site cuts cut fuel watch ⟨⟨body, if c then yes else no, op, xs⟩, stack⟩ =
      if c then Assertion.scan p site cuts cut fuel watch ⟨⟨body, yes, op, xs⟩, stack⟩
      else Assertion.scan p site cuts cut fuel watch ⟨⟨body, no, op, xs⟩, stack⟩ := by
  split <;> rfl

private partial def introduceInputs (g : MVarId) : MetaM MVarId := g.withContext do
  let target ← whnf (← g.getType)
  if target.isForall then return ← introduceInputs (← g.intro1P).2
  unless target.isAppOf ``AssertionAt do
    throwError "expected AssertionHolds or an assertion specialized to its inputs"
  g.change target

private partial def branches (goal : MVarId) (x : Expr) (binder : Option Name) :
    MetaM (List MVarId) := goal.withContext do
  let ty ← whnf (← inferType x)
  unless ty.isAppOf ``Sum do
    if let some name := binder then return [← goal.rename x.fvarId! name]
    return [goal]
  let cases ← goal.cases x.fvarId!
  return (← cases.toList.mapM fun c => branches c.mvarId c.fields[0]! binder).flatten

private def verifyLoop (goal : MVarId) (name : Name) (plan : Expr) (binder : Option Name) :
    TacticM (List MVarId) := do
  let plan ← whnf plan
  let [entry, back] ← goal.apply (← mkAppM ``AssertionAt.loop #[plan])
    | throwError "expected an assertion plan"
  let mut goals ← verifyEntry name #[] entry
  let (x, back) ← back.intro1P
  for branch in ← branches back (mkFVar x) binder do
    let [loop] ← evalTacticAt (← `(tactic| (intro old h; try simp at h))) branch
      | throwError "cannot introduce the assertion invariant"
    goals := goals ++ (← verifySegment name #[] loop)
  return goals

private def fixedPlan (header : Nat) (args : List Value) : Plan Unit :=
  Plan.loop header (fun _ => args) (fun _ => True)

-- A candidate must close every goal. On failure restore the original
-- goal so the ordinary scan can still prove it or report the MIR point.
private def tryAutomatic (goal : MVarId) (name : Name) (program site args : Expr) :
    TacticM Bool := do
  let env ← getEnv
  let first := name ++ `loop0
  unless env.contains first do return false
  let header := mkConst first
  let result ← observing? <| withoutRecover do
    let region := mkApp2 (mkConst ``Assertion.exitBlocks) program site
    let exit ← mkAppM ``List.contains #[region, header]
    if (← whnf exit).isConstOf ``Bool.true then
      let [closed, entry] ← goal.apply
          (mkApp4 (mkConst ``AssertionAt.pruned) program site args region) | failure
      let [] ← evalTacticAt (← `(tactic| decide +kernel)) closed | failure
      guard (← verifyEntry name #[] entry).isEmpty
    else
      guard (!env.contains (name ++ `loop1))
      let mut plans ← whnf (mkApp3 (mkConst ``Assertion.counterPlans) program args header)
      if plans.isAppOf ``List.nil then
        let fixed := mkApp2 (mkConst ``fixedPlan) header args
        guard (← verifyLoop goal name fixed none).isEmpty
      else
        repeat
          let_expr List.cons _ plan rest := plans | failure
          let proved ← observing? <| withoutRecover do
            guard (← verifyLoop goal name plan none).isEmpty
          if proved.isSome then break
          plans ← whnf rest
  return result.isSome

-- Reduce a failed check again only to explain the first failing schedule.
-- The successful path goes through the kernel proof of inspect = none.
private def runtimeAssertion (target : Expr) (bound : NumLit) : TacticM Unit := do
  let check ← `(tactic| exact Runtime.AssertionHoldsAt.ofScan $bound:num (by decide +kernel))
  let saved ← saveState
  try
    withoutRecover <| evalTactic check
    return
  catch ex =>
    saved.restore
    let_expr Runtime.AssertionHoldsAt p body site world := (← whnf target) | throw ex
    let result := mkApp5 (mkConst ``Runtime.Assertion.inspect) p body site (toExpr bound.getNat) world
    let env ← getEnv
    let ctx ← getLCtx
    let .ok value := Kernel.whnf env ctx result | throw ex
    let_expr Option.some _ issue := value | throw ex
    let .ok issue := Kernel.whnf env ctx issue | throw ex
    match_expr issue with
    | Runtime.Assertion.Issue.initialization =>
      throwError "mir_assert requires a parameterless runtime entry that starts successfully"
    | Runtime.Assertion.Issue.exhausted =>
      if ← Runtime.Assertion.tryCycle p body site world bound.getNat then return
      throwError "a legal schedule reached the {bound.getNat}-step bound. Use `mir_assert fuel n` \
        with a larger n or prove the assertion in Lean"
    | Runtime.Assertion.Issue.reentry =>
      throwError "the assertion restarted before the previous evaluation completed"
    | Runtime.Assertion.Issue.earlyReturn =>
      throwError "the program returned while the assertion was still pending"
    | Runtime.Assertion.Issue.failed fault =>
      let .ok reason := Kernel.whnf env ctx fault | throw ex
      let some name := reason.getAppFn.constName? | throw ex
      let mut label := name.toString
      if let some detail := reason.getAppArgs[0]? then
        if let .ok value := Kernel.whnf env ctx detail then
          label := label ++ " " ++ (← ppExpr value).pretty
      throwError "a legal schedule stopped with {label} during assertion evaluation"
    | _ => throw ex

-- The compiler gives each site a name for its proposition. Unfold that
-- name once, keeping AssertionHolds intact for rule selection.
private def assertionTarget : TacticM Expr := do
  let expected := (← getMainTarget).consumeMData
  unless expected.isConst do return expected
  return (← unfoldDefinition? expected).getD expected

private def runtimeGoal (target : Expr) : Bool :=
  target.isAppOf ``Runtime.AssertionHoldsAt || target.isAppOf ``Runtime.AssertionHoldsWith ||
    target.isAppOf ``Runtime.AssertionHolds

/-- Prove each reached evaluation finishes with true. A plan describes
outer loops in sequential MIR. The optional `with` clause names its logical
parameter. For full runtime goals, `fuel` sets the bound for every legal
schedule. The default is 256 instructions per schedule. -/
syntax "mir_assert" (ppSpace colGt &"fuel" num)? (ppSpace colGt term)? (" with " ident)? : tactic

elab_rules : tactic
| `(tactic| mir_assert $[fuel $fuel:num]? $[$plan:term]? $[with $index:ident]?) => withMainContext do
  let original ← getMainGoal
  let target ← assertionTarget
  if runtimeGoal target then
    if plan.isSome || index.isSome then
      throwError "use `mir_assert fuel n` for runtime goals or prove a runtime invariant in Lean"
    let bound := fuel.getD (Syntax.mkNumLit "256")
    if target.isAppOf ``Runtime.AssertionHoldsWith then
      evalTactic (← `(tactic| apply External.allOracles))
      return ← withMainContext do
        evalTactic (← `(tactic| refine Runtime.AssertionHoldsAt.ofScan $bound:num ?_))
        External.verifyScan
    return ← runtimeAssertion target bound
  if let some n := fuel then throwErrorAt n "fuel applies only to runtime assertions"
  let start ← if target.isAppOf ``AssertionHolds then do
    let [g] ← evalTacticAt (← `(tactic| refine AssertionHolds.ofInputs ?_ (by cbv))) original
      | throwError "the selected assertion has no start in the entry body"
    pure g
  else pure original
  let goal ← introduceInputs start
  goal.withContext do
    let_expr AssertionAt program site args := (← goal.getType)
      | throwError "expected an assertion instance"
    let env ← getEnv
    let source := program.find? (fun e => e.constName?.any fun n => env.contains (n ++ `sources))
    let name := (source.bind (·.constName?)).getD .anonymous
    if let some plan := plan then
      let decl ← Term.elabTermAndSynthesize plan none
      replaceMainGoal (← verifyLoop goal name decl (index.map (·.getId)))
    else
      if let some id := index then throwErrorAt id "naming a loop parameter requires a plan"
      if ← tryAutomatic goal name program site args then
        return ← replaceMainGoal []
      let [entry] ← goal.apply (mkConst ``AssertionAt.straight)
        | throwError "expected an assertion instance"
      replaceMainGoal (← verifyEntry name #[] entry)

-- Route only the witness shape accepted by Returns.exists_of_total.
-- Ordinary existential goals still use Lean proof search.
private def contractGoal (target : Expr) : Bool := Id.run do
  let_expr Exists _ predicate := target
    | return target.isAppOf ``Returns || target.isAppOf ``Aborts ||
        target.isAppOf ``Total || target.isAppOf ``Safe
  let .lam _ _ body _ := predicate | return false
  let_expr And _ rhs := body.consumeMData | return false
  return rhs.consumeMData.isAppOf ``Returns

/-- Select the MIR tactic from the proposition and try checked proof
search on its remaining obligations. A plan and call contracts use the
same syntax as the corresponding explicit tactic. -/
syntax "some_auto" (ppSpace colGt term)? (" using " "[" term,* "]")? (" with " ident)? : tactic

elab_rules : tactic
| `(tactic| some_auto $[$plan:term]? $[using [$specs:term,*]]? $[with $index:ident]?) =>
  withMainContext <| VCG.withSearch do
    let target ← assertionTarget
    if runtimeGoal target || target.isAppOf ``AssertionHolds || target.isAppOf ``AssertionAt ||
        target.isAppOf ``Assertion.forInputs then
      if specs.isSome then throwError "assertion scans follow calls directly"
      return ← evalTactic (← `(tactic| mir_assert $[$plan:term]? $[with $index:ident]?))
    let phase := target.isAppOf ``Plan.entry || target.isAppOf ``Plan.transition
    if phase || contractGoal target then
      replaceMainGoal [← (← getMainGoal).change target]
      if phase then
        if plan.isSome || index.isSome then throwError "the phase goal already specifies its plan"
        return ← evalTactic (← `(tactic| mir_vcg_phase $[using [$specs:term,*]]?))
      return ← evalTactic (← `(tactic|
        mir_vcg $[$plan:term]? $[using [$specs:term,*]]? $[with $index:ident]?))
    if plan.isSome || specs.isSome || index.isSome then
      throwError "plans and call contracts require a MIR goal"
    let [] ← VCG.solve (← getMainGoal) (← `(tactic| first | omega | grind | skip))
      | throwError "some_auto could not prove the goal"
    replaceMainGoal []

end SomeLang.Proof
