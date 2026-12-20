import SomeLang.Proof.Tactic.Calls
import SomeLang.Source
import Lean.Elab.Tactic.Cbv
import Lean.Meta.Tactic.SplitIf
import Lean.Meta.Tactic.Replace
import Lean.Meta.Tactic.Cases

/-!
`mir_vcg` reduces concrete control flow and splits only symbolic conditions.
All reductions use Lean's proof-producing evaluator. Any arithmetic goal the
tactic cannot discharge remains available for a user proof.
-/

namespace SomeLang.Proof
open Lean Elab Tactic Meta VCG

/-- Prefer the compiler's location. Hand-written programs still have MIR points. -/
private def site (name : Name) (pc : Expr) : MetaM String := do
  let fallback := s!"MIR {← ppExpr pc}"
  let sources := name ++ `sources
  unless (← getEnv).contains sources do return fallback
  let loc ← mkAppM ``SomeLang.Compiler.lookup #[mkConst sources, pc]
  let_expr Option.some _ v := (← whnf loc) | return fallback
  let_expr SomeLang.Compiler.Location.mk file line col := (← whnf v) | return fallback
  let some path := getStringValue? file | return fallback
  return s!"{path}:{← ppExpr line}:{← ppExpr col}"

private def callSite (name : Name) (target : Expr) : MetaM String := do
  let_expr Invoke _ s _ _ := target | return "call precondition"
  let_expr State.mk _ stack := s | return "call precondition"
  let_expr List.cons _ caller _ := stack | return "call precondition"
  let_expr Caller.mk frame _ _ _ := caller | return "call precondition"
  let_expr Frame.mk body block op _ := frame | return "call precondition"
  let pc := mkApp3 (mkConst ``Point.mk) body block op
  return s!"call precondition at {← site name pc}"

private def invalidCut? (p : Program) (cuts : List Nat) : Option Nat := do
  let body ← p.bodies[p.entry]?
  cuts.find? (· ≥ body.blocks.length)

/-- Check the intraprocedural cuts of a `Plan.entry` goal and return its start goal. -/
def checkCoverage (name : Name) (program plan : Expr) (start : MVarId) :
    TacticM MVarId := do
  let [check, entry] ← evalTacticAt (← `(tactic| (unfold Plan.entry; constructor))) start
    | throwError "cannot check MIR cutpoints"
  let [] ← evalTacticAt (← `(tactic| cbv)) check | do
    let cuts ← mkAppM ``Plan.blocks #[plan]
    let invalid ← whnf (← mkAppM ``invalidCut? #[program, cuts])
    match_expr invalid with
    | Option.some _ block => throwError "cutpoint block {← whnf block} is outside the entry body"
    | _ => pure ()
    let point ← mkAppM ``uncoveredPoint? #[program, cuts]
    let witness ← match ← Meta.Tactic.Cbv.cbvEntry point with
      | .rfl .. => pure point
      | .step value .. => pure value
    let_expr Option.some _ pc := witness
      | throwError "check the entry block, successor indices and cutpoint numbers"
    let block ← whnf (mkApp (mkConst ``Point.block) pc)
    throwError "the cutpoints must cover every cycle in the entry body\n\
      a remaining cycle passes through block {block} at {← site name pc}"
  return entry

/-- `split` on an outer match would make the entire machine state symbolic.
Only split conditional branches that the kernel cannot decide directly. -/
private partial def paths (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  -- Use the evaluator directly. Trying reflexivity on a blocked segment
  -- would reduce the remaining list updates before considering its guard.
  let g ← match ← Meta.Tactic.Cbv.cbvEntry (← instantiateMVars (← goal.getType)) with
    | .rfl .. => pure goal
    | .step target proof .. => goal.replaceTargetEq target.consumeMData proof
  if (← g.getType).isTrue then
    g.assign (mkConst ``True.intro)
    return []
  if let some next ← knownConstructor g then return ← paths next
  if (← g.getType).isAppOf ``Invoke then return [g]
  let reduced ← simpIfTarget g (useDecide := true) (useNewSemantics := true)
  if reduced != g then return ← paths reduced
  let some (yes, no) ← splitIfTarget? g (useNewSemantics := true) | return [g]
  let descend := fun (branch : MVarId) => do
    unless (← branch.getType).isAppOf ``Obligation do
      if ← impossible branch then return []
    paths branch
  return (← descend yes.mvarId) ++ (← descend no.mvarId)

-- A joined plan introduces one case per cut. Avoid splitting unrelated
-- hypotheses that happen to carry a sum.
private partial def cutCases (goal : MVarId) (x : Expr) (binder : Option Name) : MetaM (List MVarId) :=
  goal.withContext do
    let ty ← whnf (← inferType x)
    if ty.isAppOf ``Prod && binder.isNone then
      return (← goal.cases x.fvarId!).toList.map (·.mvarId)
    unless ty.isAppOf ``Sum do return [goal]
    let cases ← goal.cases x.fvarId!
    return (← cases.toList.mapM fun c => do
      let field := c.fields[0]!
      let g ← match binder with
        | some name => c.mvarId.rename field.fvarId! name
        | none => pure c.mvarId
      cutCases g field binder).flatten

-- Reconstruct a witness by unification against the actual successor slots.
-- Each injection selects one cut. Products expose independent metavariables.
private partial def witnesses (ty : Expr) : TacticM (Array (TSyntax `term)) := do
  let ty ← whnf ty
  match_expr ty with
  | Sum a b =>
    let left ← (← witnesses a).mapM fun w => `(term| Sum.inl $w)
    let right ← (← witnesses b).mapM fun w => `(term| Sum.inr $w)
    return left ++ right
  | Prod a b =>
    let left ← witnesses a
    let right ← witnesses b
    return (← left.mapM fun l => right.mapM fun r => `(term| ($l, $r))).flatten
  | PUnit => return #[← `(term| ())]
  | _ => return #[← `(term| _)]

-- Match the backing cells before the references that describe them.
-- A length can be equal for many lists. The backing cell determines
-- which list is the logical witness.
private theorem byLocals {body block op : Nat} {stack : List Caller} {xs ys : List Slot}
    (locals : xs = ys) :
    State.mk ⟨body, block, op, xs⟩ stack = State.mk ⟨body, block, op, ys⟩ stack := by
  rw [locals]

private theorem byCons {x y : Slot} {xs ys : List Slot} (tail : xs = ys) (head : x = y) :
    x :: xs = y :: ys := by rw [tail, head]

-- A joined plan lists its blocks in the same order as the sum injections.
-- Custom plans may choose another representation. This only reorders attempts.
private def preferredCut? (point holds : Expr) (count : Nat) : MetaM (Option Nat) := do
  if count ≤ 1 then return none
  let_expr Plan.holds ty plan _ _ _ := holds | return none
  if plan.hasLooseBVars || plan.hasMVar then return none
  let pc ← whnf (mkApp (mkConst ``Point.block) point)
  let some block ← getNatValue? pc | return none
  let bs ← whnf (mkApp2 (mkConst ``Plan.blocks) ty plan)
  let list := (← Meta.Tactic.Cbv.cbvEntry bs).getResultExpr bs
  let some entries := Meta.Tactic.Cbv.getListLitElems list | return none
  unless entries.size == count do return none
  for (b, i) in entries.zipIdx do
    if (← getNatValue? b) == some block then return some i
  return none

private def atCutTactic (point condition : Expr) : TacticM (TSyntax `tactic) := do
  let_expr Exists ty _ := condition | return ← `(tactic| skip)
  let ws ← witnesses ty
  let some holds := condition.find? (·.isAppOfArity ``Plan.holds 5) | do
    let results ← ws.mapM fun w => `(tactic| refine ⟨$w, rfl, ?_⟩)
    return ← `(tactic| first $[| $results:tactic]* | skip)
  let direct ← ws.mapM fun w => `(tactic|
    first
    | refine ⟨$w, ⟨rfl, ?_, ?_⟩, ?_⟩
    | refine ⟨$w, rfl, ?_, ?_⟩)
  let byCells ← ws.mapM fun w => `(tactic|
    (first
     | refine' ⟨$w, ⟨?cells, ?_, ?_⟩, ?_⟩
     | refine' ⟨$w, ?cells, ?_, ?_⟩
     case cells =>
       cbv <;> apply byLocals
       repeat' apply byCons
       all_goals solve | rfl | simp_all))
  let attempts := match ← preferredCut? point holds ws.size with
    | some i => #[direct[i]!, byCells[i]!] ++ direct.eraseIdxIfInBounds i ++ byCells.eraseIdxIfInBounds i
    | none => direct ++ byCells
  `(tactic| first $[| $attempts:tactic]* | skip)

private def finish (name : Name) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let_expr Obligation pc fault condition := (← g.getType)
    | return if ← impossible g then [] else [g]
  let refineCut ← atCutTactic pc condition
  let exhausted := condition.isConstOf ``Exhausted
  let target ← g.change (if exhausted then mkConst ``False else condition)
  -- Unification must see the actual temporary values and the slot index
  -- used for each loan, even when the evaluator kept them symbolic.
  let opaqueDecls := ((← Meta.Tactic.Cbv.cbvOpaque).erase ``List.length).erase ``Plan.previous
  let vcs ← withCanUnfoldPred (fun cfg info => do
    if opaqueDecls.contains info.name then return false
    canUnfoldDefault cfg info) (withoutRecover (evalTacticAt refineCut target))
  let goals := (← vcs.mapM discharge).flatten
  unless goals.isEmpty do
    let origin ← site name pc
    let issue ← if exhausted then
      pure s!"segment bound reached at {origin}, supply a loop invariant or call theorem"
    else if vcs == [target] && (condition.find? (·.isAppOf ``Plan.holds)).isSome then
      pure s!"cannot reconstruct the cutpoint state at {origin}"
    else match_expr fault with
      | Option.some _ e => pure s!"{← ppExpr e} at {origin}"
      | _ => pure origin
    for goal in goals do appendTagSuffix goal (.mkSimple issue)
  return goals

/-- Check one segment and return any outstanding obligations, including call premises. -/
partial def verifySegment (name : Name) (rules : Rules) (goal : MVarId) :
    TacticM (List MVarId) := do
  let mut openGoals := []
  for g in ← paths goal do
    let target ← g.getType
    if target.isAppOf ``Invoke then
      for path in ← invoke rules g do
        unless path.pending.isEmpty do
          let issue ← callSite name target
          for h in path.pending do appendTagSuffix h (.mkSimple issue)
          openGoals := openGoals ++ path.pending
        for branch in ← resumeCases path.resume do
          openGoals := openGoals ++ (← verifySegment name rules branch)
    else
      openGoals := openGoals ++ (← finish name g)
  return openGoals

/-- Install arguments and check the entry segment of a `Start` goal. -/
def verifyEntry (name : Name) (rules : Rules) (goal : MVarId) : TacticM (List MVarId) := do
  if !(← instantiateMVars (← goal.getType)).hasFVar then return ← verifySegment name rules goal
  -- Unify Start before reducing its continuation. A symbolic Boolean can
  -- install immediately and would otherwise force the entire execution.
  let introEntry ← `(tactic|
    refine Start.intro (body := _) (frame := _) (by rfl)
      (Machine.enter_eq (by simp <;> cbv) ?_ (by rfl)) ?_ ?_)
  let [shape, valid, start] ← withCanUnfoldPred (fun cfg info => do
      if info.name == ``Start then return false
      canUnfoldDefault cfg info) (evalTacticAt introEntry goal)
    | throwError "cannot initialize the MIR entry"
  let shapes ← VCG.solve shape (← `(tactic|
    simp [*] <;> cbv <;> (try simp) <;> try omega))
  for h in shapes do appendTagSuffix h (.mkSimple "argument layout")
  let inputs ← VCG.solve valid (← `(tactic|
    simp [Value.valid, Fields.valid, Fields.ofList, *] at * <;> try omega))
  for h in inputs do appendTagSuffix h (.mkSimple "argument values")
  return shapes ++ inputs ++ (← verifySegment name rules start)

/-- Supply a plan for loops, use `using` for call theorems and `with`
to name the logical state in the remaining loop obligations. -/
syntax "mir_vcg" (ppSpace colGt term)? (" using " "[" term,* "]")? (" with " ident)? : tactic

elab_rules : tactic
| `(tactic| mir_vcg $[$plan:term]? $[using [$specs:term,*]]? $[with $index:ident]?) => withMainContext do
  let target := (← getMainTarget).consumeMData
  let target ← if target.isAppOf ``Exists then do
    let [total] ← (← getMainGoal).apply (mkConst ``Returns.exists_of_total)
      | throwError "expected ∃ y, P y ∧ Returns with fixed inputs"
    replaceMainGoal [total]
    instantiateMVars (← total.getType)
  else pure target
  let some program := target.getAppArgs[0]? | throwError "expected a call contract"
  let rules ← match specs with
    | some supplied => compileRules program supplied.getElems
    | none => pure #[]
  let env ← getEnv
  let source := program.find? (fun e => e.constName?.any fun n => env.contains (n ++ `sources))
  let name := (source.bind (·.constName?)).getD .anonymous
  let safe := target.isAppOf ``Safe
  let goal ← getMainGoal
  if let some syntaxPlan := plan then
    -- Expose the invariant and rank to simp without unfolding their arithmetic.
    let decl ← whnf (← Term.elabTermAndSynthesize syntaxPlan none)
    let rule := if safe then ``Plan.safe else ``Plan.total
    let [start, back] ← goal.apply (← mkAppM rule #[decl])
      | throwError "expected a call contract"
    let entry ← withRef syntaxPlan (checkCoverage name program decl start)
    let binder := index.map (·.getId)
    let (x, back) ← match binder with
      | some name => back.intro name
      | none => back.intro1P
    let mut goals ← verifyEntry name rules entry
    for branch in ← cutCases back (mkFVar x) binder do
      let [loop] ← evalTacticAt (← `(tactic| (intro old h; try simp at h))) branch
        | throwError "cannot introduce the loop invariant"
      goals := goals ++ (← verifySegment name rules loop)
    replaceMainGoal goals
  else
    if let some id := index then throwErrorAt id "naming a loop parameter requires a plan"
    let [entry] ← evalTacticAt (← if safe then `(tactic| (apply Total.safe; apply straight))
                                       else `(tactic| apply straight)) goal
      | throwError "expected a call contract"
    replaceMainGoal (← verifyEntry name rules entry)

end SomeLang.Proof
