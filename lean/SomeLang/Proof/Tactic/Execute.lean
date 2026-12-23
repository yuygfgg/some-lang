import SomeLang.Proof.Result
import SomeLang.Proof.Assertion.External

/-!
Check the program in the runtime that executes assertions. At a symbolic
choice, retain the continuation and prove both outcomes. Only a completed,
observable run can supply a result to a contract.
-/

namespace SomeLang.Proof
namespace VCG

-- An entry failure is never an observation of an executed program.
private def guardedRun (p : Program) (args : List Value) (fuel : Nat) : Observation :=
  match Runtime.init p args with
  | .running s => (Runtime.run fuel (.running s)).observe
  | .stopped _ => .unavailable .badArguments

private def Accepts (post : Outcome → Prop) : Observation → Prop
  | .stopped o => post o
  | _ => False

variable {p : Program} {args : List Value} {v : Value} {updates : List Slot}
  {reason : AbortReason} {post : Outcome → Prop}

private theorem checkTotal (fuel : Nat) (ok : Accepts post (guardedRun p args fuel)) :
    Total p args post := by
  unfold guardedRun at ok
  cases start : Runtime.init p args <;> rw [start] at ok
  · rename_i s
    change Accepts post (Runtime.run fuel (.running s)).observe at ok
    cases stop : (Runtime.run fuel (.running s)).observe <;> rw [stop] at ok
    · exact ⟨s, start, fuel, _, stop, ok⟩
    · contradiction
    · contradiction
  · contradiction

private theorem checkSafe (fuel : Nat) (ok : Accepts post (guardedRun p args fuel)) :
    Safe p args post := (checkTotal fuel ok).safe

private theorem checkReturns (fuel : Nat)
    (ok : Accepts (· = .returned v updates) (guardedRun p args fuel)) :
    Returns p args v updates := by
  obtain ⟨n, result, stop, eq⟩ := (checkTotal fuel ok).execute
  exact ⟨n, by rw [stop, eq]⟩

private def isAbort (reason : AbortReason) : Outcome → Prop
  | .failed _ (.abort r) => r = reason
  | _ => False

private theorem checkAborts (fuel : Nat) (ok : Accepts (isAbort reason) (guardedRun p args fuel)) :
    Aborts p args reason := by
  obtain ⟨n, result, stop, valid⟩ := (checkTotal fuel ok).execute
  cases result with
  | returned => contradiction
  | failed pc fault =>
    cases fault <;> try contradiction
    exact ⟨n, pc, by rw [stop, show _ = reason from valid]⟩

private theorem splitBool (post : Outcome → Prop) (b : Bool)
    (k : (x : Bool) → b = x → Observation)
    (yes : ∀ h, Accepts post (k true h)) (no : ∀ h, Accepts post (k false h)) :
    Accepts post (k b rfl) := by
  cases b
  · exact no rfl
  · exact yes rfl

private theorem knownBool (post : Outcome → Prop) (b v : Bool)
    (k : (x : Bool) → b = x → Observation)
    (h : b = v) (ok : Accepts post (k v h)) : Accepts post (k b rfl) := by
  cases h
  exact ok

open Lean Elab Meta Tactic

private theorem shiftLeft (x : Int) (n : Nat) : x <<< n = x.shiftLeft n := rfl
private theorem shiftRight (x : Int) (n : Nat) : x >>> n = x.shiftRight n := rfl

-- Normalize the constructors of an observation. The fields of a return
-- can still contain suspended store reads. Keep symbolic arithmetic
-- intact and expose only the observable values to the path solver.
private partial def observation (e : Expr) : MetaM Expr := withIncRecDepth do
  let v ← External.reduce e
  let some (.ctorInfo c) := (← getEnv).find? (v.getAppFn.constName?.getD .anonymous)
    | return ← External.compact e
  let args := v.getAppArgs
  if [``Outcome, ``Slot, ``Fields, ``Option, ``List].contains c.induct then
    let fields ← (args.extract c.numParams args.size).mapM observation
    return mkAppN v.getAppFn (args.extract 0 c.numParams ++ fields)
  if c.induct == ``Value then
    if c.name == ``Value.int || c.name == ``Value.float then
      return mkApp2 v.getAppFn (← External.reduce args[0]!) (← External.compact args[1]!)
    if c.name == ``Value.bool then return mkApp v.getAppFn (← External.compact args[0]!)
    if args.isEmpty then return v
    let front ← args.pop.mapM External.reduce
    return mkAppN v.getAppFn (front.push (← observation args.back!))
  if c.induct == ``Point || c.induct == ``Fault then
    return mkAppN v.getAppFn (← args.mapM External.reduce)
  return ← External.compact v

-- Check path consistency before reducing an out-of-bounds access on
-- an impossible branch. Failure to find a contradiction is harmless.
private def contradiction? : TacticM (Option Expr) := observing? <| withoutRecover do
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  let [] ← evalTacticAt (← `(tactic|
    (try simp +decide [Value.valid, Fields.valid, Fields.ofList,
      IntTy.width, IntTy.signed, IntTy.minValue] at *)
    <;> omega)) goal.mvarId! | failure
  instantiateMVars goal

-- The proof term branches only where evaluation of the real runtime
-- blocks. Keep unsolved postconditions in their branch's local context.
private partial def path (post action : Expr) (goals : IO.Ref (Array MVarId)) (ctx : Path.Context) :
    TacticM Expr := withIncRecDepth do
  checkSystem "runtime contract"
  let value ← External.reduce action
  if value.isAppOf ``Observation.stopped then
    let out ← observation value.appArg!
    let goal ← mkFreshExprSyntheticOpaqueMVar (post.beta #[out])
    goals.modify (·.push goal.mvarId!)
    return goal
  if value.isAppOf ``Observation.running || value.isAppOf ``Observation.unavailable then
    let impossible ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    goals.modify (·.push impossible.mvarId!)
    return impossible
  let (kind, choice, k) ← External.nextChoice value
  unless kind == ``Bool do throwError "expected a Boolean guard"
  let b ← External.compact choice
  let use := fun v h => do
    let proof ← path post (k.beta #[v, h]) goals (ctx.record b v h)
    return mkApp6 (mkConst ``knownBool) post b v k h proof
  if let some (v, h) := ctx.known[b]? then return ← use v h
  Path.withFacts b do
    if ← searchEnabled then
      if let some (v, h) ← Path.guardValue? b then return ← use v h
    let branch := fun v => withLocalDeclD `path (Path.boolEq b v) fun h => do
      let next := k.beta #[v, h]
      let proof ← match ← contradiction? with
        | some absurd => pure (mkApp2 (mkConst ``False.elim [0])
            (mkApp2 (mkConst ``Accepts) post next) absurd)
        | none => path post next goals (ctx.branch b v h)
      mkLambdaFVars #[h] proof
    return mkApp5 (mkConst ``splitBool) post b k (← branch (mkConst ``Bool.true))
      (← branch (mkConst ``Bool.false))

private theorem checkedBranch {α : Sort u} (b v : Bool) (k : (x : Bool) → b = x → α)
    (result : α) (h : b = v) (proof : k v h = result) : k b rfl = result := by
  cases h
  exact proof

-- A loop proof can specify a complete checkpoint, including its heap
-- and pending assertions. Check it directly by kernel conversion.
private partial def segment (type lhs rhs : Expr) : TacticM Expr := withIncRecDepth do
  checkSystem "runtime segment"
  let value ← External.reduce lhs
  if ← isConstructorApp value then
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) value rhs then
      return ← mkEqRefl rhs
    throwError "the computed runtime state or outcome differs from the proposed endpoint"
  let (kind, choice, k) ← External.nextChoice value
  unless kind == ``Bool do throwError "the segment depends on external progress"
  let guard ← External.compact choice
  Path.withFacts guard <| Path.requireGuard guard fun v h => do
    let proof ← segment type (k.beta #[v, h]) rhs
    return mkApp7 (mkConst ``checkedBranch [← getLevel type]) type guard v k rhs h proof

/-- Check an equation for a finite segment. The proof must determine
each symbolic guard and establish the exact endpoint. -/
elab "mir_step" : tactic => withMainContext do
  let_expr Eq type lhs rhs := (← instantiateMVars (← getMainTarget))
    | throwError "expected an equation for a runtime segment"
  let proof ← segment type lhs rhs
  (← getMainGoal).assign proof
  replaceMainGoal []

/-- Prove a runtime contract with a bounded execution. The default
allowance is 256 steps. A run that exhausts its allowance leaves a false
obligation. A proof of termination also suffices for `Safe`. -/
syntax "mir_vcg" (ppSpace colGt &"fuel" num)? : tactic

elab_rules : tactic
| `(tactic| mir_vcg $[fuel $bound:num]?) => withMainContext do
  let target := (← getMainTarget).consumeMData
  let rule ← match target.getAppFn.constName? with
    | some ``Returns => pure ``checkReturns
    | some ``Aborts => pure ``checkAborts
    | some ``Total => pure ``checkTotal
    | some ``Safe => pure ``checkSafe
    | _ => throwError "expected a runtime contract {← ppExpr target}"
  let n := bound.map (·.getNat) |>.getD 256
  let [goal] ← (← getMainGoal).apply (mkAppN (mkConst rule) (target.getAppArgs.push (toExpr n)))
    | throwError "expected a single contract obligation"
  let_expr Accepts post action := (← instantiateMVars (← goal.getType))
    | throwError "expected a checked runtime result"
  let pending ← IO.mkRef #[]
  let proof ← path post action pending {}
  goal.assign proof
  let discharge ← `(tactic| first
    | rfl
    | (try simp +decide [isAbort, Value.valid, Fields.valid, Fields.ofList, Value.ty, Value.matchesLayout,
        Numeric.adapt, IntTy.width, IntTy.signed, IntTy.minValue, shiftLeft, shiftRight] at *)
      <;> first | omega | grind | skip)
  let goals ← (← pending.get).toList.mapM fun g => VCG.solve g discharge
  replaceMainGoal goals.flatten

end VCG
end SomeLang.Proof
