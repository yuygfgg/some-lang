import Lean
import SomeLang.Runtime.Assertion.Cycle
import SomeLang.Numeric.Lemmas

/-!
Prove the runtime scan for an arbitrary external environment. Reducing
a concrete prefix in the kernel avoids expanding the heap into a tactic
goal. At a symbolic branch keep the continuation and check both sides.
Every split constructs an ordinary proof term for the original equation.
-/

namespace SomeLang.Proof.External
open Lean Elab Meta Tactic Runtime.Assertion

-- The reduced machine states in a scan share their prefixes. Abstracting a
-- free oracle under every branch would copy these prefixes at each binder
-- depth. Use a closed term that selects a counterexample if one exists.
noncomputable def counterexample (p : Runtime.Program) (body site : Nat)
    (bindings : FFI.Bindings) : FFI.Oracle :=
  Classical.epsilon fun oracle => ¬ Runtime.AssertionHoldsAt p body site { bindings, oracle }

theorem allOracles {p : Runtime.Program} {body site : Nat} {bindings : FFI.Bindings}
    (proof : Runtime.AssertionHoldsAt p body site
      { bindings, oracle := counterexample p body site bindings }) :
    Runtime.AssertionHoldsWith p body site bindings := by
  intro oracle
  apply Classical.byContradiction
  intro fail
  have bad : ∃ other, ¬ Runtime.AssertionHoldsAt p body site { bindings, oracle := other } :=
    ⟨oracle, fail⟩
  exact Classical.epsilon_spec bad proof

private theorem onBool (b : Bool) (k : (x : Bool) → b = x → Option Issue)
    (yes : ∀ h, k true h = none) (no : ∀ h, k false h = none) : k b rfl = none := by
  cases b
  · exact no rfl
  · exact yes rfl

private theorem known (b val : Bool) (k : (x : Bool) → b = x → Option Issue)
    (h : b = val) (p : k val h = none) : k b rfl = none := by cases h; exact p

private theorem reflects (p : Prop) (d : Decidable p) (b : Bool) (h : @decide p d = b) :
    Bool.Reflects b p := by cases h; exact d.reflects_decide

private theorem onProgress (tag : FFI.Progress) (k : FFI.Progress → Option Issue)
    (a : k .respond = none) (b : k .stop = none) (c : k .wait = none) : k tag = none := by
  cases tag <;> assumption

private def reduce (v : Expr) : MetaM Expr := do
  let .ok r := Kernel.whnf (← getEnv) (← getLCtx) v
    | throwError "cannot reduce the runtime scan. Use a smaller proof segment or a hand-written invariant"
  return r

private def boolEq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a b

/-- A stuck recursor exposes the next choice through its major premise.
Keep the other arguments intact. Abstracting a decision also transports
the proof that the decision agrees with its proposition. -/
private partial def nextChoice (e : Expr) (plug : Expr → Expr := id) :
    MetaM (Name × Expr × Expr) := withIncRecDepth do
  let fn := e.getAppFn
  let some (.recInfo info) := (← getEnv).find? (fn.constName?.getD .anonymous)
    | throwError "cannot split the next symbolic external operation. Supply a proof of the scan in Lean"
  let i := info.getMajorIdx
  let args := e.getAppArgs
  let some choice := args[i]? | throwError "incomplete runtime operation"
  let rebuild := fun value => plug (mkAppN fn (args.set! i value))
  if fn.isConstOf ``FFI.Progress.rec then
    let k := mkLambda `progress .default (mkConst ``FFI.Progress) (rebuild (mkBVar 0))
    return (``FFI.Progress, choice, k)
  unless fn.isConstOf ``Bool.rec do return ← nextChoice (← reduce choice) rebuild
  let mut branch := args.set! i (mkBVar 1)
  if choice.isAppOf ``Decidable.decide && args[i+1]?.any (·.isAppOf ``Decidable.reflects_decide) then
    let h := mkApp4 (mkConst ``reflects) choice.getAppArgs[0]! choice.appArg! (mkBVar 1) (mkBVar 0)
    branch := branch.set! (i+1) h
  let body := mkLambda `eq .default (boolEq choice (mkBVar 0)) (plug (mkAppN fn branch))
  return (``Bool, choice, mkLambda `choice .default (mkConst ``Bool) body)

/-- Remove the state carried by a result pair and the execution prefix
carried by the sample index. This leaves arithmetic over oracle values
for the path solver. All replacements must be definitionally equal. -/
private partial def compact (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := e.headBeta
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let pair ← reduce e.appArg!
    if pair.isAppOf ``Prod.mk then
      return ← compact pair.getAppArgs[if e.isAppOf ``Prod.fst then 2 else 3]!
  if e.isAppOfArity ``FFI.Oracle.sample 2 then
    return mkApp2 e.getAppFn (← reduce e.getAppArgs[0]!) (← reduce e.appArg!)
  if e.isAppOf ``FFI.World.cursor then return ← reduce e
  if e.isAppOfArity ``List.length 2 then
    let n ← reduce e
    if n.rawNatLit?.isSome then return n
  if !e.isApp || e.isAppOf ``Runtime.State.mk || e.isAppOf ``counterexample then return e
  return mkAppN e.getAppFn (← e.getAppArgs.mapM compact)

private def fromWord? (b : Expr) : Option (Expr × Expr) := do
  let_expr Decidable.decide prop d := b | none
  let_expr IntTy.inRange _ x := prop | none
  let_expr IntTy.fromBits ty bits := x | none
  let h := mkApp2 (mkConst ``IntTy.fromBits_inRange) ty bits
  return (prop, mkApp3 (mkConst ``decide_eq_true) prop d h)

private def impossible? : TacticM (Option Expr) := do
  let goal ← mkFreshExprMVar (mkConst ``False)
  observing? <| withoutRecover do
    let [] ← evalTacticAt (← `(tactic|
      (simp_all <;> first | omega | split at * <;> (try simp_all) <;> omega))) goal.mvarId! | failure
    instantiateMVars goal

private def empty : Expr := mkApp (mkConst ``Option.none [0]) (mkConst ``Issue)
private def resultType : Expr := mkApp (mkConst ``Option [0]) (mkConst ``Issue)

private def pathDescription (facts : List (Expr × Expr × Expr)) : TacticM MessageData := do
  withLocalDeclD `oracle (mkConst ``FFI.Oracle) fun oracle => do
    let mut path := m!""
    for (condition, result, _) in facts.reverse do
      let formula := condition.replace fun e =>
        if e.isAppOfArity ``FFI.Oracle.sample 2 then
          some (mkApp2 e.getAppFn oracle e.appArg!)
        else none
      -- A stuck projection can retain the whole interpreter store.
      if (← formula.numObjs) > 512 then continue
      path := path ++ m!"\n  {← ppExpr formula} = {result}"
    return path

private partial def checkPath (scan : Expr) (facts : List (Expr × Expr × Expr)) :
    TacticM Expr := withIncRecDepth do
  checkSystem "external assertion scan"
  let value ← reduce scan
  if value.isAppOf ``Option.none then return mkApp2 (mkConst ``Eq.refl [1]) resultType empty
  if value.isAppOf ``Option.some then
    let issue := value.appArg!
    if !facts.isEmpty then
      if let some h ← impossible? then
        let eq := mkApp3 (mkConst ``Eq [1]) resultType value empty
        return mkApp2 (mkConst ``False.elim [0]) eq h
    let reason ← reduce issue
    if reason.isAppOf ``Issue.exhausted then
      throwError "an external path reached the step bound. Increase `mir_assert fuel n` or supply a proof in Lean"
    let path ← pathDescription facts
    if reason.isAppOf ``Issue.failed then
      let fault ← reduce reason.appArg!
      if fault.isConstOf ``Fault.foreignContract then
        throwError "invalid foreign shadow result, buffer write or callback{path}"
      throwError "could not prove the assertion for every external reply ({← ppExpr fault}). \
        A call during evaluation must also finish.{path}"
    throwError "could not prove the assertion for every external reply ({← ppExpr reason})"
  let (kind, choice, k) ← nextChoice value
  if kind == ``FFI.Progress then
    let branch := fun tag => checkPath (k.beta #[mkConst tag]) facts
    return mkApp5 (mkConst ``onProgress) choice k (← branch ``FFI.Progress.respond)
      (← branch ``FFI.Progress.stop) (← branch ``FFI.Progress.wait)
  let b ← compact choice
  let use := fun v h => do
    let proof ← checkPath (k.beta #[v, h]) facts
    return mkApp5 (mkConst ``known) b v k h proof
  for (old, v, h) in facts do
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) old b then return ← use v h
  if let some (range, h) := fromWord? b then
    let val := mkConst ``Bool.true
    let proof ← withLocalDeclD `valid range fun bound => do
      let sub ← checkPath (k.beta #[val, h]) ((b, val, h) :: facts)
      mkLambdaFVars #[bound] sub
    let valid := mkApp3 (mkConst ``of_decide_eq_true) range b.appArg! h
    return mkApp5 (mkConst ``known) b val k h (mkApp proof valid)
  let branch := fun v => withLocalDeclD `path (boolEq b v) fun h => do
    let proof ← checkPath (k.beta #[v, h]) ((b, v, h) :: facts)
    mkLambdaFVars #[h] proof
  return mkApp4 (mkConst ``onBool) b k (← branch (mkConst ``Bool.true))
    (← branch (mkConst ``Bool.false))

def verifyScan : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let expected ← getMainTarget
  let_expr Eq _ lhs _ := expected | throwError "expected a runtime scan equation"
  let proof ← checkPath lhs []
  let env ← getEnv
  let ctx ← getLCtx
  let .ok ty := Kernel.check env ctx proof
    | throwError "the kernel could not check the symbolic runtime scan"
  let .ok true := Kernel.isDefEq env ctx ty expected
    | throwError "the symbolic scan did not establish this assertion"
  goal.assign proof
  replaceMainGoal []

end SomeLang.Proof.External
