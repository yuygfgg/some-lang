import SomeLang.Proof.Tactic.Reduction
import SomeLang.Proof.Transport
import Lean.Elab.Tactic.Cbv
import Lean.Meta.Tactic.Cases

/-!
Compile call contracts once. The caller can use a separately captured
function only after Lean verifies the body correspondence. A symbolic
call can split into several domains with different return or abort proofs.
-/

namespace SomeLang.Proof.VCG
open Lean Elab Tactic Meta

structure Rule where
  entry : Option Nat
  tactic : TSyntax `tactic

abbrev Rules := Array Rule

private def sameField (key : Name) (x y : Expr) : MetaM Bool :=
  isDefEq (mkApp (mkConst key) x) (mkApp (mkConst key) y)

-- A theorem can quantify over the layout table or an unused suffix.
-- Instantiate only a universally bound layout argument. The resulting
-- tables must still match exactly before the body correspondence check.
private def layoutArgument? (source program : Expr) (params : Array Expr) :
    MetaM (Option (Expr × Expr)) := withoutModifyingState do
  unless source.hasFVar do return none
  let layouts ← whnf (mkApp (mkConst ``Program.layouts) source)
  let tableType := mkApp (mkConst ``List [.zero]) (mkConst ``Layout)
  for x in params do
    unless layouts.containsFVar x.fvarId! && (← isDefEq (← inferType x) tableType) do continue
    let table ← mkFreshExprMVar tableType
    unless ← sameField ``Program.layouts (source.replaceFVar x table) program do
      throwError "the callee requires a different layout prefix"
    let value ← instantiateMVars table
    unless value.hasMVar || params.any (fun y => value.containsFVar y.fvarId!) do
      return some (x, value)
  return none

private def bodies (p : Expr) : MetaM (Array Expr) := do
  let table ← whnf (mkApp (mkConst ``Program.bodies) p)
  return (Meta.Tactic.Cbv.getListLitElems table).getD #[]

-- A cheap rejection test avoids enumerating call graphs for bodies with
-- different parameters or control flow. Only Renaming can accept a body.
private def couldMatch (left right : Expr) : MetaM Bool := do
  for field in [``Body.returnLocal, ``Body.entry, ``Body.locals] do
    unless ← sameField field left right do return false
  let size := fun b => mkApp2 (mkConst ``List.length [0]) (mkConst ``Block)
    (mkApp (mkConst ``Body.blocks) b)
  isDefEq (size left) (size right)

private def renaming? (source target : Expr) : TacticM (Option Expr) := do
  let order := mkApp (mkConst ``Transport.callOrder) target
  let check ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Renaming) source target order)
  let prove ← `(tactic| constructor <;> rfl)
  let some [] ← observing? (withoutRecover (evalTacticAt prove check.mvarId!)) | return none
  return some (← instantiateMVars check)

-- Normalizing parameter installation lets Lean infer data arguments from
-- the actual callee slots, including private backing cells.
private inductive Kind where
  | returns | aborts | witness

private def makeRule (entry : Option Nat) (spec : TSyntax `term) (kind : Kind) : TacticM Rule := do
  let tactic ← match kind with
    | .aborts => `(tactic| refine Invoke.abort (body := _) $spec (by rfl) (by cbv) ?_)
    | .returns => `(tactic| refine Invoke.resume (body := _) $spec (by rfl) (by cbv) ?_)
    | .witness => `(tactic| refine Invoke.witness (body := _) $spec (by rfl) (by cbv) ?_)
  return ⟨entry, tactic⟩

private def mappedRules (source program : Expr) (candidates : Array Nat)
    (spec : TSyntax `term) (kind : Kind) : TacticM Rules := do
  let mut rules := #[]
  for i in candidates do
    let target := mkApp3 (mkConst ``Program.mk) (mkApp (mkConst ``Program.bodies) program)
      (mkNatLit i) (mkApp (mkConst ``Program.layouts) program)
    let some checked ← renaming? source target | continue
    let witness ← Term.exprToSyntax checked
    let mapped ← match kind with
      | .aborts => `(term| Aborts.transport $spec $witness)
      | .returns => `(term| Returns.transport $spec $witness)
      | .witness => `(term| Returns.map_witness $spec (fun _ h => Returns.transport h $witness))
    rules := rules.push (← makeRule (some i) mapped kind)
  return rules

private def contract? (result : Expr) : Option (Kind × Expr) := do
  if result.isAppOf ``Aborts then return (.aborts, result)
  if result.isAppOf ``Returns then return (.returns, result)
  let_expr Exists _ pred := result | none
  guard pred.isLambda
  let_expr And _ spec := pred.bindingBody!.consumeMData | none
  let spec := spec.consumeMData
  guard (spec.isAppOf ``Returns)
  let args := spec.getAppArgs
  guard (!args[0]!.hasLooseBVars && !args[1]!.hasLooseBVars)
  return (.witness, spec)

private def compile (program : Expr) (rule : TSyntax `term) : TacticM Rules := do
  -- Inspect a theorem before elaboration inserts optional arguments.
  -- Ordinary applications still use their declared defaults.
  let head ← if let `(term| $id:ident) := rule then `(term| @$id) else pure rule
  let proof ← Term.elabTermAndSynthesize head none
  forallTelescope (← inferType proof) fun xs result => do
    let some (kind, result) := contract? result.consumeMData
      | throwErrorAt rule "expected Returns, Aborts or ∃ y, P y ∧ Returns with fixed inputs"
    let original := result.getAppArgs[0]!
    let layout ← withRef rule (layoutArgument? original program xs)
    let source := layout.elim original fun (x, value) => original.replaceFVar x value
    let mut args : Array (TSyntax `term) := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isExplicit then
        if let some (_, value) := layout.filter (·.1 == x) then
          args := args.push (← Term.exprToSyntax value)
        else
          args := args.push (← if ← isProp decl.type then `(term| ?_) else `(term| _))
    let spec ← `(term| ($rule $args*))
    let entry ← getNatValue? (← whnf (mkApp (mkConst ``Program.entry) source))
    -- A caller can quantify over its own table. Translate closed body lists
    -- even then. Symbolic programs only support direct theorem application.
    if xs.any (fun x => source.containsFVar x.fvarId!) ||
        (← whnf (mkApp (mkConst ``Program.bodies) source)).hasFVar ||
        (← whnf (mkApp (mkConst ``Program.bodies) program)).hasFVar then
      return #[← makeRule entry spec kind]
    unless ← sameField ``Program.layouts source program do
      throwErrorAt rule "different layouts, supply a theorem for this layout table or a layout parameter"
    if ← sameField ``Program.bodies source program then return #[← makeRule entry spec kind]
    let some original := entry.bind ((← bodies source)[·]?)
      | throwErrorAt rule "cannot locate the entry body of the callee theorem"
    let mut candidates := #[]
    for (candidate, i) in (← bodies program).zipIdx do
      if ← couldMatch original candidate then candidates := candidates.push i
    if candidates.isEmpty then
      throwErrorAt rule "no caller body matches the callee's locals and block count"
    -- A standalone capture normally uses body zero as its entry. A theorem
    -- about a nested helper can also include its original caller's bodies.
    if entry == some 0 then
      let rules ← mappedRules source program candidates spec kind
      unless rules.isEmpty do return rules
    let selected := mkApp (mkConst ``Transport.subprogram) source
    let some checked ← renaming? selected source
      | throwErrorAt rule "cannot verify the callee's reachable bodies in the original capture"
    let witness ← Term.exprToSyntax checked
    let restricted ← match kind with
      | .aborts => `(term| Aborts.restrict $spec $witness)
      | .returns => `(term| Returns.restrict $spec $witness)
      | .witness => `(term| Returns.map_witness $spec (fun _ h => Returns.restrict h $witness))
    let rules ← mappedRules selected program candidates restricted kind
    if rules.isEmpty then
      throwErrorAt rule "no caller body matches the callee's MIR and call targets"
    return rules

def compileRules (program : Expr) (specs : Array (TSyntax `term)) : TacticM Rules := do
  return (← specs.mapM (compile program)).flatten

private def currentBody (target : Expr) : MetaM (Option Nat) := do
  let_expr Invoke _ s _ _ := target | return none
  let_expr State.mk frame _ := s | return none
  let_expr Frame.mk body _ _ _ := frame | return none
  getNatValue? body

structure CallPath where
  resume : MVarId
  pending : List MVarId := []

-- A contract can compute an enum from an opaque Option. Split the
-- discriminant before the caller checks the returned tag and payload.
-- The equation remains available to the continuation and postcondition.
def resumeCases (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let_expr ContinueAt check := (← instantiateMVars (← goal.getType)).consumeMData | return [goal]
  let_expr AfterReturn _ _ _ value _ _ := check.consumeMData | return [goal]
  if value.hasMVar || (← isConstructorApp value) then return [goal]
  let result := (← Meta.Tactic.Cbv.cbvEntry value).getResultExpr value
  let some matcher ← matchMatcherApp? result.consumeMData | return [goal]
  let #[test] := matcher.discrs | return [goal]
  let some name := test.getAppFn.constName? | return [goal]
  unless (← Meta.Tactic.Cbv.cbvOpaque).contains name do return [goal]
  unless (← inferType test).isAppOf ``Option do return [goal]
  for decl in ← getLCtx do
    let_expr Eq _ lhs rhs := decl.type.consumeMData | continue
    if lhs == test && (← isConstructorApp rhs) then return [goal]
  let (args, goal) ← goal.generalize #[{ expr := test, hName? := some (← mkFreshUserName `result) }]
  return (← goal.cases args[0]!).toList.map (·.mvarId)

-- Keep the original propositions for a possible case split. Simplification
-- can introduce branch-local names that do not exist at the call site.
private def obligations (call : List MVarId) : TacticM (CallPath × Option Expr) := do
  let ([resume], premises) ← call.partitionM fun h => do
      let target := (← instantiateMVars (← h.getType)).consumeMData
      return target.getForallBody.consumeMData.isAppOf ``ContinueAt
    | throwError "expected one MIR call continuation"
  -- Only the continuation receives an abstract result or failure point.
  let (_, resume) ← resume.introNP (← resume.getType).getForallArity
  let mut pending := []
  let mut guards := []
  for h in premises do
    let condition ← instantiateMVars (← h.getType)
    let rest ← discharge h
    unless rest.isEmpty do
      pending := pending ++ rest
      guards := condition :: guards
  let path := { resume, pending : CallPath }
  let first :: rest := guards | return (path, none)
  for guard in guards do
    if guard.hasMVar || !(← isProp guard) then return (path, none)
  return (path, some (rest.foldr mkAnd first))

private def applySummary (goal : MVarId) (rule : Rule) : TacticM (CallPath × Option Expr) := do
  obligations (← withoutRecover (evalTacticAt rule.tactic goal))

-- Prefer a contract whose premises already hold. When two contracts match,
-- try the first on its domain and check the rest on the complement. Each
-- split removes a candidate, and every unresolved premise stays visible.
partial def invoke (rules : Rules) (goal : MVarId) : TacticM (List CallPath) :=
    goal.withContext do
  let entry ← currentBody (← goal.getType)
  let initial ← Tactic.saveState
  let mut candidates := #[]
  for rule in rules do
    if entry.isSome && rule.entry.isSome && entry != rule.entry then continue
    let some call ← observing? (withoutRecover (evalTacticAt rule.tactic goal)) | continue
    let (path, condition) ← obligations call
    if path.pending.isEmpty then return [path]
    candidates := candidates.push (rule, condition)
    initial.restore true
  match candidates.toList with
  | [] =>
    let [body] ← evalTacticAt (← `(tactic| apply Invoke.expand)) goal
      | throwError "cannot inline the MIR callee"
    return [{ resume := body }]
  | (rule, some test) :: rest@(_ :: _) =>
    let (yes, no) ← goal.byCases test `callPrecondition
    let (path, _) ← yes.mvarId.withContext (applySummary yes.mvarId rule)
    return path :: (← invoke (rest.map Prod.fst).toArray no.mvarId)
  | (rule, _) :: _ => return [(← applySummary goal rule).1]

end SomeLang.Proof.VCG
