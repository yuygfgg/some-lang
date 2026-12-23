import SomeLang.FFI.Basic
import SomeLang.Proof.Tactic.Reduction

/-! Decide guards and refute impossible paths in the current Lean context. -/

namespace SomeLang.Proof.Path
open Lean Elab Meta Tactic

def boolEq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a b

-- Match the compact guard exactly. Conversion between unrelated numeric
-- widths can unfold large terms, and a missed match only costs a retry.
structure Context where
  known : Std.HashMap Expr (Expr × Expr) := {}
  branches : List (Expr × Expr) := []

def Context.record (ctx : Context) (b v proof : Expr) : Context :=
  { ctx with known := ctx.known.insert b (v, proof) }

def Context.branch (ctx : Context) (b v proof : Expr) : Context :=
  { ctx.record b v proof with branches := (b, v) :: ctx.branches }

-- The closed oracle can contain a complete program. Show the sample
-- index in diagnostics without printing the witness or the store.
def describe? (e : Expr) : MetaM (Option Format) :=
  withLocalDeclD `oracle (mkConst ``FFI.Oracle) fun oracle => do
    let formula := e.replace fun term =>
      if term.isAppOfArity ``FFI.Oracle.sample 2 then
        some (mkApp2 term.getAppFn oracle term.appArg!)
      else none
    if (← formula.numObjs) > 512 then return none
    return some (← ppExpr formula)

/-- Carry a checked arithmetic fact into both sides of the current guard.
Closing the binder here prevents the fact from leaking into sibling paths. -/
def withFacts (guard : Expr) (visit : TacticM Expr) : TacticM Expr := do
  unless ← VCG.searchEnabled do return ← visit
  introduce (← Arithmetic.derive guard)
where
  introduce : List Expr → TacticM Expr
    | [] => visit
    | proof :: rest => do
      let type ← inferType proof
      if ← isTracingEnabledFor `some_auto then
        if let some summary ← describe? type then trace[some_auto] "derived {summary}"
      withLocalDeclD `bound type fun h => do
        -- Abstract the shared runtime term once. A preliminary recursive
        -- occurrence test can visit the same state exponentially often.
        return mkApp (← mkLambdaFVars #[h] (← introduce rest)) proof

-- A summary can test a decidable proposition through a named predicate.
-- Expose the proposition without unfolding the interpreter in the goal.
private def exposeDecision (b : Expr) : MetaM Expr := do
  let_expr Decidable.decide prop _ := b | return b
  let_expr Eq _ test _ := prop | return b
  if test.isAppOf ``Decidable.decide then return b
  let some checked ← unfoldDefinition? test | return b
  unless checked.isAppOf ``Decidable.decide do return b
  return b.replace fun e => if e == test then some checked else none

/-- Prove a symbolic guard from the current path. -/
def guardValue? (b : Expr) : TacticM (Option (Expr × Expr)) := do
  let predicate ← exposeDecision b
  -- A summary can compare whole sequences. Only try congruence and
  -- case splitting after exposing a predicate behind such a check.
  let solve ← if predicate == b then `(tactic| omega) else `(tactic| first | omega | grind)
  for v in [mkConst ``Bool.true, mkConst ``Bool.false] do
    let attempt ← observing? <| withoutRecover do
      let test ← mkFreshExprSyntheticOpaqueMVar (boolEq predicate v)
      let [] ← evalTacticAt (← `(tactic| first
        | assumption
        | (try simp +decide [Value.valid, Fields.valid, Fields.ofList, IntTy.inRange,
            IntTy.width, IntTy.signed, IntTy.minValue, IntTy.maxValue, List.Perm.swap,
            List.filter_cons] at *)
          <;> $solve:tactic)) test.mvarId! | failure
      instantiateMVars test
    if let some proof := attempt then return some (v, proof)
  return none

private def impossible? : TacticM (Option Expr) := do
  let goal ← mkFreshExprMVar (mkConst ``False)
  observing? <| withoutRecover do
    let solve ← `(tactic| first
      | (simp_all <;> first | omega | split at * <;> (try simp_all) <;> omega)
      | (try simp +decide [Value.valid, Value.ty, Value.matchesLayout,
          Numeric.adapt, IntTy.width, IntTy.signed, IntTy.minValue] at *)
        <;> first | omega | grind)
    let [] ← evalTacticAt solve goal.mvarId! | failure
    instantiateMVars goal

-- Take the transitive closure through shared variables. Dropping a
-- hypothesis can only make the proof harder. Closed oracle expressions
-- have no local variables, so retain all small facts for them.
private def pathHints (g : MVarId) (focus : Expr) : MetaM Crush.Hints := g.withContext do
  let mut facts := #[]
  for h in ← getLCtx do
    if h.isImplementationDetail || h.type.hasMVar then continue
    if h.type.isForall && !h.type.isArrow then continue
    if h.type.approxDepth > 64 then continue
    unless ← isProp h.type do continue
    if (← h.type.numObjs) > 512 then continue
    facts := facts.push (h, (collectFVars {} h.type).fvarIds)
  let mut relevant := collectFVars {} focus
  if !relevant.fvarIds.isEmpty then
    repeat
      let count := relevant.fvarIds.size
      for (h, vars) in facts do
        if vars.any relevant.fvarSet.contains then relevant := collectFVars relevant h.type
      if relevant.fvarIds.size == count then break
  let terms := facts.filterMap fun (h, vars) =>
    if relevant.fvarIds.isEmpty || vars.isEmpty || vars.any relevant.fvarSet.contains then
      some (h.toExpr, toString h.userName)
    else none
  return { only := true, allHyps := false, terms }

private def proveWithSmt? (target focus : Expr) : TacticM (Option Expr) := do
  unless ← VCG.searchEnabled do return none
  Inspection.requireVerification
  observing? <| withoutRecover do
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let remaining ← evalTacticAt (← `(tactic| try simp +decide [Value.valid,
      Fields.valid, Fields.ofList, IntTy.width, IntTy.signed, IntTy.minValue] at *)) goal.mvarId!
    for g in remaining do
      let hints ← pathHints g focus
      if hints.terms.isEmpty && (← g.getType).isConstOf ``False then failure
      guard (← VCG.smt g hints)
    instantiateMVars goal

/-- An exact segment cannot continue with an undetermined guard. Only
automatic induction may use the solver to select its successor. -/
def requireGuard (b : Expr) (visit : Expr → Expr → TacticM Expr) : TacticM Expr := do
  if let some (v, h) ← guardValue? b then return ← visit v h
  if ← VCG.searchEnabled then
    for v in [mkConst ``Bool.true, mkConst ``Bool.false] do
      let type := boolEq b v
      if let some proof ← proveWithSmt? type b then
        -- The next operation can test the same Boolean through a
        -- different expression. Share the solver's proof with it.
        return ← withLocalDeclD `path type fun h => do
          return mkApp (← mkLambdaFVars #[h] (← visit v h)) proof
  throwError "the current hypotheses do not determine the branch {b}"

/-- Reserve SMT for a failed scan. An ordinary split needs only a cheap
consistency check. On failure leave the original runtime diagnostic intact. -/
def refute? (focus? : Option Expr := none) : TacticM (Option Expr) := do
  if let some proof ← impossible? then return some proof
  let some focus := focus? | return none
  proveWithSmt? (mkConst ``False) focus

end SomeLang.Proof.Path
