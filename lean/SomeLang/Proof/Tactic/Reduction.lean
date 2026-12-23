import Lean
import SomeLang.Audit
import SomeLang.Proof.Inspection
import SomeLang.Proof.Tactic.Arithmetic
import Crush

/-! Discharge local obligations with kernel-checked proofs. -/

namespace SomeLang.Proof.VCG
open Lean Elab Tactic Meta

private theorem boolIdentity (b : Bool) :
    Bool.rec (motive := fun _ => Bool) false true b = b := by cases b <;> rfl

private theorem boolOr (x y : Bool) :
    Bool.rec (motive := fun _ => Bool) x true y = (y || x) := by cases y <;> rfl

private theorem unequal (x y : Nat) : x.beq y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

-- Restore standard arithmetic notation after evaluating a symbolic guard.
private theorem integerAdd (x y : Int) : Int.add x y = x + y := rfl
private theorem integerSub (x y : Int) : Int.sub x y = x - y := rfl
private theorem integerMul (x y : Int) : Int.mul x y = x * y := rfl

private theorem nonnegative (x : Int) : x.NonNeg ↔ 0 ≤ x := by
  change x.NonNeg ↔ (x - 0).NonNeg
  simp

initialize registerTraceClass `some_auto

register_option someLang.proof.smtBudgetMs : Nat := {
  defValue := 5000
  descr := "Time in milliseconds for SMT attempts in one some_auto invocation. \
    Zero disables SMT. An attempt already in progress can finish."
}

-- Only some_auto owns an SMT budget. Tactic rollback restores the goals,
-- but cannot refund time already spent in a solver or in proof replay.
private initialize budget : EnvExtension (Option (IO.Ref Nat)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

def searchEnabled : CoreM Bool := do
  return (budget.getState (← getEnv)).isSome

def withSearch {α} (action : TacticM α) : TacticM α := do
  if ← searchEnabled then return ← action
  let remaining ← IO.mkRef (someLang.proof.smtBudgetMs.get (← getOptions))
  modifyEnv fun env => budget.setState env (some remaining)
  try action finally modifyEnv fun env => budget.setState env none

-- A partial simplification is not a success. Roll back the entire
-- attempt, including any auxiliary declarations and solver messages.
private def attempt (label : MessageData) (action : TacticM Unit) : TacticM Bool := do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (do
    Crush.withReplayHeartbeats <| withoutRecover action
    trace[some_auto] "{label} closed the goal"
    return true) fun e => do
      saved.restore
      trace[some_auto] "{label} declined: {e.toMessageData}"
      return false

def closes (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool :=
  attempt m!"{tac}" do
    let [] ← evalTacticAt tac g | failure

-- Respect an explicit backend, including "none". Without a selection,
-- prefer the solver that can supply CPC and Alethe certificates.
private def solverConfig (ms : Nat) : CoreM Crush.Config := do
  let opts ← getOptions
  let cfg ← Crush.Config.ofOptionsChecked opts
  let backend ← if opts.contains `crush.backend then pure cfg.backend
    else if ← Crush.Solver.backendAvailable .cvc5 then pure .cvc5
    else pure .z3
  -- Crush can emit a universal defining equation even after rewriting
  -- its uses. Let cvc5 eliminate such definitions before instantiation.
  let additionalArgs := if backend == .cvc5 && !opts.contains `crush.additionalArgs then
      #["--macros-quant", "--macros-quant-mode=ground"]
    else cfg.additionalArgs
  let limit := if opts.contains `crush.timeout then cfg.timeout else 2
  let seconds := (ms + 999) / 1000
  return { cfg with
    backend, additionalArgs, timeout := if limit == 0 then seconds else min limit seconds
    trust := .reconstruct, trustBvDecide := false
    trustNativeDecide := Audit.nativeDecideEnabled &&
      opts.getBool `crush.reconstruct.trustNativeDecide true }

/-- Run one checked solver attempt. The caller can restrict the query to
the facts relevant to a path without changing the proof context. -/
def smt (g : MVarId) (hints : Crush.Hints := {}) : TacticM Bool := g.withContext do
  let some remaining := budget.getState (← getEnv) | return false
  let ms ← remaining.get
  if ms == 0 then return false
  let cfg ← solverConfig ms
  let some exe := Crush.Solver.backendExe cfg.backend | return false
  Inspection.requireVerification
  let start ← IO.monoMsNow
  let closed ← attempt m!"crush ({exe}, {cfg.reconstruct})" do
    let (_, goal) ← g.intros
    Crush.runCrush goal cfg hints
    guard !(← instantiateMVars (mkMVar g)).hasMVar
  let elapsed := (← IO.monoMsNow) - start
  remaining.modify (· - elapsed)
  trace[some_auto] "{exe} and proof replay took {elapsed} ms, {← remaining.get} ms left"
  unless closed do
    unless ← Crush.Solver.backendAvailable cfg.backend do
      appendTagSuffix g (.mkSimple s!"crush could not find {exe} on PATH")
  return closed

private def search (g : MVarId) (simplify : Bool) : TacticM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  unless ← isProp target do return false
  if !target.hasFVar && !target.hasMVar then
    if ← closes g (← `(tactic| decide +kernel)) then return true
    -- Keep the effectful attempt inside the policy branch. A nested
    -- monadic action in a Boolean expression runs before the test.
    if Audit.nativeDecideEnabled then
      if ← closes g (← `(tactic| native_decide)) then return true
  if simplify then
    if ← closes g (← `(tactic| simp_all)) then return true
  if ← closes g (← `(tactic| solve_by_elim)) then return true
  if Arithmetic.relevant target then
    if ← attempt "integer rules" (Arithmetic.solve g) then return true
  smt g

-- A simp rule can hide a relation that an arithmetic solver recognizes.
-- Restore the hypotheses as well as the target before trying again.
private def retryOriginal (g : MVarId) (original : Tactic.SavedState) : TacticM Bool := do
  original.restore true
  trace[some_auto] "retrying the original goal without simp_all"
  -- The evaluator can expose Int.NonNeg and Int.sub even when the
  -- original contract used ≤. Restore notation without user simp rules.
  if ← closes g (← `(tactic|
      (try simp only [integerAdd, integerSub, integerMul, nonnegative,
        boolIdentity, boolOr, unequal] at *)
      <;> first | omega | grind [→ List.Perm.length_eq])) then return true
  search g (simplify := false)

/-- Keep the normal reductions for explicit tactics. Automatic proofs
can also close the original goal. If both attempts fail, keep the
reduced obligations and their diagnostics for the proof author. -/
def solve (g : MVarId) (initial : TSyntax `tactic) : TacticM (List MVarId) := do
  unless ← searchEnabled do return ← evalTacticAt initial g
  let original ← Tactic.saveState
  let remaining ← tryCatchRuntimeEx (withoutRecover <| evalTacticAt initial g) fun ex => do
    if ← retryOriginal g original then return []
    throw ex
  let pending ← remaining.filterM fun goal => return !(← search goal (simplify := true))
  if pending.isEmpty || pending == [g] then return pending
  let reduced ← Tactic.saveState
  if ← retryOriginal g original then return []
  reduced.restore true
  return pending

end SomeLang.Proof.VCG
