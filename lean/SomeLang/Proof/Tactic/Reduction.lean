import Lean
import SomeLang.Numeric.Lemmas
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

-- The explicit MIR tactics expose intermediate goals to handwritten
-- proofs. Only an automatic invocation should consume those goals.
private def searchKey := `someLang.proof.search

def searchEnabled : CoreM Bool := do
  return (← getOptions).getBool searchKey

def withSearch {α} (action : TacticM α) : TacticM α :=
  withOptions (·.setBool searchKey true) action

initialize registerTraceClass `some_auto

-- A partial simplification is not a success. Roll back the entire
-- attempt, including any auxiliary declarations and solver messages.
private def closes (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (do
    let [] ← Crush.withReplayHeartbeats <| withoutRecover <| evalTacticAt tac g | failure
    trace[some_auto] "{tac} closed the goal"
    return true) fun e => do
      saved.restore
      trace[some_auto] "{tac} declined: {e.toMessageData}"
      return false

-- Strict guards give the exact largest possible product. Give Crush
-- a checked bound it can instantiate when replaying an overflow check.
private theorem productBounds {x y m n : Int}
    (hx : 0 < x) (hy : 0 < y) (mx : x < m) (ny : y < n) :
    0 < x * y ∧ x * y ≤ (m - 1) * (n - 1) :=
  ⟨Int.mul_pos hx hy, Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)⟩

private def hasProduct (type : Expr) : Bool :=
  (type.find? fun e => e.isAppOf ``Int.mul ||
    (e.isAppOfArity ``HMul.hMul 6 && e.getAppArgs[0]!.isConstOf ``Int)).isSome

private def search (g : MVarId) (simplify : Bool) : TacticM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  unless ← isProp target do return false
  if !target.hasFVar && !target.hasMVar then
    if ← closes g (← `(tactic| decide +kernel)) then return true
  if simplify then
    if ← closes g (← `(tactic| simp_all)) then return true
  if ← closes g (← `(tactic| solve_by_elim)) then return true
  -- The default Crush policy can admit a solver answer as an axiom.
  -- No ambient option may enable that fallback or native evaluation.
  withOptions (fun opts => opts
    |>.set `crush.trust Crush.TrustMode.reconstruct
    |>.setBool `crush.reconstruct.trustBvDecide false
    |>.setBool `crush.reconstruct.trustNativeDecide false) do
    let solver ← if hasProduct target || (← getLCtx).any (fun h => hasProduct h.type) then
        `(tactic| crush [Int.mul_pos, productBounds])
      else `(tactic| crush)
    if ← closes g solver then return true
    let backend := (Crush.Config.ofOptions (← getOptions)).backend
    if let some exe := Crush.Solver.backendExe backend then
      unless ← Crush.Solver.backendAvailable backend do
        appendTagSuffix g (.mkSimple s!"crush could not find {exe} on PATH")
    return false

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
