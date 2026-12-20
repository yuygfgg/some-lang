import Examples.Arrays
import Examples.Closures
import Examples.Count

/-! Exercise actual compiler captures without pinning line numbers or entire messages. -/

namespace ProofDiagnostics

open Lean Elab Tactic Meta
open SomeLang SomeLang.Proof SomeLang.Examples.Arrays SomeLang.Examples.Count

-- The compiler must discover the closure targets in tag order. The
-- renaming also checks the direct call inside the named-function adapter.
open SomeLang.Examples.Closures in
example : Renaming adjusted adjusted (Transport.callOrder adjusted) := by
  constructor <;> rfl

private def checkResidual (claim : TSyntax `term) (proof : TSyntax `tactic)
    (details : List String) : TacticM Unit := withoutModifyingState do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← Term.elabType claim)
  let remaining ← withoutRecover (evalTacticAt proof goal.mvarId!)
  let tags ← remaining.mapM fun g => return (← g.getTag).toString
  unless tags.any (fun tag => details.all fun part => tag.contains part) do
    throwError "expected an open goal with {details}, got {tags}"

private def checkFailure (proof : TSyntax `tactic) (details : List String) : TacticM Unit := do
  let saved ← Tactic.saveState
  let attempt ← observing <| withoutRecover <| evalTactic proof
  saved.restore true
  let .error exception := attempt | throwError "accepted invalid cutpoints"
  let msg ← exception.toMessageData.toString
  unless details.all (fun part => msg.contains part) do
    throwError "expected a coverage error with {details}, got {msg}"

-- The outer loop alone cannot certify the inner cycle.
example (n : Int) (hn : IntTy.i64.inRange n) :
    Returns nested [.int .i64 n] (.int .i64 (max n 0)) := by
  run_tac do
    checkFailure (← `(tactic|
      mir_vcg (Plan.loop nested.loop0 (fun _ : Unit => []) (fun _ => True))))
      ["cover every cycle", "block", "count.lang:"]
    checkFailure (← `(tactic|
      mir_vcg (Plan.loop 999 (fun _ : Unit => []) (fun _ => True))))
      ["cutpoint block 999", "outside"]
  exact nested_correct n hn

-- Each failed check must leave an obligation with the source location.
example : True := by
  run_tac do
    checkResidual (← `(term| Returns count [.int .i64 40] (.int .i64 40)))
      (← `(tactic| mir_vcg)) ["segment bound", "count.lang:"]
    checkResidual (← `(term| Safe count [.int .i64 0] (fun _ => True)))
      (← `(tactic| mir_vcg (Plan.named count.loop0
        (fun _ : Unit => [(count.locals.n, .int .i64 0)]) (fun _ => True))))
      ["reconstruct the cutpoint state", "count.lang:"]
    checkResidual (← `(term| Safe count [.int .i64 0] (fun _ => True)))
      (← `(tactic| mir_vcg (Plan.named count.loop0 (fun _ : Unit =>
        [(count.locals.n, .int .i64 0), (count.locals.i, .int .i64 0),
         (count.locals.i, .int .i64 0)]) (fun _ => True))))
      ["invalid cutpoint bindings", "count.lang:"]
    checkResidual (← `(term| Returns incrementFirst [.int .i64 3, .int .i64 7] (updatedPair 4 7)))
      (← `(tactic| mir_vcg using [increment_correct])) ["arrays.lang:"]
    checkResidual (← `(term| Returns incrementFirst [.int .i64 9223372036854775807, .int .i64 7]
        (updatedPair 9223372036854775807 7)))
      (← `(tactic| mir_vcg using [increment_correct])) ["call precondition", "arrays.lang:"]
    checkResidual (← `(term| Returns incrementFirst [.int .i64 9223372036854775807, .int .i64 7]
        (updatedPair 9223372036854775807 7)))
      (← `(tactic| mir_vcg using [increment_overflow])) ["arithmeticOverflow", "arrays.lang:"]
  trivial

end ProofDiagnostics
