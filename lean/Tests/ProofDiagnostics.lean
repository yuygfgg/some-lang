import SomeLang

/-! Fail closed on unproved calls, partial evaluations and exhausted scans. -/

namespace ProofDiagnostics
open Lean Elab Tactic Meta
open SomeLang SomeLang.Proof

private def expectFailure (proof : TSyntax `tactic) (detail : String) : TacticM Unit := do
  let saved ← Tactic.saveState
  let attempt ← observing <| withoutRecover <| evalTactic proof
  saved.restore true
  let .error exception := attempt | throwError "accepted an invalid proof"
  let msg ← exception.toMessageData.toString
  unless msg.contains detail do throwError "expected {detail}, got {msg}"

private def wrapper (ops : List Op) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨.storageLive 0 :: .proofStart 0 :: ops, .ret⟩] }]

example : Runtime.AssertionHolds (wrapper [.proofAssert 0 (.constant (.bool true))]) 0 := by
  run_tac do expectFailure (← `(tactic| mir_assert fuel 2)) "2-step bound"
  some_auto

example : True := by
  run_tac do
    expectFailure (← `(tactic| have : Runtime.AssertionHolds
      (wrapper [.proofAssert 0 (.constant (.bool false))]) 0 := by some_auto)) "assertionFailed"
    expectFailure (← `(tactic| have : Runtime.AssertionHolds (wrapper []) 0 := by some_auto))
      "still pending"
    expectFailure (← `(tactic| have : Runtime.AssertionHolds (wrapper [.proofStart 0]) 0 := by
      some_auto)) "restarted"
  trivial

end ProofDiagnostics
