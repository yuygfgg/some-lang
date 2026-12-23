import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The SDK theorem lets the caller finish within the 64-step budget.
-- stable_sort_by.lang:6:5
-- #ordered assert data[0] == 2 && data[1] == 9
-- fn stable_sort_by::main() -> void
-- Cover all legal schedules from stable_sort_by::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 0
theorem main.program.assertion_ordered_proof : main.program.assertion_ordered := by
  some_auto fuel 64

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``main.program.assertion_ordered_proof | throwError "missing assertion"
  unless proof.value.getUsedConstants.contains `SomeLang.Std.Algorithm.stable_sort_by_checked do
    throwError "the automatic proof did not use the SDK theorem"
