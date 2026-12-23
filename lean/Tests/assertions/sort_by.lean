import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The SDK theorem lets the caller finish within the 64-step budget.
-- sort_by.lang:6:5
-- #ordered assert data[0] <= data[1]
-- fn sort_by::order_pair(a: u8, b: u8) -> void
-- Cover all legal schedules from sort_by::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt order_pair.program order_pair.program.body 0
theorem order_pair.program.assertion_ordered_proof : order_pair.program.assertion_ordered := by
  some_auto fuel 64

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``order_pair.program.assertion_ordered_proof | throwError "missing assertion"
  unless proof.value.getUsedConstants.contains `SomeLang.Std.Algorithm.sort_by_checked do
    throwError "the automatic proof did not use the SDK theorem"
