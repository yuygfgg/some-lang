import SomeLang
import Examples.Contracts.Algorithm.StableSort.RecordKey

some_lang assertions
open SomeLang SomeLang.Proof SomeLang.Std.Algorithm
open SomeLang.Examples.Contracts.Algorithm.StableSort

-- stable_key.lang:8:5
-- #stable assert data[0].key <= data[1].key &&
--         (a != b || (data[0].tag == 0 && data[1].tag == 1))
-- fn stable_key::order_tagged(a: u8, b: u8) -> void
-- Cover all legal schedules from stable_key::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt order_tagged.program order_tagged.program.body 0
theorem order_tagged.program.assertion_stable_proof : order_tagged.program.assertion_stable := by
  some_auto fuel 160 using [checkedSort recordKey 4096 true]

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``order_tagged.program.assertion_stable_proof | throwError "missing proof"
  unless proof.value.getUsedConstants.contains ``checkedSort do
    throwError "the proof did not use the supplied key"
