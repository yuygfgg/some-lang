import SomeLang
import Examples.Contracts.Algorithm.StableSort.RecordKey

some_lang assertions
open SomeLang SomeLang.Proof SomeLang.Std.Algorithm
open SomeLang.Examples.Contracts.Algorithm.StableSort

theorem order_tagged.assertion0_proof : order_tagged.assertion0 := by
  some_auto fuel 160 using [checkedSort recordKey 4096 true]

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``order_tagged.assertion0_proof | throwError "missing proof"
  unless proof.value.getUsedConstants.contains ``checkedSort do
    throwError "the proof did not use the supplied key"
