import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

-- The caller fits in 64 instructions. The sort does not.
theorem order_pair.assertion0_proof : order_pair.assertion0 := by
  some_auto fuel 64

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``order_pair.assertion0_proof | throwError "missing assertion"
  unless proof.value.getUsedConstants.contains `SomeLang.Std.Algorithm.sort_by_checked do
    throwError "the automatic proof did not use the SDK theorem"
