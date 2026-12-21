import Examples.Contracts.Algorithm.StableSort.Pair

/-! Prove ordering for all byte keys and preserve the original tags
whenever the keys coincide. The assertion executes after the real call. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort
open SomeLang.Proof

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
@[some_contract] theorem pair_stable : Runtime.AssertionHoldsAt taggedPair 0 0 := by
  some_auto fuel 128

run_cmd Lean.Elab.Command.liftCoreM do
  let .thmInfo proof ← Lean.getConstInfo ``pair_stable | throwError "missing proof"
  unless proof.value.getUsedConstants.contains ``throughPair do
    throwError "the assertion did not use the precomputed stable sort proof"

end SomeLang.Examples.Contracts.Algorithm.StableSort
