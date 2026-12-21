import Examples.Contracts.Algorithm.Pair

/-! A complete sort_by call with arbitrary byte keys and caller suffix. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort
open SomeLang.Runtime SomeLang.Runtime.Assertion Proof Pair

some_lang anyPair from "../../../../Tests/assertions/sort_by.lang" function "order_pair"

private def exampleCall : Fixture :=
  ⟨anyPair, anyPair.locals.data, anyPair.functions.sort_by⟩

set_option maxHeartbeats 3000000

def pairFrames : Frames where
  toFixture := exampleCall
  start := mir_checkpoint anyPair (exampleCall.sample 0 0)
  increasing := mir_checkpoint anyPair (exampleCall.returned 0 1)
  decreasing := mir_checkpoint anyPair (exampleCall.returned 1 0)

theorem pairFrames_valid : pairFrames.Valid := by
  constructor
  · intro r; rfl
  · intro r w a b site ha hb
    mir_step
  · apply Frames.allContexts
    unfold Frames.Runs
    apply Call.ofCheck (fuel := 4096)
    split <;> mir_step

@[some_contract "algorithm::sort_by"] theorem throughPair (p : Program) (site : Nat) (w : FFI.World)
    (linked : p = pairFrames.link (suffix p)) (present : existsStart p 0 site = true)
    (reverse : ∀ a b : Int, IntTy.u8.inRange a → IntTy.u8.inRange b → b < a →
      Continuation 0 site [] (pairFrames.swap (suffix p) w a b))
    (forward : ∀ a b : Int, IntTy.u8.inRange a → IntTy.u8.inRange b → ¬ b < a →
      Continuation 0 site [] (pairFrames.stay (suffix p) w a b)) :
    AssertionHoldsAt p 0 site w :=
  pairFrames_valid.resume p site w linked present reverse forward

end SomeLang.Examples.Contracts.Algorithm.Sort
