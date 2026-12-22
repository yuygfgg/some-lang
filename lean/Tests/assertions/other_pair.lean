import SomeLang
import Examples.Contracts.Algorithm.CheckPair

some_lang assertions

open SomeLang SomeLang.Proof

-- other_pair.lang:6:5
-- local_assert(values[1] >= values[0])
-- fn other_pair::check_last(left: u8, right: u8) -> void
-- Start other_pair::check_last independently with all legal inputs and schedules.
-- Prove Runtime.AssertionHoldsAt check_last.independent check_last.independent.body 0
theorem check_last.independent.assertion0_proof : check_last.independent.assertion0 :=
  SomeLang.Examples.Contracts.Algorithm.last_at_least_first
