import SomeLang
import Examples.Contracts.Algorithm.CheckPair

some_lang assertions

open SomeLang SomeLang.Proof

-- other_pair.lang:6:5
-- #ordered assert values[1] >= values[0]
-- fn other_pair::check_last(left: u8, right: u8) -> void
-- Start other_pair::check_last independently with all fresh inputs and legal schedules.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt check_last.independent check_last.independent.body 0
theorem check_last.independent.assertion_ordered_proof : check_last.independent.assertion_ordered :=
  SomeLang.Examples.Contracts.Algorithm.last_at_least_first
