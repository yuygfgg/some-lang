import SomeLang
import Examples.Count

some_lang assertions

open SomeLang SomeLang.Proof

-- loop.lang:11:5
-- proof_assert(count(-1) == 0 && count(4) == 4)
-- fn main() -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt main main.body 0
theorem main.assertion0_proof : main.assertion0 := by
  some_auto

-- loop.lang:4:9
-- local_assert(0 <= i && i < n)
-- fn count(n: i64) -> i64
-- Start count independently with all legal inputs and schedules.
-- Prove Runtime.AssertionHoldsAt count.independent count.independent.body 0
theorem count.independent.assertion0_proof : count.independent.assertion0 :=
  SomeLang.Examples.Count.Marked.all_inputs
