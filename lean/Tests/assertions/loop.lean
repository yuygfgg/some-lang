import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- loop.lang:4:9
-- proof_assert(0 <= i && i < n)
-- fn count(n: i64) -> i64
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt count count.body 0
theorem count.assertion0_proof : count.assertion0 := by
  some_auto
