import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- effects.lang:8:5
-- proof_assert(bump(&mut n) || bump(&mut n))
-- fn changed() -> i64
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt changed changed.body 0
theorem changed.assertion0_proof : changed.assertion0 := by
  some_auto

-- effects.lang:9:5
-- proof_assert(n == 1)
-- fn changed() -> i64
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt changed changed.body 1
theorem changed.assertion1_proof : changed.assertion1 := by
  some_auto
