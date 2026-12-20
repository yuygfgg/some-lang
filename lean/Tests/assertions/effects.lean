import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- effects.lang:8:5
-- proof_assert(bump(&mut n) || bump(&mut n))
-- fn changed() -> i64
-- Cover all admissible inputs to this function.
-- Prove AssertionHolds changed 0
theorem changed.assertion0_proof : changed.assertion0 := by
  some_auto

-- effects.lang:9:5
-- proof_assert(n == 1)
-- fn changed() -> i64
-- Cover all admissible inputs to this function.
-- Prove AssertionHolds changed 1
theorem changed.assertion1_proof : changed.assertion1 := by
  some_auto
