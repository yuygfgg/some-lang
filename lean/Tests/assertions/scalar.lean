import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- scalar.lang:3:5
-- proof_assert(value + 1 > value)
-- fn successor(value: u8) -> u8
-- Cover all admissible inputs to this function.
-- Prove AssertionHolds successor 0
theorem successor.assertion0_proof : successor.assertion0 := by
  some_auto
