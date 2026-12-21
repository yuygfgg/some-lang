import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- scalar.lang:3:5
-- proof_assert(value + 1 > value)
-- fn successor(value: u8) -> u8
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt successor successor.body 0
theorem successor.assertion0_proof : successor.assertion0 := by
  some_auto
