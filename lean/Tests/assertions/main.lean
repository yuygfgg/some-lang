import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:3:5
-- proof_assert(values[0] + values[1] == values[2])
-- fn main() -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt main main.body 0
theorem main.assertion0_proof : main.assertion0 := by
  some_auto
