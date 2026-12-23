import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:3:5
-- #sum assert values[0] + values[1] == values[2]
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 0
theorem main.program.assertion_sum_proof : main.program.assertion_sum := by
  some_auto
