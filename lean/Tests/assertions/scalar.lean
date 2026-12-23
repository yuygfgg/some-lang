import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- scalar.lang:3:5
-- #larger assert value + 1 > value
-- fn successor(value: u8) -> u8
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt successor.program successor.program.body 0
theorem successor.program.assertion_larger_proof : successor.program.assertion_larger := by
  some_auto
