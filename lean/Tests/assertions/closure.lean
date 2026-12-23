import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- closure.lang:4:9
-- #incremented assert n > 0
-- fn closure0(slot0: &mut fn() -> i64) -> i64
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program.instance0 main.program.instance0.body 0
theorem main.program.instance0.assertion_incremented_proof : main.program.instance0.assertion_incremented := by
  some_auto

-- closure.lang:7:32
-- #positive assert x >= 1
-- fn closure1(slot0: &mut fn(i64) -> void, x: i64) -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program.instance1 main.program.instance1.body 0
theorem main.program.instance1.assertion_positive_proof : main.program.instance1.assertion_positive := by
  some_auto
