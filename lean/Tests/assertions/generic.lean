import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- generic.lang:2:22
-- #predecessor assert index - 1 >= 0
-- fn checked(value: i64, index: i64) -> i64
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt checked.program.instance0 checked.program.instance0.body 0
theorem checked.program.instance0.assertion_predecessor_proof : checked.program.instance0.assertion_predecessor := by
  some_auto

-- generic.lang:2:22
-- #predecessor assert index - 1 >= 0
-- fn checked(value: bool, index: i64) -> bool
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt checked.program.instance1 checked.program.instance1.body 0
theorem checked.program.instance1.assertion_predecessor_proof : checked.program.instance1.assertion_predecessor := by
  some_auto

-- generic.lang:7:18
-- #ready assert ready
-- fn once(value: bool, ready: bool) -> bool
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt once.program once.program.body 0
theorem once.program.assertion_ready_proof : once.program.assertion_ready := by
  some_auto
