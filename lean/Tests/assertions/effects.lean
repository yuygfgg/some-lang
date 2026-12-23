import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- effects.lang:8:5
-- #bumped assert bump(&mut n) || bump(&mut n)
-- fn changed() -> i64
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt changed.program changed.program.body 0
theorem changed.program.assertion_bumped_proof : changed.program.assertion_bumped := by
  some_auto

-- effects.lang:9:5
-- #once assert n == 1
-- fn changed() -> i64
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt changed.program changed.program.body 1
theorem changed.program.assertion_once_proof : changed.program.assertion_once := by
  some_auto
