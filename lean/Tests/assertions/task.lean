import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The child can finish before the parent parks or after it parks.
-- task.lang:2:5
-- #completed assert join(spawn(|| true))
-- fn joined() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt joined.program joined.program.body 0
theorem joined.program.assertion_completed_proof : joined.program.assertion_completed := by
  mir_assert fuel 128
