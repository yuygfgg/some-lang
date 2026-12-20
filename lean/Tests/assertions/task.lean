import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The child can finish before the parent parks or after it parks.
-- task.lang:2:5
-- proof_assert(join(spawn(|| true)))
-- fn joined() -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt joined joined.body 0
theorem joined.assertion0_proof : joined.assertion0 := by
  mir_assert fuel 128
