import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The second resume continues from the suspended generator frame.
-- generator.lang:9:5
-- proof_assert(match (source.next()) {
--         Option::Some(flag) => flag,
--         Option::None => false,
--     })
-- fn resume() -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt resume resume.body 0
theorem resume.assertion0_proof : resume.assertion0 := by
  some_auto
