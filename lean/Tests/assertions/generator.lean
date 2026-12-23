import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The second resume continues from the suspended generator frame.
-- generator.lang:9:5
-- #second assert match (source.next()) {
--         Option::Some(flag) => flag,
--         Option::None => false,
--     }
-- fn resume() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt resume.program resume.program.body 0
theorem resume.program.assertion_second_proof : resume.program.assertion_second := by
  some_auto
