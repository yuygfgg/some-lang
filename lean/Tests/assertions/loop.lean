import SomeLang
import Examples.Count

some_lang assertions

open SomeLang SomeLang.Proof

-- loop.lang:11:5
-- #counts assert count(-1) == 0 && count(4) == 4
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 0
theorem main.program.assertion_counts_proof : main.program.assertion_counts := by
  some_auto

-- loop.lang:4:9
-- #in_range assert 0 <= i && i < n
-- fn count(n: i64) -> i64
-- Start count independently with all fresh inputs and legal schedules.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt count.independent count.independent.body 0
theorem count.independent.assertion_in_range_proof : count.independent.assertion_in_range :=
  SomeLang.Examples.Count.Marked.all_inputs
