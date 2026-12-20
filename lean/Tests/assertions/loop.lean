import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- loop.lang:4:9
-- proof_assert(0 <= i && i < n)
-- fn count(n: i64) -> i64
-- Cover all admissible inputs to this function.
-- Prove AssertionHolds count 0
-- count.loop0 at line 3, column 12
-- count.locals.n : i64 (slot 0)
-- count.locals.i : i64 (slot 3)
theorem count.assertion0_proof : count.assertion0 := by
  some_auto
