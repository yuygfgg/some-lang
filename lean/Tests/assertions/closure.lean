import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- closure.lang:4:9
-- proof_assert(n > 0)
-- fn closure0(slot0: &mut fn() -> i64) -> i64
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt closure0 closure0.body 0
theorem closure0.assertion0_proof : closure0.assertion0 := by
  some_auto

-- closure.lang:7:32
-- proof_assert(x >= 1)
-- fn closure1(slot0: &mut fn(i64) -> void, x: i64) -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt closure1 closure1.body 0
theorem closure1.assertion0_proof : closure1.assertion0 := by
  some_auto
