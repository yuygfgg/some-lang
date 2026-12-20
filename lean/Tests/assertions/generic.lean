import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- generic.lang:2:22
-- proof_assert(index - 1 >= 0)
-- fn checked(value: bool, index: i64) -> bool
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt checked.instance0 checked.instance0.body 0
theorem checked.instance0.assertion0_proof : checked.instance0.assertion0 := by
  some_auto

-- generic.lang:2:22
-- proof_assert(index - 1 >= 0)
-- fn checked(value: i64, index: i64) -> i64
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt checked.instance1 checked.instance1.body 0
theorem checked.instance1.assertion0_proof : checked.instance1.assertion0 := by
  some_auto

-- generic.lang:7:18
-- proof_assert(ready)
-- fn once(value: bool, ready: bool) -> bool
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt once once.body 0
theorem once.assertion0_proof : once.assertion0 := by
  some_auto
