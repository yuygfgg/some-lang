import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The calling program owns the atomic. The exchange returns its old value.
-- atomic.lang:2:5
-- proof_assert(atomic_exchange(flag, false))
-- fn exchange(flag: &Atomic<bool>) -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt exchange exchange.body 0
theorem exchange.assertion0_proof : exchange.assertion0 := by
  some_auto
