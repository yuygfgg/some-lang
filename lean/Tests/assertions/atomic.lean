import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- The calling program owns the atomic. The exchange returns its old value.
-- atomic.lang:2:5
-- #was_set assert atomic_exchange(flag, false)
-- fn exchange(flag: &Atomic<bool>) -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt exchange.program exchange.program.body 0
theorem exchange.program.assertion_was_set_proof : exchange.program.assertion_was_set := by
  some_auto
