import SomeLang

some_lang assertions

open SomeLang.Proof

-- The calling program owns the atomic. The exchange returns its old value.
theorem exchange.assertion0_proof : exchange.assertion0 := by
  mir_assert
