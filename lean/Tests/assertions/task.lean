import SomeLang

some_lang assertions

open SomeLang.Proof

-- The child can finish before the parent parks or after it parks.
theorem joined.assertion0_proof : joined.assertion0 := by
  mir_assert fuel 128
