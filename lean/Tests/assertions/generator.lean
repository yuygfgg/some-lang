import SomeLang

some_lang assertions

open SomeLang.Proof

-- The second resume continues from the suspended generator frame.
theorem resume.assertion0_proof : resume.assertion0 := by
  mir_assert
