import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

theorem count.assertion0_proof : AssertionHolds count 0 := by
  refine AssertionHolds.ofInputs ?_
  intro n hn
  mir_assert (Plan.named count.loop0
    (fun i => [(count.locals.n, .int .i64 n), (count.locals.i, .int .i64 i)])
    (fun i => 0 ≤ i ∧ i ≤ max n 0))
