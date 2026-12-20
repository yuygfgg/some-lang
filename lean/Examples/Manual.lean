import SomeLang.Compiler
import SomeLang.Proof.Contract

/-!
Prove the behavior of one generic call directly from the runner.
The checked body has 7 steps before the callee, 9 in the callee and
4 in the continuation.
-/

namespace SomeLang.Examples.Manual

-- manual.lang:3:1
-- fn keep(x: i64) -> i64
some_lang keep from "manual.lang" function "keep"

theorem keep_correct (n : Int) (fits : IntTy.i64.inRange n) :
    Proof.Returns keep [.int .i64 n] (.int .i64 n) := by
  refine Proof.Start.intro (body := _) (frame := _) (by rfl) (by rfl) ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using
      (show (Value.int .i64 n).valid from fits)
  · refine ⟨20, .returned (.int .i64 n), ?_, rfl⟩
    cbv

end SomeLang.Examples.Manual
