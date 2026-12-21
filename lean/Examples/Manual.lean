import SomeLang.Compiler
import SomeLang.Proof

/-! Apply a checked entry theorem to a second proof of the same entry. -/

namespace SomeLang.Examples.Manual

-- manual.lang:3:1
-- fn keep(x: i64) -> i64
some_lang keep from "manual.lang" function "keep"

@[some_contract] theorem keep_correct (n : Int) (fits : IntTy.i64.inRange n) :
    Proof.Returns keep [.int .i64 n] (.int .i64 n) := by
  mir_vcg

-- A zero step bound cannot execute this program. The registered
-- theorem discharges the goal from the range premise.
theorem keep_positive (n : Int) (pos : 0 < n) (hi : n < 42) :
    Proof.Returns keep [.int .i64 n] (.int .i64 n) := by
  have valid : IntTy.i64.inRange n := by simp; omega
  some_auto fuel 0

end SomeLang.Examples.Manual
