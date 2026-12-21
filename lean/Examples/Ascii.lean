import Examples.Contracts.Ascii.Scalar

/-! Compose two library contracts in a separately compiled caller. -/

namespace SomeLang.Examples.Ascii
open SomeLang.Proof SomeLang.Examples.Contracts.Ascii

-- ascii.lang:3:1
-- fn canonical(b: u8) -> u8
some_lang canonical from "ascii.lang" function "canonical"

theorem canonical_correct (x : Int) (hx : IntTy.u8.inRange x) :
    Returns canonical [.int .u8 x] (.int .u8 (toLower x)) := by
  mir_vcg using [upper_correct, lower_correct]

end SomeLang.Examples.Ascii
