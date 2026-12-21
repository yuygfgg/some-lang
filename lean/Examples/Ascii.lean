import Examples.Contracts.Ascii.Scalar

/-! Check both calls to the ASCII library in one runtime execution. -/

namespace SomeLang.Examples.Ascii
open SomeLang.Examples.Contracts.Ascii

-- ascii.lang:3:1
-- fn canonical(b: u8) -> u8
some_lang canonical from "ascii.lang" function "canonical"

theorem canonical_value (x : Int) : toLower (toUpper x) = toLower x := by
  grind [toUpper, toLower]

open Lean in
run_cmd do
  for n in [:256] do
    let result := execute canonical [.int .u8 n] 256
    unless result == .stopped (.returned (.int .u8 (toLower n))) do
      throwError "unexpected case conversion for byte {n}"

end SomeLang.Examples.Ascii
