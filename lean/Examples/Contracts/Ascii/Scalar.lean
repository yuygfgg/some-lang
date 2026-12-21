import SomeLang.Compiler
import SomeLang.Proof

/-!
Prove scalar contracts over all bytes. Check each public function
against its specification on the complete byte domain.
-/

namespace SomeLang.Examples.Contracts.Ascii
open Lean SomeLang.Proof

-- ../../../../std/ascii/ascii.lang:1:8
-- fn is_digit(b: u8) -> bool
some_lang isDigit from "input.lang" function "ascii::is_digit"

-- ../../../../std/ascii/ascii.lang:2:8
-- fn is_lower(b: u8) -> bool
some_lang isLower from "input.lang" function "ascii::is_lower"

-- ../../../../std/ascii/ascii.lang:3:8
-- fn is_upper(b: u8) -> bool
some_lang isUpper from "input.lang" function "ascii::is_upper"

-- ../../../../std/ascii/ascii.lang:4:8
-- fn is_alpha(b: u8) -> bool
some_lang isAlpha from "input.lang" function "ascii::is_alpha"

-- ../../../../std/ascii/ascii.lang:5:8
-- fn is_alphanumeric(b: u8) -> bool
some_lang isAlphanumeric from "input.lang" function "ascii::is_alphanumeric"

-- ../../../../std/ascii/ascii.lang:6:8
-- fn is_whitespace(b: u8) -> bool
some_lang isWhitespace from "input.lang" function "ascii::is_whitespace"

-- ../../../../std/ascii/ascii.lang:7:8
-- fn is_hex_digit(b: u8) -> bool
some_lang isHexDigit from "input.lang" function "ascii::is_hex_digit"

-- ../../../../std/ascii/ascii.lang:10:8
-- fn lower(b: u8) -> u8
some_lang lower from "input.lang" function "ascii::lower"

-- ../../../../std/ascii/ascii.lang:11:8
-- fn upper(b: u8) -> u8
some_lang upper from "input.lang" function "ascii::upper"

-- ../../../../std/ascii/ascii.lang:21:8
-- fn digit_value(b: u8) -> Option<u8>
some_lang digitValue from "input.lang" function "ascii::digit_value"

def toLower (x : Int) : Int := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x

def toUpper (x : Int) : Int := if 97 ≤ x ∧ x ≤ 122 then x - 32 else x

def decodedDigit (x : Int) : Option Int :=
  if 48 ≤ x ∧ x ≤ 57 then some (x - 48)
  else if 65 ≤ x ∧ x ≤ 90 then some (x - 65 + 10)
  else if 97 ≤ x ∧ x ≤ 122 then some (x - 97 + 10)
  else none

/-- Use the return layout and nominal tags resolved by the compiler. -/
def asOption : Option Int → Value
  | some x => .aggregate digitValue.resultLayout (some digitValue.tags.Option.Some)
      (.present (.int .u8 x) .nil)
  | none => .aggregate digitValue.resultLayout (some digitValue.tags.Option.None) .nil

theorem isDigit_correct (x : Int) (hx : IntTy.u8.inRange x) :
    Returns isDigit [.int .u8 x] (.bool (decide (48 ≤ x ∧ x ≤ 57))) := by
  mir_vcg

@[some_contract] theorem lower_correct (x : Int) (hx : IntTy.u8.inRange x) :
    Returns lower [.int .u8 x] (.int .u8 (toLower x)) := by
  unfold toLower
  mir_vcg

theorem lower_idempotent (x : Int) (hx : IntTy.u8.inRange x) :
    ∃ v, Returns lower [.int .u8 x] v ∧ Returns lower [v] v := by
  have fits : IntTy.u8.inRange (toLower x) := by grind [IntTy.inRange_u8, toLower]
  have idem : toLower (toLower x) = toLower x := by grind [toLower]
  exact ⟨_, lower_correct x hx, by simpa only [idem] using lower_correct (toLower x) fits⟩

run_cmd do
  for n in [:256] do
    let x := Int.ofNat n
    let digit := decide (48 ≤ x ∧ x ≤ 57)
    let upperCase := decide (65 ≤ x ∧ x ≤ 90)
    let lowerCase := decide (97 ≤ x ∧ x ≤ 122)
    let alpha := upperCase || lowerCase
    let hex := digit || decide (65 ≤ x ∧ x ≤ 70) || decide (97 ≤ x ∧ x ≤ 102)
    let specs : List (Program × Value) := [
      (isDigit, .bool digit), (isUpper, .bool upperCase), (isLower, .bool lowerCase),
      (isAlpha, .bool alpha), (isAlphanumeric, .bool (alpha || digit)),
      (isWhitespace, .bool (decide (x = 32 ∨ 9 ≤ x ∧ x ≤ 13))),
      (isHexDigit, .bool hex), (lower, .int .u8 (toLower x)), (upper, .int .u8 (toUpper x)),
      (digitValue, asOption (decodedDigit x))]
    for (p, expected) in specs do
      let result := execute p [.int .u8 x] 512
      unless result == .stopped (.returned expected) do
        throwError "byte {n}: expected {repr expected}, got {repr result}"

end SomeLang.Examples.Contracts.Ascii
