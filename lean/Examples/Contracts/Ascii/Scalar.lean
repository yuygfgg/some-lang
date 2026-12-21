import SomeLang.Compiler
import SomeLang.Proof

/-!
Verify the byte functions in `/ascii`. The proofs quantify over every byte,
including non-ASCII inputs.
-/

namespace SomeLang.Examples.Contracts.Ascii
open SomeLang.Proof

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

-- These scalar functions work with any layout table. The default uses
-- the standalone capture. The caller of each theorem can supply its own.
theorem isDigit_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isDigit.layouts) :
    Returns {isDigit with layouts} [.int .u8 x] (.bool (decide (48 ≤ x ∧ x ≤ 57))) := by mir_vcg

theorem isLower_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isLower.layouts) :
    Returns {isLower with layouts} [.int .u8 x] (.bool (decide (97 ≤ x ∧ x ≤ 122))) := by mir_vcg

theorem isUpper_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isUpper.layouts) :
    Returns {isUpper with layouts} [.int .u8 x] (.bool (decide (65 ≤ x ∧ x ≤ 90))) := by mir_vcg

theorem isAlpha_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isAlpha.layouts) :
    Returns {isAlpha with layouts} [.int .u8 x]
      (.bool (decide ((65 ≤ x ∧ x ≤ 90) ∨ (97 ≤ x ∧ x ≤ 122)))) := by mir_vcg

theorem isAlphanumeric_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isAlphanumeric.layouts) :
    Returns {isAlphanumeric with layouts} [.int .u8 x]
      (.bool (decide ((48 ≤ x ∧ x ≤ 57) ∨ (65 ≤ x ∧ x ≤ 90) ∨ (97 ≤ x ∧ x ≤ 122)))) := by
  mir_vcg

theorem isWhitespace_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isWhitespace.layouts) :
    Returns {isWhitespace with layouts} [.int .u8 x] (.bool (decide (x = 32 ∨ (9 ≤ x ∧ x ≤ 13)))) := by mir_vcg

theorem isHexDigit_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := isHexDigit.layouts) :
    Returns {isHexDigit with layouts} [.int .u8 x]
      (.bool (decide ((48 ≤ x ∧ x ≤ 57) ∨ (65 ≤ x ∧ x ≤ 70) ∨ (97 ≤ x ∧ x ≤ 102)))) := by
  mir_vcg

theorem lower_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := lower.layouts) :
    Returns {lower with layouts} [.int .u8 x] (.int .u8 (toLower x)) := by mir_vcg

theorem upper_correct (x : Int) (hx : IntTy.u8.inRange x)
    (layouts : List Layout := upper.layouts) :
    Returns {upper with layouts} [.int .u8 x] (.int .u8 (toUpper x)) := by mir_vcg

theorem lower_idempotent (x : Int) (hx : IntTy.u8.inRange x) :
    ∃ v, Returns lower [.int .u8 x] v ∧ Returns lower [v] v := by
  have fits : IntTy.u8.inRange (toLower x) := by grind [IntTy.inRange_u8, toLower]
  have idem : toLower (toLower x) = toLower x := by grind [toLower]
  exact ⟨_, lower_correct x hx, by simpa only [idem] using lower_correct (toLower x) fits⟩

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

theorem digitValue_correct (x : Int) (hx : IntTy.u8.inRange x) :
    Returns digitValue [.int .u8 x] (asOption (decodedDigit x)) := by
  mir_vcg using [isDigit_correct, isAlpha_correct, lower_correct]

end SomeLang.Examples.Contracts.Ascii
