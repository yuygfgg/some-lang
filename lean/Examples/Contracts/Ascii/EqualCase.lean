import Examples.Contracts.Ascii.Scalar
import SomeLang.Bytes

/-! Normalize byte slices before comparing them. -/

namespace SomeLang.Examples.Contracts.Ascii

open SomeLang.Proof

-- ../../../../std/ascii/ascii.lang:13:8
-- fn equal_ignore_case(a: &[u8], b: &[u8]) -> bool
some_lang equalCase from "input.lang" function "ascii::equal_ignore_case"

def normalized (a : List UInt8) : List Int :=
  a.map (fun byte => toLower byte.toNat)

def equalIgnoringCase (a b : List UInt8) : Bool :=
  decide (normalized a = normalized b)

def AgreeBefore (a b : List UInt8) (n : Nat) : Prop :=
  ∀ i, i < n → toLower (byteAt a i) = toLower (byteAt b i)

theorem equal_iff (a b : List UInt8) :
    equalIgnoringCase a b = true ↔ a.length = b.length ∧ AgreeBefore a b a.length := by
  simp only [equalIgnoringCase, decide_eq_true_eq, normalized, List.ext_getElem_iff,
    List.length_map, List.getElem_map]
  constructor
  · rintro ⟨len, same⟩
    refine ⟨len, fun i ha => ?_⟩
    have hb : i < b.length := len ▸ ha
    simpa [byteAt, ha, hb] using same i ha hb
  · rintro ⟨len, same⟩
    exact ⟨len, fun i ha hb => by simpa [byteAt, ha, hb] using same i ha⟩

theorem mixed_case :
    Returns equalCase [.bytes [65], .bytes [97]] (.bool true) := by
  exact ⟨256, by decide +kernel⟩

end SomeLang.Examples.Contracts.Ascii
