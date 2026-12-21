import Examples.Contracts.Ascii.Scalar
import SomeLang.Bytes

/-!
Compare immutable byte slices of any representable length. Each iteration
uses the contract of the two calls to ASCII lowercase conversion.
-/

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

private theorem equal_iff (a b : List UInt8) :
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

-- Keep each lowercase operation abstract while checking the caller.
attribute [local cbv_opaque] AgreeBefore
attribute [scoped cbv_opaque] equalIgnoringCase toLower

def comparing (a b : List UInt8) : Plan Int :=
  Plan.range equalCase equalCase.loop0
    (fun _ => [.bytes a, .bytes b])
    (fun i => (i, a.length))
    (fun i => 0 ≤ i ∧ i ≤ a.length ∧ a.length = b.length ∧ AgreeBefore a b i.toNat)

theorem equalCase_correct (a b : List UInt8)
    (ha : IntTy.usize.inRange a.length) (hb : IntTy.usize.inRange b.length)
    (layouts : List Layout := equalCase.layouts) :
    Returns {equalCase with layouts} [.bytes a, .bytes b] (.bool (equalIgnoringCase a b)) := by
  -- Reusing the independent theorem checks both lower and its call to is_upper.
  mir_vcg (comparing a b) using [lower_correct]
  all_goals grind [equal_iff, AgreeBefore]

end SomeLang.Examples.Contracts.Ascii
