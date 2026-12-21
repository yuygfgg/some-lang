import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-! Bytewise equality for all slices whose lengths fit in usize. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof

-- ../../../../std/bytes/bytes.lang:7:8
-- fn equal(a: &[u8], b: &[u8]) -> bool
some_lang equalBytes from "input.lang" function "bytes::equal"

-- Byte equality does not use any aggregate layout. Its contract also
-- covers the larger table in the caller, which includes Option.
def sameBytes (xs ys : List UInt8) : Bool := decide (xs = ys)

def SameBefore (xs ys : List UInt8) (n : Nat) : Prop :=
  ∀ i, i < n → byteAt xs i = byteAt ys i

private theorem same_iff (xs ys : List UInt8) :
    sameBytes xs ys = true ↔ xs.length = ys.length ∧ SameBefore xs ys xs.length := by
  simp only [sameBytes, decide_eq_true_eq, List.ext_getElem_iff]
  constructor
  · rintro ⟨len, eq⟩
    refine ⟨len, fun i hx => ?_⟩
    have hy : i < ys.length := len ▸ hx
    simp [byteAt, hx, hy, eq i hx hy]
  · rintro ⟨len, eq⟩
    exact ⟨len, fun i hx hy =>
      by simpa [byteAt, hx, hy, Int.ofNat_inj, UInt8.toNat_inj] using eq i hx⟩

attribute [local cbv_opaque] SameBefore
attribute [scoped cbv_opaque] sameBytes

def comparePlan (xs ys : List UInt8) : Plan Int :=
  Plan.range equalBytes equalBytes.loop0
    (fun _ => [.bytes xs, .bytes ys])
    (fun i => (i, xs.length))
    (fun i => 0 ≤ i ∧ i ≤ xs.length ∧ xs.length = ys.length ∧ SameBefore xs ys i.toNat)

theorem equalBytes_correct (xs ys : List UInt8) (hx : IntTy.usize.inRange xs.length)
    (hy : IntTy.usize.inRange ys.length) (layouts : List Layout := equalBytes.layouts) :
    Returns {equalBytes with layouts}
      [.bytes xs, .bytes ys] (.bool (sameBytes xs ys)) := by
  mir_vcg (comparePlan xs ys)
  all_goals grind [same_iff, SameBefore]

end SomeLang.Examples.Contracts.Bytes
