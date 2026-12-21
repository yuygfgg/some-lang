import SomeLang.Compiler
import SomeLang.Proof.Result
import SomeLang.Bytes

/-! A length check and a left-to-right comparison characterize bytewise equality. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof

-- ../../../../std/bytes/bytes.lang:7:8
-- fn equal(a: &[u8], b: &[u8]) -> bool
some_lang equalBytes from "input.lang" function "bytes::equal"

def sameBytes (xs ys : List UInt8) : Bool := decide (xs = ys)

def SameBefore (xs ys : List UInt8) (n : Nat) : Prop :=
  ∀ i, i < n → byteAt xs i = byteAt ys i

theorem same_iff (xs ys : List UInt8) :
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

def equalFrom (xs ys : List UInt8) (i : Nat) : Bool :=
  if i < xs.length then
    if byteAt xs i = byteAt ys i then equalFrom xs ys (i + 1) else false
  else true
termination_by xs.length - i

theorem equalFrom_correct {xs ys : List UInt8} {i : Nat} (len : xs.length = ys.length)
    (before : SameBefore xs ys i) : equalFrom xs ys i = sameBytes xs ys := by
  rw [equalFrom]
  split
  · split
    · apply equalFrom_correct len
      intro j less
      by_cases same : j = i
      · rwa [same]
      · exact before _ (by omega)
    · apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro equal
      have := (same_iff xs ys).mp equal
      exact (by assumption : byteAt xs i ≠ byteAt ys i) (this.2 i (by omega))
  · exact ((same_iff xs ys).mpr ⟨len, fun _ h => before _ (by omega)⟩).symm
termination_by xs.length - i
decreasing_by omega

def equalScan (xs ys : List UInt8) : Bool :=
  if xs.length = ys.length then equalFrom xs ys 0 else false

theorem equalScan_correct (xs ys : List UInt8) : equalScan xs ys = sameBytes xs ys := by
  unfold equalScan
  split
  · exact equalFrom_correct (by assumption) (by simp [SameBefore])
  · rename_i ne
    exact (Bool.eq_false_iff.mpr (fun eq => ne ((same_iff xs ys).mp eq).1)).symm

def checkedEqual (xs ys : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute equalBytes [.bytes xs, .bytes ys] fuel).observe =
    .stopped (.returned (.bool (equalScan xs ys))))

theorem equalBytes_correct (xs ys : List UInt8) (fuel : Nat) (ok : checkedEqual xs ys fuel = true) :
    Returns equalBytes [.bytes xs, .bytes ys] (.bool (sameBytes xs ys)) := by
  unfold checkedEqual at ok
  rw [equalScan_correct] at ok
  exact ⟨fuel, of_decide_eq_true ok⟩

end SomeLang.Examples.Contracts.Bytes
