import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-! The standard byte comparison agrees with lexicographic list order. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof

-- ../../../../std/bytes/bytes.lang:15:8
-- fn compare(a: &[u8], b: &[u8]) -> i32
some_lang compareBytes from "input.lang" function "bytes::compare"

/-- Encode the three comparison results as signed integers. -/
def orderCode : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

def lexOrder (xs ys : List UInt8) : Int := orderCode (compare xs ys)

/-- Removing a common prefix leaves the order unchanged. -/
def SuffixOrder (xs ys : List UInt8) (i : Nat) : Prop :=
  compare xs ys = compare (xs.drop i) (ys.drop i)

attribute [local cbv_opaque] lexOrder SuffixOrder

def comparing (xs ys : List UInt8) : Plan (Int × Int) :=
  Plan.range compareBytes compareBytes.loop0
    (fun x => [.bytes xs, .bytes ys, .int .usize x.2])
    id
    (fun x => 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 = min (xs.length : Int) ys.length ∧
      SuffixOrder xs ys x.1.toNat)

private theorem suffixStep {xs ys : List UInt8} {i : Nat} (ord : SuffixOrder xs ys i)
    (hx : i < xs.length) (hy : i < ys.length) :
    compare xs ys = (if byteAt xs i < byteAt ys i then .lt
      else if byteAt xs i = byteAt ys i then .eq else .gt : Ordering).then
        (compare (xs.drop (i + 1)) (ys.drop (i + 1))) := by
  unfold SuffixOrder at ord
  rw [ord, List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, List.compare_cons_cons]
  change (compareOfLessAndEq _ _).then _ = _
  simp [compareOfLessAndEq, byteAt, hx, hy, UInt8.lt_iff_toNat_lt, Int.ofNat_inj, UInt8.toNat_inj]

/-- Return -1, 0, or 1 according to Lean’s comparison of the byte lists. -/
theorem compareBytes_correct (xs ys : List UInt8) (hx : IntTy.usize.inRange xs.length)
    (hy : IntTy.usize.inRange ys.length) (layouts : List Layout := compareBytes.layouts) :
    Returns {compareBytes with layouts} [.bytes xs, .bytes ys]
      (.int .i32 (lexOrder xs ys)) := by
  mir_vcg (comparing xs ys) with cursor
  · exact ⟨(Int.min_eq_left (Int.ofNat_le.mpr (by omega))).symm, by simp [SuffixOrder]⟩
  · exact ⟨(Int.min_eq_right (Int.ofNat_le.mpr (by omega))).symm, by simp [SuffixOrder]⟩
  all_goals
    rcases cursor with ⟨i, n⟩
    simp only at *
    have ord : SuffixOrder xs ys i.toNat := by grind
  -- A mismatched pair decides the order. Equal bytes advance the cursor.
  · rw [lexOrder, suffixStep ord (by omega) (by omega), ite_eq_left (by assumption)]
    rfl
  · rw [lexOrder, suffixStep ord (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl
  · refine ⟨by omega, ?_⟩
    rw [SuffixOrder, suffixStep ord (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (i + 1).toNat = i.toNat + 1 by omega]
    rfl
  -- At least one suffix is empty. Compare the lengths.
  all_goals
    unfold SuffixOrder at ord
    rw [lexOrder, ord]
  · rw [List.drop_eq_nil_of_le (as := xs) (by omega),
      List.drop_eq_getElem_cons (l := ys) (by omega)]
    rfl
  · rw [List.drop_eq_nil_of_le (as := ys) (by omega),
      List.drop_eq_getElem_cons (l := xs) (by omega)]
    rfl
  · rw [List.drop_eq_nil_of_le (as := xs) (by omega), List.drop_eq_nil_of_le (as := ys) (by omega)]
    rfl

end SomeLang.Examples.Contracts.Bytes
