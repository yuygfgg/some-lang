import SomeLang.Compiler
import SomeLang.Proof.Result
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

private theorem suffixStep {xs ys : List UInt8} {i : Nat} (ord : SuffixOrder xs ys i)
    (hx : i < xs.length) (hy : i < ys.length) :
    compare xs ys = (if byteAt xs i < byteAt ys i then .lt
      else if byteAt xs i = byteAt ys i then .eq else .gt : Ordering).then
        (compare (xs.drop (i + 1)) (ys.drop (i + 1))) := by
  unfold SuffixOrder at ord
  rw [ord, List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, List.compare_cons_cons]
  change (compareOfLessAndEq _ _).then _ = _
  simp [compareOfLessAndEq, byteAt, hx, hy, UInt8.lt_iff_toNat_lt, Int.ofNat_inj, UInt8.toNat_inj]

def compareFrom (xs ys : List UInt8) (i : Nat) : Int :=
  if i < min xs.length ys.length then
    if byteAt xs i < byteAt ys i then -1
    else if byteAt ys i < byteAt xs i then 1
    else compareFrom xs ys (i + 1)
  else if xs.length < ys.length then -1
  else if ys.length < xs.length then 1
  else 0
termination_by min xs.length ys.length - i

theorem compareFrom_correct {xs ys : List UInt8} {i : Nat}
    (inside : i ≤ min xs.length ys.length) (ord : SuffixOrder xs ys i) :
    compareFrom xs ys i = lexOrder xs ys := by
  rw [compareFrom]
  split
  · have step := suffixStep ord (by omega) (by omega)
    split
    · rw [lexOrder, step, ite_eq_left (by assumption)]
      rfl
    split
    · rw [lexOrder, step, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    apply compareFrom_correct (by omega)
    rw [SuffixOrder, step, ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  · unfold SuffixOrder at ord
    rw [lexOrder, ord]
    split
    · rw [List.drop_eq_nil_of_le (as := xs) (by omega),
        List.drop_eq_getElem_cons (l := ys) (by omega)]
      rfl
    split
    · rw [List.drop_eq_nil_of_le (as := ys) (by omega),
        List.drop_eq_getElem_cons (l := xs) (by omega)]
      rfl
    rw [List.drop_eq_nil_of_le (as := xs) (by omega),
      List.drop_eq_nil_of_le (as := ys) (by omega)]
    rfl
termination_by min xs.length ys.length - i
decreasing_by omega

def checkedCompare (xs ys : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute compareBytes [.bytes xs, .bytes ys] fuel).observe =
    .stopped (.returned (.int .i32 (compareFrom xs ys 0))))

theorem compareBytes_correct (xs ys : List UInt8) (fuel : Nat)
    (ok : checkedCompare xs ys fuel = true) :
    Returns compareBytes [.bytes xs, .bytes ys] (.int .i32 (lexOrder xs ys)) := by
  unfold checkedCompare at ok
  rw [compareFrom_correct (by omega) (by simp [SuffixOrder])] at ok
  exact ⟨fuel, of_decide_eq_true ok⟩

end SomeLang.Examples.Contracts.Bytes
