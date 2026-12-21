import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-! The first matching index, or the insertion index, in a sorted byte slice. -/

namespace SomeLang.Examples.Contracts.Algorithm.BinarySearch

open SomeLang.Proof

-- search.lang:3:8
-- fn locate(data: &[u8], key: u8) -> Result<usize, usize>
some_lang locate from "search.lang" function "locate"

-- ../../../../std/algorithm/algorithm.lang:155:8
-- fn binary_search_by<T>(data: &[T], key: &T, @less: fn(&T, &T) -> bool) -> Result<usize, usize>
def search : Program := {locate with entry := locate.functions.binary_search_by}

def less : Program := {locate with entry := locate.functions.closure0}

def compareBytes : Value :=
  .aggregate locate.functions.closure0.layout (some locate.functions.closure0.tag) .nil

theorem less_correct (a b : Int) (ha : IntTy.u8.inRange a) (hb : IntTy.u8.inRange b) :
    Returns less [.unique compareBytes, .frozen (.int .u8 a), .frozen (.int .u8 b)]
      (.bool (decide (a < b))) [.present compareBytes] := by
  unfold compareBytes
  mir_vcg

/-- Count the entries strictly smaller than the key in a sorted list. -/
def lowerBound (xs : List UInt8) (key : UInt8) : Nat :=
  xs.findIdx (fun b => decide (key.toNat ≤ b.toNat))

theorem lowerBound_le (xs : List UInt8) (key : UInt8) :
    lowerBound xs key ≤ xs.length := List.findIdx_le_length

theorem before_bound {xs : List UInt8} {key : UInt8} (sorted : xs.Pairwise (· ≤ ·))
    {i : Nat} (inside : i < xs.length) :
    byteAt xs i < key.toNat ↔ i < lowerBound xs key := by
  simp only [byteAt, List.getElem?_eq_getElem inside, Option.getD_some, Int.ofNat_lt]
  constructor
  · intro small
    apply Classical.byContradiction
    intro bigger
    have le : lowerBound xs key ≤ i := by omega
    have valid := Nat.lt_of_le_of_lt le inside
    have atBound : key.toNat ≤ xs[lowerBound xs key].toNat :=
      of_decide_eq_true (List.findIdx_getElem (w := valid))
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact Nat.not_le_of_lt small (Nat.le_trans atBound
        (UInt8.le_iff_toNat_le.mp (sorted.rel_getElem_of_lt valid inside lt)))
    · subst i
      omega
  · intro h
    have h' := List.not_of_lt_findIdx (xs := xs) (p := fun b => decide (key.toNat ≤ b.toNat)) h
    simpa using h'

-- A checked comparison determines which half can contain the result.
private theorem advance_left {xs : List UInt8} {key : UInt8} {mid : Int}
    (sorted : xs.Pairwise (· ≤ ·)) (nonneg : 0 ≤ mid) (inside : mid < xs.length)
    (less : byteAt xs mid.toNat < key.toNat) :
    mid + 1 ≤ (lowerBound xs key : Int) := by
  have h := (before_bound sorted (key := key) (i := mid.toNat) (by omega)).mp less
  omega

private theorem lower_right {xs : List UInt8} {key : UInt8} {mid : Int}
    (sorted : xs.Pairwise (· ≤ ·)) (nonneg : 0 ≤ mid) (inside : mid < xs.length)
    (ge : key.toNat ≤ byteAt xs mid.toNat) :
    (lowerBound xs key : Int) ≤ mid ∧ mid ≤ xs.length := by
  have h := (before_bound sorted (key := key) (i := mid.toNat) (by omega)).mpr
  omega

def answer (xs : List UInt8) (key : UInt8) : Value :=
  let i := lowerBound xs key
  let found := i < xs.length ∧ byteAt xs i = key.toNat
  .aggregate locate.resultLayout
    (some (if found then locate.tags.Result.Ok else locate.tags.Result.Err))
    (.ofList [.int .usize i])

attribute [local cbv_opaque] lowerBound answer UInt8.toNat

def interval (xs : List UInt8) (key : UInt8) : Plan (Int × Int) :=
  Plan.named locate.functions.binary_search_by.loop0
    (fun range => [
      (locate.functions.binary_search_by.locals.data, .bytes xs),
      (locate.functions.binary_search_by.locals.key, .frozen (.int .u8 key.toNat)),
      (locate.functions.binary_search_by.locals.less, compareBytes),
      (locate.functions.binary_search_by.locals.lo, .int .usize range.1),
      (locate.functions.binary_search_by.locals.hi, .int .usize range.2)])
    (fun range => 0 ≤ range.1 ∧ range.1 ≤ lowerBound xs key ∧
      (lowerBound xs key : Int) ≤ range.2 ∧ range.2 ≤ xs.length)
    (fun range => (range.2 - range.1).toNat)

theorem search_correct (xs : List UInt8) (key : UInt8)
    (sorted : xs.Pairwise (· ≤ ·)) (size : IntTy.usize.inRange xs.length) :
    Returns search [.bytes xs, .frozen (.int .u8 key.toNat), compareBytes]
      (answer xs key) := by
  have byteLimit := UInt8.toNat_lt key
  have within := lowerBound_le xs key
  mir_vcg (interval xs key) using [less_correct] with cursor

  · exact ⟨by omega, by decide⟩
  · rename_i bounds inside below _
    exact advance_left sorted bounds.1 inside below
  · rename_i bounds inside ge
    exact lower_right sorted bounds.1 inside ge
  all_goals rcases cursor with ⟨lo, hi⟩; simp only at *
  · rename_i h hit
    have limit : lo < xs.length := h.2
    have equal : lo = lowerBound xs key := by omega
    have inside : lowerBound xs key < xs.length := by omega
    have ge := (before_bound (key := key) sorted inside).mp
    rw [equal, Int.toNat_natCast] at hit
    have same : byteAt xs (lowerBound xs key) = key.toNat := by omega
    simp only [answer, equal, ite_eq_left (And.intro inside same)]
    rfl
  · rename_i miss
    have equal : lo = lowerBound xs key := by omega
    rw [equal, Int.toNat_natCast] at miss
    simp [answer, equal, Int.ne_of_gt miss, Fields.ofList, locate.resultLayout, locate.tags.Result.Err]
  · have equal : lo = lowerBound xs key := by omega
    have outside : ¬ lowerBound xs key < xs.length := by omega
    simp [answer, equal, outside, Fields.ofList, locate.resultLayout, locate.tags.Result.Err]

theorem locate_correct (xs : List UInt8) (key : UInt8)
    (sorted : xs.Pairwise (· ≤ ·)) (size : IntTy.usize.inRange xs.length) :
    Returns locate [.bytes xs, .int .u8 key.toNat] (answer xs key) := by
  have byteLimit := UInt8.toNat_lt key
  mir_vcg using [search_correct]
  · rename_i impossible
    have fits : (answer xs key).matchesLayout locate.layouts true = true := by
      by_cases hit : lowerBound xs key < xs.length ∧ byteAt xs (lowerBound xs key) = key.toNat <;>
        simp only [answer, hit] <;> rfl
    exact Bool.noConfusion (fits.symm.trans impossible)

end SomeLang.Examples.Contracts.Algorithm.BinarySearch
