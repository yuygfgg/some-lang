import Examples.Contracts.Bytes.Equal

/-! The first matching slice, including a zero-width match at index zero. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof

-- ../../../../std/bytes/bytes.lang:24:8
-- fn find(data: &[u8], needle: &[u8]) -> Option<usize>
some_lang findBytes from "input.lang" function "bytes::find"

-- A candidate index must leave room for the entire needle.
def NoMatchBefore (xs needle : List UInt8) (n : Nat) : Prop :=
  ∀ k, k < n → k + needle.length ≤ xs.length → byteSlice xs k needle.length ≠ needle

/-- Scan every possible start in increasing order, including the end
of the input for a zero-width match. -/
def firstOccurrence (xs needle : List UInt8) : Option Nat :=
  (List.range (xs.length + 1)).find? fun i =>
    decide (i + needle.length ≤ xs.length ∧ byteSlice xs i needle.length = needle)

def indexResult (position : Option Nat) : Value :=
  match position with
  | some i => .aggregate findBytes.resultLayout (some findBytes.tags.Option.Some)
      (.present (.int .usize i) .nil)
  | none => .aggregate findBytes.resultLayout (some findBytes.tags.Option.None) .nil

private theorem bytes_head {xs needle : List UInt8} {i : Nat} (pos : 0 < needle.length)
    (eq : byteSlice xs i needle.length = needle) : byteAt xs i = byteAt needle 0 := by
  have h := congrArg (fun a => byteAt a 0) eq
  simpa [byteSlice, byteAt, List.getElem?_take, pos] using h

theorem earliest {xs needle : List UInt8} {i : Nat}
    (inside : i + needle.length ≤ xs.length) (hit : byteSlice xs i needle.length = needle)
    (previous : NoMatchBefore xs needle i) : firstOccurrence xs needle = some i := by
  simp only [firstOccurrence, List.find?_range_eq_some, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨⟨inside, hit⟩, by omega, fun j lt ⟨inBounds, hits⟩ => previous j lt inBounds hits⟩

theorem noOccurrence {xs needle : List UInt8}
    (miss : ∀ i, i + needle.length ≤ xs.length → byteSlice xs i needle.length ≠ needle) :
    firstOccurrence xs needle = none := by
  simp only [firstOccurrence, List.find?_range_eq_none, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun i _ ⟨inside, eq⟩ => miss i inside eq

def findResult (xs needle : List UInt8) : Value := indexResult (firstOccurrence xs needle)

/-- Test the head byte before comparing the full window. -/
def searchFrom (xs needle : List UInt8) (i : Nat) : Option Nat :=
  if i + needle.length ≤ xs.length then
    if byteAt xs i = byteAt needle 0 ∧ equalScan (byteSlice xs i needle.length) needle then some i
    else searchFrom xs needle (i + 1)
  else none
termination_by xs.length + 1 - i
decreasing_by omega

theorem searchFrom_correct {xs needle : List UInt8} {i : Nat}
    (pos : 0 < needle.length) (previous : NoMatchBefore xs needle i) :
    searchFrom xs needle i = firstOccurrence xs needle := by
  rw [searchFrom]
  split
  · rename_i inside
    rw [equalScan_correct]
    simp only [sameBytes, decide_eq_true_eq]
    split
    · rename_i matchAt
      exact (earliest inside matchAt.2 previous).symm
    · rename_i miss
      apply searchFrom_correct pos
      intro k lt valid
      by_cases here : k = i
      · subst k
        exact fun eq => miss ⟨bytes_head pos eq, eq⟩
      · exact previous _ (by omega) valid
  · exact (noOccurrence (fun i fit => previous _ (by omega) fit)).symm
termination_by xs.length + 1 - i
decreasing_by omega

def search (xs needle : List UInt8) : Option Nat :=
  if needle.isEmpty then some 0 else searchFrom xs needle 0

theorem search_correct (xs needle : List UInt8) : search xs needle = firstOccurrence xs needle := by
  unfold search
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    exact (earliest (by simp) (by simp [byteSlice]) (by simp [NoMatchBefore])).symm
  · rename_i more
    exact searchFrom_correct (List.length_pos_iff.mpr (by simpa using more)) (by simp [NoMatchBefore])

def checkedFind (xs needle : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute findBytes [.bytes xs, .bytes needle] fuel).observe =
    .stopped (.returned (indexResult (search xs needle))))

theorem findBytes_correct (xs needle : List UInt8) (fuel : Nat)
    (ok : checkedFind xs needle fuel = true) :
    Returns findBytes [.bytes xs, .bytes needle] (findResult xs needle) := by
  unfold checkedFind at ok
  rw [search_correct] at ok
  exact ⟨fuel, of_decide_eq_true ok⟩

end SomeLang.Examples.Contracts.Bytes
