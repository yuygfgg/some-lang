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

def findResult (xs needle : List UInt8) : Value :=
  match firstOccurrence xs needle with
  | some i => .aggregate findBytes.resultLayout (some findBytes.tags.Option.Some)
      (.present (.int .usize i) .nil)
  | none => .aggregate findBytes.resultLayout (some findBytes.tags.Option.None) .nil

attribute [local cbv_opaque] NoMatchBefore findResult
attribute [scoped cbv_opaque] firstOccurrence

def scanning (xs needle : List UInt8) : Plan Int :=
  Plan.range findBytes findBytes.loop0
    (fun _ => [.bytes xs, .bytes needle])
    (fun i => (i, (xs.length : Int) - needle.length + 1))
    (fun i => 0 < needle.length ∧ needle.length ≤ xs.length ∧ 0 ≤ i ∧
      i ≤ (xs.length : Int) - needle.length + 1 ∧ NoMatchBefore xs needle i.toNat)

private theorem bytes_head {xs needle : List UInt8} {i : Nat} (pos : 0 < needle.length)
    (eq : byteSlice xs i needle.length = needle) : byteAt xs i = byteAt needle 0 := by
  have h := congrArg (fun a => byteAt a 0) eq
  simpa [byteSlice, byteAt, List.getElem?_take, pos] using h

private theorem nextPosition {xs needle : List UInt8} {i : Int} (nonneg : 0 ≤ i)
    (previous : NoMatchBefore xs needle i.toNat)
    (miss : byteSlice xs i.toNat needle.length ≠ needle) : NoMatchBefore xs needle (i + 1).toNat := by
  intro k earlier valid
  rcases (show k < i.toNat ∨ k = i.toNat by omega) with lt | rfl
  · exact previous k lt valid
  · exact miss

private theorem earliest {xs needle : List UInt8} {i : Nat}
    (inside : i + needle.length ≤ xs.length) (hit : byteSlice xs i needle.length = needle)
    (previous : NoMatchBefore xs needle i) : firstOccurrence xs needle = some i := by
  simp only [firstOccurrence, List.find?_range_eq_some, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨⟨inside, hit⟩, by omega, fun j lt ⟨inBounds, hits⟩ => previous j lt inBounds hits⟩

private theorem noOccurrence {xs needle : List UInt8}
    (miss : ∀ i, i + needle.length ≤ xs.length → byteSlice xs i needle.length ≠ needle) :
    firstOccurrence xs needle = none := by
  simp only [firstOccurrence, List.find?_range_eq_none, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun i _ ⟨inside, eq⟩ => miss i inside eq

private theorem sliceSize (i : Int) (n : Nat) : (i + n - i).toNat = n := by omega

private theorem resultAt {xs needle : List UInt8} {i : Int} (nonneg : 0 ≤ i)
    (inside : i.toNat + needle.length ≤ xs.length)
    (hit : byteSlice xs i.toNat needle.length = needle) (previous : NoMatchBefore xs needle i.toNat) :
    Value.aggregate findBytes.resultLayout (some findBytes.tags.Option.Some)
      (.present (.int .usize i) .nil) = findResult xs needle := by
  simp [findResult, earliest inside hit previous, Int.toNat_of_nonneg nonneg]

private theorem notPresent {xs needle : List UInt8}
    (miss : ∀ i, i + needle.length ≤ xs.length → byteSlice xs i needle.length ≠ needle) :
    Value.aggregate findBytes.resultLayout (some findBytes.tags.Option.None) .nil =
      findResult xs needle := by
  simp [findResult, noOccurrence miss]

/-- Standard library /bytes::find agrees with the first matching slice.
The postcondition distinguishes index zero from a missing match. -/
theorem findBytes_correct (xs needle : List UInt8)
    (hx : IntTy.usize.inRange xs.length) (hs : IntTy.usize.inRange needle.length) :
    Returns findBytes [.bytes xs, .bytes needle] (findResult xs needle) := by
  mir_vcg (scanning xs needle) using [equalBytes_correct] with cursor
  all_goals try simp only [sliceSize, sameBytes, decide_eq_true_eq, decide_eq_false_iff_not] at *
  -- Empty needle and needle longer than the input.
  · apply resultAt <;> simp [NoMatchBefore, byteSlice]
  · apply notPresent
    intro i inside
    omega
  -- Initial invariant and the checked upper bound of the range.
  · have pos : 0 < needle.length := List.length_pos_iff.mpr (by assumption)
    exact ⟨pos, by simp [NoMatchBefore]⟩
  · have pos : 0 < needle.length := List.length_pos_iff.mpr (by assumption)
    omega
  -- An early return, a failed slice comparison and a different first byte.
  · exact resultAt (by omega) (by omega) (by assumption) (by grind)
  · exact ⟨by grind, nextPosition (by omega) (by grind) (by assumption)⟩
  · refine ⟨by grind, nextPosition (by omega) (by grind) ?_⟩
    intro matched
    exact (by assumption : ¬byteAt xs cursor.toNat = byteAt needle 0)
      (bytes_head (by assumption) matched)
  -- Exhaustion covers every in-bounds candidate.
  · apply notPresent
    intro i inside
    have prev : NoMatchBefore xs needle cursor.toNat := by grind
    exact prev i (by omega) inside

end SomeLang.Examples.Contracts.Bytes
