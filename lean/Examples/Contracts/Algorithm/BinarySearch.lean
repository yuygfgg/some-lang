import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-! The first matching index, or the insertion index, in a sorted byte slice. -/

namespace SomeLang.Examples.Contracts.Algorithm.BinarySearch

open SomeLang.Proof

-- search.lang:3:8
-- fn locate(data: &[u8], key: u8) -> Result<usize, usize>
some_lang locate from "search.lang" function "locate"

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

def answer (xs : List UInt8) (key : UInt8) : Value :=
  let i := lowerBound xs key
  let found := i < xs.length ∧ byteAt xs i = key.toNat
  .aggregate locate.resultLayout
    (some (if found then locate.tags.Result.Ok else locate.tags.Result.Err))
    (.ofList [.int .usize i])

theorem first_duplicate :
    Returns locate [.bytes [1, 3, 3, 9], .int .u8 3] (answer [1, 3, 3, 9] 3) := by
  exact ⟨512, by decide +kernel⟩

end SomeLang.Examples.Contracts.Algorithm.BinarySearch
