import Examples.Contracts.Algorithm.StableSort.Stability
import SomeLang.Bytes.Mutate

/-! The run scan extends a nondecreasing or strictly decreasing prefix. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

/-- Signed arithmetic in the MIR comparator agrees with the high nibble. -/
theorem key_at {xs : List UInt8} {i : Nat} (inside : i < xs.length) :
    (byteAt xs i).tdiv 16 = (key xs[i] : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (byteAt_bounds xs i).1]
  simp [byteAt, inside, key, Int.natCast_ediv]

def Run (xs : List UInt8) (size : Nat) (descending : Bool) : Prop :=
  ∀ i j, i < j → j < size →
    decide ((byteAt xs j).tdiv 16 < (byteAt xs i).tdiv 16) = descending

def Normalized (xs : List UInt8) (n : Int) (ys : List UInt8) : Prop :=
  0 ≤ n ∧ n ≤ xs.length ∧ (0 < xs.length → 0 < n) ∧ ys.length = xs.length ∧
  Stable xs ys ∧ Ordered (ys.take n.toNat)

theorem Run.initial (xs : List UInt8) :
    Run xs 2 (decide ((byteAt xs 1).tdiv 16 < (byteAt xs 0).tdiv 16)) := by
  intro i j hij hj
  rw [show i = 0 by omega, show j = 1 by omega]

theorem Run.advance {xs : List UInt8} {k : Nat} {d : Bool}
    (run : Run xs k d) (positive : 0 < k)
    (next : decide ((byteAt xs k).tdiv 16 < (byteAt xs (k - 1)).tdiv 16) = d) :
    Run xs (k + 1) d := by
  intro i j lt hj
  by_cases old : j < k
  · exact run i j lt old
  have eq : j = k := by omega
  subst j
  by_cases prev : i = k - 1
  · rw [prev, next]
  have earlier := run i (k - 1) (by omega) (by omega)
  cases d <;> simp at * <;> omega

theorem Normalized.tiny {xs : List UInt8} (tiny : xs.length < 2) :
    Normalized xs xs.length xs := by
  refine ⟨by omega, by omega, by omega, rfl, .refl .., ?_⟩
  rw [Int.toNat_natCast, List.take_length]
  exact List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => by omega)

theorem Run.ascending {xs : List UInt8} {endAt : Int} (run : Run xs endAt.toNat false)
    (bounds : 2 ≤ endAt ∧ endAt ≤ xs.length) : Normalized xs endAt xs := by
  refine ⟨by omega, bounds.2, by omega, rfl, .refl .., ?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  rw [List.getElem_take, List.getElem_take]
  simp only [List.length_take] at hi hj
  have last := run i j ij (by omega)
  rw [key_at (by omega : j < xs.length), key_at (by omega : i < xs.length)] at last
  simpa using last

theorem Run.descending {xs : List UInt8} {endAt : Int} (run : Run xs endAt.toNat true)
    (bounds : 2 ≤ endAt ∧ endAt ≤ xs.length) :
    Normalized xs endAt (byteOverwrite xs 0 (byteSlice xs 0 endAt.toNat).reverse) := by
  have strict : (xs.take endAt.toNat).Pairwise (fun a b => key b < key a) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    rw [List.getElem_take, List.getElem_take]
    simp only [List.length_take] at hi hj
    have last := run i j ij (by omega)
    rw [key_at (by omega : j < xs.length), key_at (by omega : i < xs.length)] at last
    simpa using last
  obtain ⟨ordered, stable⟩ := normalizeDescending strict
  have len : (xs.take endAt.toNat).length = endAt.toNat :=
    List.length_take_of_le (by omega)
  have keep := stable.append (SomeLang.Std.Algorithm.Preserves.refl key (xs.drop endAt.toNat))
  rw [List.take_append_drop] at keep
  simp only [byteOverwrite, byteSlice, List.drop_zero, List.take_zero, List.nil_append,
    Nat.zero_add, List.length_reverse, len]
  refine ⟨by omega, bounds.2, by omega, keep.perm.length_eq, keep, ?_⟩
  rw [List.take_append_of_le_length (by simp [len]), List.take_of_length_le (by simp [len])]
  exact ordered

/-- The scan can return without a work buffer for either of these inputs. -/
def SingleRun (xs : List UInt8) : Prop :=
  Ordered xs ∨ xs.Pairwise (fun a b => key b < key a)

theorem SingleRun.consistent {xs : List UInt8} (whole : SingleRun xs) :
    ∃ d, Run xs xs.length d := by
  rcases whole with asc | desc
  · refine ⟨false, ?_⟩
    intro i j ij hj
    rw [key_at hj, key_at (by omega)]
    simpa using List.pairwise_iff_getElem.mp asc i j (by omega) hj ij
  · refine ⟨true, ?_⟩
    intro i j ij hj
    rw [key_at hj, key_at (by omega)]
    simpa using List.pairwise_iff_getElem.mp desc i j (by omega) hj ij

theorem SingleRun.complete {xs : List UInt8} {i : Int} {d : Bool}
    (run : Run xs i.toNat d) (bounds : 2 ≤ i ∧ i ≤ xs.length)
    (stop : i < xs.length →
      decide ((byteAt xs i.toNat).tdiv 16 < (byteAt xs (i.toNat - 1)).tdiv 16) ≠ d)
    (whole : SingleRun xs) : i = xs.length := by
  obtain ⟨direction, all⟩ := whole.consistent
  have same : direction = d :=
    (all 0 1 (by omega) (by omega)).symm.trans (run 0 1 (by omega) (by omega))
  by_cases inside : i < xs.length
  · exact False.elim (stop inside ((all (i.toNat - 1) i.toNat (by omega) (by omega)).trans same))
  · omega

end SomeLang.Examples.Contracts.Algorithm.StableSort
