import Examples.Contracts.Algorithm.StableSort.Runs

/-!
The run scanner writes one suffix. Each merge writes exactly the two runs
that it combines. Both operations preserve every equal-key subsequence
of the entire input, including ties across the affected region's boundaries.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

def SortedRange (xs : List UInt8) (lo hi : Int) : Prop :=
  Ordered ((xs.take hi.toNat).drop lo.toNat)

variable {xs ys : List UInt8} {lo mid hi right : Int}

theorem SortedRange.of_take (same : ys.take mid.toNat = xs.take mid.toNat)
    (sorted : SortedRange xs lo mid) : SortedRange ys lo mid := by
  rwa [SortedRange, same]

theorem take_before {a b : Int} (ab : a ≤ b) (same : ys.take b.toNat = xs.take b.toNat) :
    ys.take a.toNat = xs.take a.toNat := by
  simpa only [List.take_take, Nat.min_eq_left (show a.toNat ≤ b.toNat by omega)]
    using congrArg (List.take a.toNat) same

private theorem replace {start count : Nat} (inside : start + count ≤ xs.length)
    (stable : Stable (byteSlice xs start count) ys) :
    let zs := byteOverwrite xs start ys
    Stable xs zs ∧ zs.take start = xs.take start ∧
    (zs.take (start + count)).drop start = ys ∧
    zs.drop (start + count) = xs.drop (start + count) := by
  have len : ys.length = count := by rw [stable.perm.length_eq, byteSlice_length]; omega
  have left := List.length_take_of_le (show start ≤ xs.length by omega)
  have both : (xs.take start ++ ys).length = start + count := by simp [left, len]
  have whole := ((SomeLang.Std.Algorithm.Preserves.refl key (xs.take start)).append stable).append
    (SomeLang.Std.Algorithm.Preserves.refl key (xs.drop (start + count)))
  rw [byteSlice, List.append_assoc, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop, List.drop_drop] at whole
  simp only [byteOverwrite, len]
  refine ⟨whole, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le
      (by omega)]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]

theorem normalizedSuffix {len : Int} (bounds : 0 ≤ mid ∧ mid < xs.length)
    (first : SortedRange xs lo mid)
    (ok : Normalized (byteSlice xs mid.toNat (xs.length - mid.toNat)) len ys) :
    let zs := byteOverwrite xs mid.toNat ys
    Stable xs zs ∧ zs.take mid.toNat = xs.take mid.toNat ∧
    SortedRange zs lo mid ∧ SortedRange zs mid (mid + len) := by
  obtain ⟨nonneg, size, _, _, stable, ordered⟩ := ok
  simp only [byteSlice_length, Nat.min_self] at size
  obtain ⟨keep, same, written, _⟩ := replace (by omega) stable
  refine ⟨keep, same, first.of_take same, ?_⟩
  unfold SortedRange
  rw [Int.toNat_add bounds.1 nonneg]
  rw [← written, List.drop_take, Nat.add_sub_cancel_left, List.take_take,
    Nat.min_eq_left (show len.toNat ≤ _ by omega), List.take_drop] at ordered
  exact ordered

theorem mergedRange (bounds : 0 ≤ lo ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ xs.length)
    (left : SortedRange xs lo mid) (next : SortedRange xs mid hi)
    (lookahead : SortedRange xs hi right) :
    let zs := byteOverwrite xs lo.toNat
      (combine (byteSlice xs lo.toNat (hi - lo).toNat) (mid - lo).toNat)
    Stable xs zs ∧ zs.take lo.toNat = xs.take lo.toNat ∧
    SortedRange zs lo hi ∧ SortedRange zs hi right := by
  have left' : Ordered ((byteSlice xs lo.toNat (hi - lo).toNat).take (mid - lo).toNat) := by
    rwa [byteSlice, List.take_take, Nat.min_eq_left (by omega), List.take_drop,
      show lo.toNat + (mid - lo).toNat = mid.toNat by omega]
  have next' : Ordered ((byteSlice xs lo.toNat (hi - lo).toNat).drop (mid - lo).toNat) := by
    rwa [byteSlice, List.take_drop, show lo.toNat + (hi - lo).toNat = hi.toNat by omega,
      List.drop_drop, show lo.toNat + (mid - lo).toNat = mid.toNat by omega]
  obtain ⟨ordered, stable⟩ := combine_correct left' next'
  obtain ⟨keep, same, written, after⟩ := replace (by omega) stable
  rw [show lo.toNat + (hi - lo).toNat = hi.toNat by omega] at written after
  refine ⟨keep, same, ?_, ?_⟩
  · rwa [SortedRange, written]
  · rwa [SortedRange, List.drop_take, after, ← List.drop_take]

end SomeLang.Examples.Contracts.Algorithm.StableSort
