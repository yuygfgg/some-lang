import Examples.Contracts.Algorithm.Sort.Partition.State

/-! Once the cursors meet, recurse on the shorter part and iterate on the other. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

private theorem recurse {limit : Nat} (smaller : Smaller limit) (xs : List UInt8)
    (lo hi depth : Int) (size : IntTy.usize.inRange xs.length)
    (range : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length)
    (fuel : IntTy.usize.inRange depth) (progress : depth.toNat < limit) :
    ∃ ys : List UInt8, (ys.length = xs.length ∧ ys.Perm xs) ∧
      Returns partitionRuns [.uniqueSlice (.int .u8) (.bytes xs), .int .usize lo, .int .usize hi,
        .int .usize depth, .int .usize 16, compareBytes] compareBytes
        [.present (.buffer (.int .u8) (.bytes ys))] :=
  smaller xs lo hi depth size range fuel progress

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem keepScanning (xs : List UInt8) (limit : Nat) (s : Scan)
    (more : s.2.1 < s.2.2.1) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inr (.inl s))) := by
  rcases s with ⟨⟨lo, hi, depth, ys⟩, left, right, step, a, b, c, ab, bc, pivot⟩
  simp only at more
  mir_vcg_phase

-- When the pivot is already last, the right partition is empty.
private theorem pivotLast (xs : List UInt8) (limit : Nat) (s : Scan)
    (size : IntTy.usize.inRange xs.length) (stop : s.2.2.1 ≤ s.2.1)
    (last : s.2.1 = s.1.2.1 - 1) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inr (.inl s))) := by
  rcases s with ⟨⟨lo, hi, depth, ys⟩, left, right, step, a, b, c, ab, bc, pivot⟩
  simp only at stop last
  subst left
  mir_vcg_phase
  all_goals first | omega | contradiction

private theorem shortLeft (xs : List UInt8) (limit : Nat) (s : Scan)
    (size : IntTy.usize.inRange xs.length) (smaller : Smaller limit)
    (stop : s.2.2.1 ≤ s.2.1) (move : s.2.1 ≠ s.1.2.1 - 1)
    (short : s.2.1 - s.1.1 < s.1.2.1 - (s.2.1 + 1)) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inr (.inl s))) := by
  rcases s with ⟨⟨lo, hi, depth, ys⟩, left, right, step, a, b, c, ab, bc, pivot⟩
  simp only at stop move short
  mir_vcg_phase using [recurse smaller, swap_correct]
  all_goals try clear smaller
  all_goals repeat' apply And.intro
  all_goals first
    | omega
    | apply afterSwap <;> first | omega | grind
    | apply List.Perm.trans (l₂ := swapAt ys left.toNat (hi.toNat - 1))
      · grind
      · apply afterSwap <;> first | omega | grind

private theorem shortRight (xs : List UInt8) (limit : Nat) (s : Scan)
    (size : IntTy.usize.inRange xs.length) (smaller : Smaller limit)
    (stop : s.2.2.1 ≤ s.2.1) (move : s.2.1 ≠ s.1.2.1 - 1)
    (short : s.1.2.1 - (s.2.1 + 1) ≤ s.2.1 - s.1.1) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inr (.inl s))) := by
  rcases s with ⟨⟨lo, hi, depth, ys⟩, left, right, step, a, b, c, ab, bc, pivot⟩
  simp only at stop move short
  mir_vcg_phase using [recurse smaller, swap_correct]
  all_goals try clear smaller
  all_goals repeat' apply And.intro
  all_goals first
    | omega
    | apply afterSwap <;> first | omega | grind
    | apply List.Perm.trans (l₂ := swapAt ys left.toNat (hi.toNat - 1))
      · grind
      · apply afterSwap <;> first | omega | grind

theorem dispatch (xs : List UInt8) (limit : Nat) (s : Scan)
    (size : IntTy.usize.inRange xs.length) (smaller : Smaller limit) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inr (.inl s))) := by
  by_cases more : s.2.1 < s.2.2.1
  · exact keepScanning xs limit s more
  have stop := Int.le_of_not_gt more
  by_cases last : s.2.1 = s.1.2.1 - 1
  · exact pivotLast xs limit s size stop last
  by_cases short : s.2.1 - s.1.1 < s.1.2.1 - (s.2.1 + 1)
  · exact shortLeft xs limit s size smaller stop last short
  · exact shortRight xs limit s size smaller stop last (Int.le_of_not_gt short)

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
