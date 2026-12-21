import Examples.Contracts.Algorithm.Sort.Partition.Sample
import Examples.Contracts.Algorithm.Sort.Heap
import Examples.Contracts.Algorithm.Sort.Permutation

/-! Sample three keys, park the pivot and select a scan. Depth zero uses heap sort. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

private theorem afterHeap {xs ys zs : List UInt8} {start len : Nat} (before : ys.Perm xs)
    (part : zs.Perm (byteSlice ys start len)) :
    (byteOverwrite ys start zs).length = xs.length ∧ (byteOverwrite ys start zs).Perm xs := by
  have result := (byteOverwrite_perm part).trans before
  exact ⟨result.length_eq, result⟩

-- Keep the subrange end as an arithmetic expression when the heap is restored.
attribute [local cbv_opaque] Nat.add

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

-- The initial checks finish before any key comparisons.
private theorem smallOrExhausted (xs : List UInt8) (limit : Nat) (lo hi depth : Int)
    (ys : List UInt8) (size : IntTy.usize.inRange xs.length)
    (done : hi - lo ≤ 16 ∨ depth = 0) :
    (plan xs limit).transition partitionRuns (post xs) (.inl (lo, hi, depth, ys)) := by
  rcases done with small | rfl
  · mir_vcg_phase
  mir_vcg_phase using [heapSort_correct]
  all_goals try omega
  all_goals try grind [→ afterHeap]
  all_goals
    rename_i perm _
    have len := perm.length_eq
    simp only [byteSlice_length] at len
    omega

theorem choosePivot (xs : List UInt8) (limit : Nat) (w : Window)
    (size : IntTy.usize.inRange xs.length) :
    (plan xs limit).transition partitionRuns (post xs) (.inl w) := by
  rcases w with ⟨lo, hi, depth, ys⟩
  by_cases done : hi - lo ≤ 16 ∨ depth = 0
  · exact smallOrExhausted xs limit lo hi depth ys size done
  · exact sample xs limit lo hi depth ys size done

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
