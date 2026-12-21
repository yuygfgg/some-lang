import Examples.Contracts.Algorithm.Sort.Partition.Dispatch
import Examples.Contracts.Algorithm.Sort.Partition.Equal
import Examples.Contracts.Algorithm.Sort.Partition.Pivot
import Examples.Contracts.Algorithm.Sort.Partition.Scan

/-! The recursive and iterative partition steps share one depth bound. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

open SomeLang.Proof
open Partition

set_option maxRecDepth 8192 in
/-- The partition pass terminates, preserves the slice's multiset and returns
the same comparator. The final insertion pass can therefore start at index one. -/
theorem partitionRuns_correct (xs : List UInt8) (lo hi depth : Int)
    (size : IntTy.usize.inRange xs.length) (range : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length)
    (fuel : IntTy.usize.inRange depth) :
    ∃ ys : List UInt8, (ys.length = xs.length ∧ ys.Perm xs) ∧
      Returns partitionRuns [.uniqueSlice (.int .u8) (.bytes xs), .int .usize lo, .int .usize hi,
        .int .usize depth, .int .usize 16, compareBytes] compareBytes
        [.present (.buffer (.int .u8) (.bytes ys))] := by
  generalize cap : depth.toNat = limit
  induction limit using Nat.strongRecOn generalizing xs lo hi depth with
  | ind limit ih =>
    have smaller : Smaller limit := by
      intro zs a b d bound inside budget progress
      exact ih d.toNat progress zs a b d bound inside budget rfl
    apply Returns.exists_of_total
    refine (plan xs limit).phases (start xs lo hi depth limit size range fuel (by omega)) ?_
    rintro (w | s | s | s | s)
    · exact choosePivot xs limit w size
    · exact skipEqual xs limit s size
    · exact dispatch xs limit s size smaller
    · exact advanceLeft xs limit s size
    · exact retreatRight xs limit s size

end SomeLang.Examples.Contracts.Algorithm.Sort
