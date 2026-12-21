import Examples.Contracts.Algorithm.Sort.Partition.State

/-! The sampled median always names an element of the pending range. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

-- Split the first two comparisons before verifying the scan choice.
-- Equal answers select the middle sample. Different answers require one more comparison.
theorem sample (xs : List UInt8) (limit : Nat) (lo hi depth : Int)
    (ys : List UInt8) (size : IntTy.usize.inRange xs.length)
    (work : ¬(hi - lo ≤ 16 ∨ depth = 0)) :
    (plan xs limit).transition partitionRuns (post xs) (.inl (lo, hi, depth, ys)) := by
  by_cases first :
    byteAt ys (lo + (hi - lo).tdiv 5).toNat < byteAt ys (lo + (hi - lo).tdiv 2).toNat
  all_goals
    by_cases second :
      byteAt ys (lo + (hi - lo).tdiv 2).toNat < byteAt ys (hi - 1 - (hi - lo).tdiv 5).toNat
  all_goals as_aux_lemma =>
    mir_vcg_phase using [less_correct, swap_correct]
    all_goals repeat' apply And.intro
    all_goals first | omega | apply afterSwap <;> first | omega | grind

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
