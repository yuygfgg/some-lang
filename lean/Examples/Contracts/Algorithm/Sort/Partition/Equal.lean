import Examples.Contracts.Algorithm.Sort.Partition.State

/-! The equal-key fast path removes at least one byte from the pending range. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem skipEqual (xs : List UInt8) (limit : Nat) (s : Scan)
    (size : IntTy.usize.inRange xs.length) :
    (plan xs limit).transition partitionRuns (post xs) (.inr (.inl s)) := by
  rcases s with ⟨⟨lo, hi, depth, ys⟩, left, right, step, a, b, c, ab, bc, pivot⟩
  mir_vcg_phase using [less_correct, swap_correct]
  all_goals repeat' apply And.intro
  all_goals first | omega | exact afterSwap (by grind) (by omega) (by omega)

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
