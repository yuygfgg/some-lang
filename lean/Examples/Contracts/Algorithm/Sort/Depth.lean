import Examples.Contracts.Algorithm.Sort.State

/-! Check the depth budget and use the partition call only on large inputs. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Main

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def PartitionSpec (xs : List UInt8) : Prop :=
  ∀ depth : Int, 16 < xs.length → ¬SingleRun xs → IntTy.usize.inRange depth →
    ∃ ys : List UInt8, (ys.length = xs.length ∧ ys.Perm xs) ∧
      Returns partitionRuns [.uniqueSlice (.int .u8) (.bytes xs), .int .usize 0,
        .int .usize xs.length, .int .usize depth, .int .usize 16, compareBytes]
        compareBytes [.present (.buffer (.int .u8) (.bytes ys))]

theorem count (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (part : PartitionSpec xs)
    (run : Int) (flag : Bool) (n depth : Int) :
    (plan xs).transition sortBy (post xs) (.inr (.inr (.inl (run, flag, n, depth)))) := by
  unfold PartitionSpec at part
  mir_vcg_phase using [part]

  -- After partitioning the first byte is a sorted prefix, regardless
  -- of the order in which the routine returned the remaining bytes.
  all_goals grind [Run]

end SomeLang.Examples.Contracts.Algorithm.Sort.Main
