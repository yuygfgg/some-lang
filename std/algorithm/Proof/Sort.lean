import SomeLang.Std.Algorithm.Sort.Scan
import SomeLang.Std.Algorithm.Sort.Finish
import SomeLang.Std.Algorithm.Sort.Depth
import SomeLang.Std.Algorithm.Sort.Insert
import SomeLang.Std.Algorithm.Sort.Partition

/-!
The standard byte sort terminates and returns the same sequence as
Lean's merge sort. The final insertion pass starts at index one after
partitioning, so the partition routine only needs to preserve the input
multiset and return the comparator.
-/

namespace SomeLang.Std.Algorithm.Sort

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

set_option maxRecDepth 8192

/-- Sort a byte slice with the unsigned comparison closure. -/
theorem sortBy_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns sortBy [.uniqueSlice (.int .u8) (.bytes xs), compareBytes] .unit
      [.present (.buffer (.int .u8) (.bytes (sorted xs)))] := by
  have part : Main.PartitionSpec xs := by
    intro depth _ _ fuel
    exact partitionRuns_correct xs 0 xs.length depth size (by omega) fuel
  change Total sortBy (Main.input xs) (Main.post xs)
  apply (Main.plan xs).phases (Main.start xs size)
  rintro (⟨i, d⟩ | ⟨i, d⟩ | ⟨i, d, n, depth⟩ | ⟨ys, d, run, k⟩ | ⟨ys, d, run, k, j⟩)
  · exact Main.scan xs size i d
  · exact Main.finish xs size i d
  · exact Main.count xs size part i d n depth
  · exact Main.outer xs size ys d run k
  · exact Main.inner xs size ys d run k j

/-- The wrapper supplies the closure and writes the sorted bytes back to its caller. -/
theorem order_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes (sorted xs)))] := by
  mir_vcg using [sortBy_correct]

end SomeLang.Std.Algorithm.Sort
