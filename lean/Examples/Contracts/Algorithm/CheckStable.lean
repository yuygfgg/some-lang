import Examples.Contracts.Algorithm.StableSort

/-!
Check a complete Powersort execution in the Lean kernel. The sort reverses
the descending run [0x21, 0x11] before the merge with [0x12]. The merge
must move 0x12 before 0x21 and keep it after the equal-key item 0x11.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort
open SomeLang.Proof

set_option maxHeartbeats 2000000 in
theorem cross_run_ties :
    Returns order [.uniqueSlice (.int .u8) (.bytes [0x21, 0x11, 0x12])] .unit
      [.present (.buffer (.int .u8) (.bytes [0x11, 0x12, 0x21]))] := by
  have output : powerSort key [0x21, 0x11, 0x12] = [0x11, 0x12, 0x21] := by decide +kernel
  rw [← output]
  exact checked_order_model _ 4096 (by decide +kernel)

end SomeLang.Examples.Contracts.Algorithm.StableSort
