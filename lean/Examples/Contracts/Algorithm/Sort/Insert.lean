import Examples.Contracts.Algorithm.Sort.State

/-! Extend the sorted prefix one byte at a time. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Main

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem outer (xs : List UInt8) (size : IntTy.usize.inRange xs.length)
    (ys : List UInt8) (flag : Bool) (run k : Int) :
    (plan xs).transition sortBy (post xs) (.inr (.inr (.inr (.inl (ys, flag, run, k))))) := by
  mir_vcg_phase
  all_goals try solve | grind [Run.insert]
  · have ordered : Run ys k.toNat false := by grind
    rw [show k.toNat = ys.length by omega] at ordered
    exact congrArg Fields.bytes (run_sorted (by grind) ordered)

theorem inner (xs : List UInt8) (size : IntTy.usize.inRange xs.length)
    (ys : List UInt8) (flag : Bool) (run k j : Int) :
    (plan xs).transition sortBy (post xs) (.inr (.inr (.inr (.inr (ys, flag, run, k, j))))) := by
  mir_vcg_phase using [less_correct, swap_correct]
  all_goals
    have inv : Inserting ys k.toNat j.toNat := by grind
  · have inside : j.toNat < ys.length := by omega
    have perm : ys.Perm xs := by grind
    have swapped := (swapAt_perm (by omega : j.toNat - 1 < ys.length) inside).trans perm
    have order := inv.step (by omega) inside (by assumption)
    try rw [show (j - 1).toNat = j.toNat - 1 by omega]
    grind
  all_goals
    have order := inv.done (by intro positive; omega)
    try rw [show (k + 1).toNat = k.toNat + 1 by omega]
    grind

end SomeLang.Examples.Contracts.Algorithm.Sort.Main
