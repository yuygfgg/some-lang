import Examples.Contracts.Algorithm.Sort.Image
import Examples.Contracts.Algorithm.Sort.Depth
import SomeLang.Std.Algorithm.DepthLimit
import SomeLang.Proof

/-! The depth budget from the instantiated ipnsort graph. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort
open SomeLang.Proof SomeLang.Std.Algorithm.DepthLimit

private def scope : Runtime.Assertion.Local.Scope :=
  let s := mir_checkpoint depthLimit
    (((Runtime.Assertion.fromEntry depthLimit 0 0 {} 25 [.int .usize 0]).getD ([], default)).2)
  ⟨s, s.stack.headD default, 0, 13⟩

private theorem enter (n : Nat) (valid : n < 2^64) :
    Runtime.execute depthLimit [.int .usize n] 25 = .running (atGuard scope 0 n 0) := by mir_step

private theorem leave (n d : Nat) (done : n ≤ 1) :
    (Runtime.run 10 (.running (atGuard scope 0 n d))).observe =
      .stopped (.returned (.int .usize d)) := by mir_step

/-- The first guard costs 25 instructions. Each halving costs 23 more,
and the final branch and return cost ten. -/
theorem depthLimit_run (n : Int) (valid : IntTy.usize.inRange n) :
    (Runtime.execute depthLimit [.int .usize n] (25 + (23 * n.toNat.log2 + 10))).observe =
      .stopped (.returned (.int .usize (Model.depthLimit n.toNat))) := by
  rw [IntTy.inRange_usize] at valid
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le valid.1
  have fits : n < 2^64 := by omega
  have reached := enter n fits
  unfold Runtime.execute at reached
  have pass := segment scope (by decide +kernel) rfl (by decide +kernel) 0 n fits
  rw [Runtime.execute, Int.toNat_natCast, Runtime.run_add, reached,
    Runtime.run_add, pass.run, Model.depthLimit_exact]
  exact leave _ _ (Nat.min_le_right ..)

/-- The instantiated sort graph computes the budget of the list model. -/
@[some_contract] theorem depthLimit_model (n : Int) (valid : IntTy.usize.inRange n) :
    Returns depthLimit [.int .usize n] (.int .usize (Model.depthLimit n.toNat)) :=
  ⟨_, depthLimit_run n valid⟩

/-- This includes zero and one, whose depth budgets are both zero. -/
@[some_contract] theorem depthLimit_correct (n : Int) (valid : IntTy.usize.inRange n) :
    Returns depthLimit [.int .usize n] (.int .usize (2 * n.toNat.log2)) := by
  simpa only [Model.depthLimit_exact, Int.natCast_mul, Int.cast_ofNat_Int] using
    depthLimit_model n valid

end SomeLang.Examples.Contracts.Algorithm.Sort
