import SomeLang

some_lang assertions cached

open SomeLang SomeLang.Proof

-- External: some_os_cpu_count (trusted: SomeLang.FFI.OS.cpuCount) [declaration]
-- External: sl_std_fd_close (trusted: SomeLang.FFI.IO.fdStatus) [declaration]
-- External: sl_std_fd_write (trusted: SomeLang.FFI.IO.write) [declaration]

-- The standard library's cpu_count shadow always returns a positive number.
set_option maxHeartbeats 1800000 in
-- shards.lang:40:5
-- #available assert workers > 0
-- fn shards::main() -> void
-- Cover all legal schedules from shards::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_available_proof : main.program.assertion_available := by
  some_auto

-- At the last boundary, the base jobs and the remainder must add up to jobs.
-- The machine also checks the intermediate product for overflow.
private theorem division (jobs w : Int) (hj : IntTy.usize.inRange jobs)
    (hw : IntTy.usize.inRange w) (pos : 0 < w) :
    IntTy.usize.inRange (jobs.tdiv w) ∧ IntTy.usize.inRange (jobs.tmod w) ∧
    IntTy.usize.inRange (jobs.tdiv w * w) ∧
    jobs.tmod w < w ∧ jobs.tdiv w * w + jobs.tmod w = jobs := by
  have quotient := IntTy.inRange_tdiv hj hw (.inr (by omega))
  have remainder := IntTy.inRange_tmod hj hw
  have total := Int.tdiv_mul_add_tmod jobs w
  have upper : jobs.tdiv w * w ≤ jobs := by
    have := Int.tmod_nonneg w hj.1
    omega
  have product : IntTy.usize.inRange (jobs.tdiv w * w) :=
    ⟨Int.mul_nonneg quotient.1 hw.1, Int.le_trans upper hj.2⟩
  exact ⟨quotient, remainder, product, Int.tmod_lt_of_pos jobs pos, total⟩

-- Use the arithmetic proof for every worker count allowed by cpu_count.
set_option maxHeartbeats 1800000 in
-- shards.lang:41:5
-- #complete assert boundary(jobs, workers, workers) == jobs
-- fn shards::main() -> void
-- Cover all legal schedules from shards::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 1
theorem main.program.assertion_complete_proof : main.program.assertion_complete := by
  have parts := division
  some_auto

-- shards.lang:48:5
-- requires(i < workers)
-- fn shards::check_partition(jobs: usize, workers: usize, i: usize) -> void
-- Start shards::check_partition independently with all fresh inputs and legal schedules.
-- The initial call can reject an input. Recursive calls must pass.
-- Prove Runtime.RequireHoldsAt check_partition.independent check_partition.independent.body 0
theorem check_partition.independent.requires0_proof : check_partition.independent.requires0 := by
  some_auto

-- shards.lang:52:5
-- #balanced assert {
--         let first = boundary(jobs, workers, i);
--         let end = boundary(jobs, workers, i + 1);
--         (i != 0 || first == 0)
--             && (i + 1 != workers || end == jobs)
--             && end - first == base + extra
--     }
-- fn shards::check_partition(jobs: usize, workers: usize, i: usize) -> void
-- Start shards::check_partition independently with all fresh inputs and legal schedules.
-- The initial activation must reach this point for each admitted input.
-- Prove Runtime.ReachHoldsAt check_partition.independent check_partition.independent.body 1 (some [0])
theorem check_partition.independent.reach_balanced_proof : check_partition.independent.reach_balanced := by
  have parts := division
  some_auto

-- For the first i + 1 workers, the base jobs cannot exceed the total.
set_option maxHeartbeats 1800000 in
-- shards.lang:52:5
-- #balanced assert {
--         let first = boundary(jobs, workers, i);
--         let end = boundary(jobs, workers, i + 1);
--         (i != 0 || first == 0)
--             && (i + 1 != workers || end == jobs)
--             && end - first == base + extra
--     }
-- fn shards::check_partition(jobs: usize, workers: usize, i: usize) -> void
-- Start shards::check_partition independently with all fresh inputs and legal schedules.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt check_partition.independent check_partition.independent.body 1
theorem check_partition.independent.assertion_balanced_proof : check_partition.independent.assertion_balanced := by
  refine Runtime.Assertion.ofInputScans (.none _ _) 512 ?_ rfl
  intro jobs hj workers hw i hi
  have nonneg : 0 ≤ i := hi.1
  by_cases valid : i < workers
  · obtain ⟨q, r, _, rem, total⟩ := division jobs workers hj hw (by omega)
    have lower := Int.mul_nonneg q.1 hi.1
    have upper := Int.mul_le_mul_of_nonneg_left (show i + 1 ≤ workers by omega) q.1
    have next := Int.mul_add (jobs.tdiv workers) i 1
    simp only [Int.mul_one] at next
    some_auto
  · some_auto

namespace Shards

some_lang boundary function "boundary"

def cut (jobs workers i : Int) : Int :=
  jobs.tdiv workers * i + min i (jobs.tmod workers)

-- Prove that the compiled function returns the mathematical cut at every index.
theorem boundary_returns (jobs workers i : Int)
    (hj : IntTy.usize.inRange jobs) (hw : IntTy.usize.inRange workers)
    (pos : 0 < workers) (lo : 0 ≤ i) (hi : i ≤ workers) :
    Returns boundary [.int .usize jobs, .int .usize workers, .int .usize i]
      (.int .usize (cut jobs workers i)) := by
  obtain ⟨quotient, remainder, _, _, total⟩ := division jobs workers hj hw pos
  have lower := Int.mul_nonneg quotient.1 lo
  have upper := Int.mul_le_mul_of_nonneg_left hi quotient.1
  unfold cut
  by_cases more : i < jobs.tmod workers
  · rw [Int.min_eq_left (Int.le_of_lt more)]
    mir_vcg
  · rw [Int.min_eq_right (Int.le_of_not_gt more)]
    mir_vcg

end Shards
