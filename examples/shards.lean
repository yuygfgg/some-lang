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

-- The final boundary includes every job, including the remainder.
set_option maxHeartbeats 1800000 in
-- shards.lang:41:5
-- #complete assert boundary(jobs, workers, workers) == jobs
-- fn shards::main() -> void
-- Cover all legal schedules from shards::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 1
theorem main.program.assertion_complete_proof : main.program.assertion_complete := by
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
  some_auto fuel 512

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
  unfold cut
  some_auto

end Shards
