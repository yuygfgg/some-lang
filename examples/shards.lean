import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- External: some_os_cpu_count (trusted: SomeLang.FFI.OS.cpuCount) [declaration]
-- External: sl_std_fd_close (trusted: SomeLang.FFI.IO.fdStatus) [declaration]
-- External: sl_std_fd_write (trusted: SomeLang.FFI.IO.write) [declaration]

-- The standard library's cpu_count shadow always returns a positive number.
set_option maxHeartbeats 1800000 in
-- shards.lang:41:5
-- proof_assert(workers > 0)
-- fn shards::main() -> void
-- Cover all legal schedules from shards::main.
-- Prove Runtime.AssertionHoldsWith main main.body 0
theorem main.assertion0_proof : main.assertion0 := by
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
-- shards.lang:42:5
-- proof_assert(boundary(jobs, workers, workers) == jobs)
-- fn shards::main() -> void
-- Cover all legal schedules from shards::main.
-- Prove Runtime.AssertionHoldsWith main main.body 1
theorem main.assertion1_proof : main.assertion1 := by
  have parts := division
  some_auto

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

/-- The ranges cover all jobs. The first workers share the remainder equally. -/
def Balanced (jobs workers : Int) : Prop :=
  ∃ b : Int → Int,
    (∀ i, 0 ≤ i → i ≤ workers →
      Returns boundary [.int .usize jobs, .int .usize workers, .int .usize i]
        (.int .usize (b i))) ∧
    b 0 = 0 ∧ b workers = jobs ∧
    ∀ i, 0 ≤ i → i < workers →
      b (i + 1) - b i = jobs.tdiv workers + (if i < jobs.tmod workers then 1 else 0)

theorem balanced (jobs workers : Int) (hj : IntTy.usize.inRange jobs)
    (hw : IntTy.usize.inRange workers) (pos : 0 < workers) : Balanced jobs workers := by
  refine ⟨cut jobs workers, fun i => boundary_returns jobs workers i hj hw pos, ?_, ?_, ?_⟩
  · have := Int.tmod_nonneg workers hj.1
    simp [cut, Int.min_eq_left this]
  · have := Int.tmod_lt_of_pos jobs pos
    rw [cut, Int.min_eq_right (Int.le_of_lt this), Int.tdiv_mul_add_tmod]
  · intro i _ _
    simp only [cut, Int.mul_add, Int.mul_one]
    split <;> omega

end Shards
