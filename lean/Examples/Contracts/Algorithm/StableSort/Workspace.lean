import Examples.Contracts.Algorithm.StableSort.IndexSlices

/-! The permutation buffer starts empty. Each growth doubles its capacity
unless the first push requires the initial element. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort.Workspace

/-- Required capacity after n pushes, before the machine checks the limit. -/
def capacity : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let cap := capacity n
    if n < cap then cap else max 1 (2 * cap)

theorem capacity_bound (n : Nat) : n ≤ capacity n ∧ capacity n ≤ 2 * n := by
  induction n with
  | zero => simp [capacity]
  | succ n ih =>
    rw [capacity]
    dsimp only
    split <;> omega

/-- Every push up to and including the 2^63-th fits a 64-bit capacity. -/
theorem capacity_fits {n : Nat} (within : n ≤ 2^63) : capacity n < 2^64 := by
  induction n with
  | zero => simp [capacity]
  | succ n ih =>
    have before := ih (by omega)
    have fit := (capacity_bound n).1
    rw [capacity]
    dsimp only
    split <;> omega

theorem push_valid {ds : List Nat} {i : Nat}
    (valid : ValidIndices ds) (inside : IntTy.usize.inRange i) :
    (ds ++ [i]).length = ds.length + 1 ∧ ValidIndices (ds ++ [i]) := by
  refine ⟨by simp, ?_⟩
  intro j mem
  rcases List.mem_append.mp mem with old | last
  · exact valid j old
  · rwa [List.mem_singleton.mp last]

end SomeLang.Examples.Contracts.Algorithm.StableSort.Workspace
