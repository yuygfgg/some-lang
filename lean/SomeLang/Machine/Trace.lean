import SomeLang.Machine

/-!
A trace lists the active states before each instruction. Its length counts
the instructions executed, including a failing or returning instruction.
-/

namespace SomeLang

variable {p : Program} {fuel i : Nat} {start : Status} {s t : State} {o : Outcome}

theorem runTrace_observed :
    (runTrace p fuel start).1[i]? = some s ↔ i < fuel ∧ run p i start = .running s := by
  rw [runTrace_get?]
  cases run p i start <;> by_cases h : i < fuel <;> simp [h, Status.state?]

/-- Every pair of consecutive observations is an actual machine step. -/
theorem runTrace_step
    (before : (runTrace p fuel start).1[i]? = some s)
    (after : (runTrace p fuel start).1[i + 1]? = some t) :
    step p s = .running t := by
  have next := (runTrace_observed.mp after).2
  rw [run_add, (runTrace_observed.mp before).2, run_one] at next
  exact next

theorem runTrace_prefix {k : Nat} (le : k ≤ fuel) (p : Program) (start : Status) :
    (runTrace p k start).1 = (runTrace p fuel start).1.take k := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, runTrace_get?, runTrace_get?]
  by_cases h : j < k
  · simp [h, Nat.lt_of_lt_of_le h le]
  · simp [h]

theorem runTrace_length_le (p : Program) (fuel : Nat) (start : Status) :
    (runTrace p fuel start).1.length ≤ fuel := by
  apply List.getElem?_eq_none_iff.mp
  simp [runTrace_get?]

/-- A trace cannot include an instruction after the first stop. -/
theorem runTrace_length_le_stop (h : run p i start = .stopped o) (fuel : Nat) :
    (runTrace p fuel start).1.length ≤ i := by
  apply List.getElem?_eq_none_iff.mp
  simp [runTrace_get?, h, Status.state?]

/-- Replaying exactly as many steps as the trace contains gives its result. -/
theorem runTrace_replay (p : Program) (fuel : Nat) (start : Status) :
    run p (runTrace p fuel start).1.length start = (runTrace p fuel start).2 := by
  rw [runTrace_result]
  rcases Nat.eq_or_lt_of_le (runTrace_length_le p fuel start) with same | shorter
  · rw [same]
  cases h : run p (runTrace p fuel start).1.length start with
  | stopped => exact (run_stable h (Nat.le_of_lt shorter)).symm
  | running s =>
    have impossible := runTrace_observed.mpr ⟨shorter, h⟩
    simp at impossible

/-- The last observation before a stop records the exact return or failure. -/
theorem runTrace_last
    (last : (runTrace p fuel start).1[i]? = some s)
    (endIndex : (runTrace p fuel start).1.length = i + 1)
    (stop : (runTrace p fuel start).2 = .stopped o) : step p s = .stopped o := by
  have replay := runTrace_replay p fuel start
  rw [endIndex, run_add, (runTrace_observed.mp last).2, run_one, stop] at replay
  exact replay

theorem runTrace_used_all (h : run p fuel start = .running s) :
    (runTrace p fuel start).1.length = fuel := by
  rcases Nat.eq_or_lt_of_le (runTrace_length_le p fuel start) with same | shorter
  · exact same
  have replay := runTrace_replay p fuel start
  rw [runTrace_result, h] at replay
  have impossible := runTrace_observed.mpr ⟨shorter, replay⟩
  simp at impossible

end SomeLang
