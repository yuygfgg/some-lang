import SomeLang.Machine

/-!
Direct-call composition. A callee executes independently of the suspended
callers below its stack. The caller must still accept the returned value.
-/

namespace SomeLang

/-- Selecting another entry in the same program leaves execution unchanged. -/
@[simp] theorem run_with_entry (p : Program) (entry fuel : Nat) (s : Status) :
    run { p with entry } fuel s = run p fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | stopped => rfl
    | running s => exact ih (step p s)

/-- Append older callers below this state. The most recent caller is first. -/
def State.extend (s : State) (older : List Caller) : State :=
  { s with stack := s.stack ++ older }

private def extendStep (p : Program) (pc : Point) (older : List Caller) : Status → Status
  | .running t => .running (t.extend older)
  | .stopped (.returned v updates) => Machine.finish p.bodies p.layouts pc older v updates
  | .stopped (.failed point e) => .stopped (.failed point e)

private theorem step_extend (p : Program) (s : State) (older : List Caller) :
    step p (s.extend older) = extendStep p s.frame.point older (step p s) := by
  unfold step State.extend
  cases h : Machine.transition p.bodies p.layouts s.frame with
  | error => rfl
  | ok action =>
    cases action with
    | next | call => rfl
    | ret v updates =>
      cases hs : s.stack with
      | nil => rfl
      | cons c rest =>
        simp only [List.cons_append, Machine.dispatch, Machine.finish]
        cases Machine.resume p.bodies c v p.layouts updates <;> rfl

variable {p : Program} {s t : State} {k : Nat}

/-- The same number of instructions reaches the same frame with the extra callers. -/
theorem run_extend (h : run p k (.running s) = .running t) (older : List Caller) :
    run p k (.running (s.extend older)) = .running (t.extend older) := by
  induction k generalizing s with
  | zero => cases Status.running.inj h; rfl
  | succ k ih =>
    rw [run_succ] at h ⊢
    rw [step_extend]
    cases hs : step p s with
    | stopped o => simp [hs] at h
    | running u =>
      rw [hs] at h
      exact ih h

theorem Reachable.extend (h : Reachable p s t) (older : List Caller) :
    Reachable p (s.extend older) (t.extend older) := by
  obtain ⟨n, hn⟩ := reachable_iff.mp h
  exact reachable_iff.mpr ⟨n, run_extend hn older⟩

/-- A failure never resumes a caller. Its source point stays in the callee. -/
theorem Finishes.propagate {pc : Point} {e : Fault}
    (h : Finishes p s (.failed pc e)) (older : List Caller) :
    Finishes p (s.extend older) (.failed pc e) := by
  obtain ⟨t, reachable, stop⟩ := h
  refine ⟨t.extend older, reachable.extend older, ?_⟩
  rw [step_extend, stop]
  rfl

/-- A successful return resumes its caller after a positive number of steps.
The caller's destination, continuation and other slots are checked by `resume`. -/
theorem Finishes.resume {v : Value} {updates : List Slot} {caller : Caller} {frame : Frame}
    (h : Finishes p s (.returned v updates))
    (write : Machine.resume p.bodies caller v p.layouts updates = .ok frame)
    (older : List Caller) :
    ∃ n, 0 < n ∧
      run p n (.running (s.extend (caller :: older))) = .running ⟨frame, older⟩ := by
  obtain ⟨t, reachable, stop⟩ := h
  obtain ⟨n, hn⟩ := reachable_iff.mp reachable
  refine ⟨n + 1, Nat.zero_lt_succ _, ?_⟩
  rw [run_add, run_extend hn, run_one, step_extend, stop]
  simp only [extendStep, Machine.finish, write]

end SomeLang
