import SomeLang.Proof.Contract

/-!
Cutpoint rules for a deterministic program. A segment must make positive
progress. A forbidden stop is visible at every later instruction allowance.
-/

namespace SomeLang.Proof

/-- Execute a nonempty segment. Reach a new invariant or satisfy the postcondition. -/
def Advance (p : Program) (s : State) (post : Outcome → Prop) (next : State → Prop) : Prop :=
  ∃ n, 0 < n ∧
    match run p n (.running s) with
    | .running t => next t
    | .stopped o => post o

variable {p : Program} {post : Outcome → Prop} {α : Type}
    {s : State} {next : State → Prop}

/-- Append a proof for each possible destination of a finite segment. -/
theorem Advance.total (h : Advance p s post next)
    (finish : ∀ t, next t → TotalFrom p post t) : TotalFrom p post s := by
  obtain ⟨n, _, ok⟩ := h
  cases result : run p n (.running s) with
  | stopped o =>
    rw [result] at ok
    exact ⟨n, o, result, ok⟩
  | running t =>
    rw [result] at ok
    obtain ⟨k, o, hrun, good⟩ := finish t ok
    exact ⟨n + k, o, by rw [run_add, result, hrun], good⟩

/-- Safety needs no variant. Induct on the length of the observed prefix. -/
theorem safe_of_cuts (inv : α → State → Prop)
    (entry : Advance p s post (fun t => ∃ x, inv x t))
    (preserve : ∀ x t, inv x t → Advance p t post (fun u => ∃ y, inv y u)) :
    SafeFrom p post s := by
  intro fuel o stop
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    obtain ⟨n, pos, ok⟩ := entry
    by_cases short : fuel ≤ n
    · rw [run_stable stop short] at ok
      exact ok
    · rw [show fuel = n + (fuel - n) by omega, run_add] at stop
      cases result : run p n (.running s) with
      | stopped r =>
        rw [result] at ok
        rw [result, run_stopped] at stop
        cases stop
        exact ok
      | running t =>
        rw [result] at ok stop
        obtain ⟨x, valid⟩ := ok
        exact ih (fuel - n) (by omega) (preserve x t valid) stop

/-- A strictly decreasing natural measure excludes divergence between cuts. -/
theorem total_of_cuts (inv : α → State → Prop) (rank : α → Nat)
    (entry : Advance p s post (fun t => ∃ x, inv x t))
    (decrease : ∀ x t, inv x t →
      Advance p t post (fun u => ∃ y, inv y u ∧ rank y < rank x)) :
    TotalFrom p post s := by
  apply entry.total
  rintro t ⟨x, valid⟩
  generalize h : rank x = n
  induction n using Nat.strongRecOn generalizing x t with
  | ind n ih =>
    apply (decrease x t valid).total
    rintro u ⟨y, kept, smaller⟩
    exact ih (rank y) (by omega) u y kept rfl

end SomeLang.Proof
