import SomeLang.Runtime.Step

/-! Legal schedules and finite execution prefixes of the heap runtime. -/

namespace SomeLang.Runtime

def LegalChoice (s : State) : Option Nat → Prop
  | none => True
  | some id => id ∈ s.extra.runnable

inductive Reachable (initial : State) : State → Prop
  | refl : Reachable initial initial
  | next {s t choice} (before : Reachable initial s) (legal : LegalChoice s choice)
      (move : step s choice = .running t) : Reachable initial t

abbrev Schedule := Nat → Option Nat

def trace (s : State) (σ : Schedule) : Nat → Status
  | 0 => .running s
  | n + 1 =>
    match trace s σ n with
    | .running t => step t (σ n)
    | .stopped o => .stopped o

def Legal (s : State) (σ : Schedule) : Prop :=
  ∀ n t, trace s σ n = .running t → LegalChoice t (σ n)

/-- A task that remains runnable must eventually execute an instruction.
A stopped run cannot starve a task. In particular no abort or deadlock
can be excluded on fairness grounds. -/
def WeaklyFair (s : State) (σ : Schedule) : Prop :=
  ∀ id n, (∀ j ≥ n, ∃ t, trace s σ j = .running t ∧ id ∈ t.extra.runnable) →
    ∃ j ≥ n, ∃ t, trace s σ j = .running t ∧ (σ j).getD t.extra.current = id

/-- Explicitly include every finite schedule followed by round-robin. -/
def Fair (s : State) (σ : Schedule) : Prop :=
  WeaklyFair s σ ∨ ∃ n, ∀ j ≥ n, σ j = none

variable {s t : State} {σ : Schedule}

def Schedule.tail (σ : Schedule) : Schedule := fun i => σ (i + 1)

theorem trace_tail (move : step s (σ 0) = .running t) (n : Nat) :
    trace s σ (n + 1) = trace t σ.tail n := by
  induction n with
  | zero => exact move
  | succ n ih => rw [trace, ih, trace]; rfl

theorem Legal.tail (h : Legal s σ) (move : step s (σ 0) = .running t) :
    Legal t σ.tail := by
  intro n u reached
  exact h (n + 1) u ((trace_tail move n).trans reached)

theorem Legal.reachable (legal : Legal s σ) {n : Nat} (atStep : trace s σ n = .running t) :
    Reachable s t := by
  induction n generalizing t with
  | zero =>
    simp [trace] at atStep
    exact atStep ▸ .refl
  | succ n ih =>
    rw [trace] at atStep
    cases seen : trace s σ n <;> rw [seen] at atStep
    · exact .next (ih seen) (legal n _ seen) atStep
    · contradiction

theorem trace_default (s : State) (n : Nat) :
    trace s (fun _ => none) n = run n (.running s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, ih, run_add]
    cases run n (.running s) <;> rfl

theorem Fair.tail (h : Fair s σ) (move : step s (σ 0) = .running t) :
    Fair t σ.tail := by
  rcases h with weak | ⟨n, defaults⟩
  · left
    intro id n runnable
    have always : ∀ j ≥ n + 1, ∃ u, trace s σ j = .running u ∧ id ∈ u.extra.runnable := by
      rintro (_ | j) hj
      · omega
      rw [trace_tail move]
      exact runnable j (by omega)
    obtain ⟨j, hj, u, reached, selected⟩ := weak id (n + 1) always
    cases j with
    | zero => omega
    | succ j =>
      rw [trace_tail move] at reached
      exact ⟨j, by omega, u, reached, selected⟩
  · exact .inr ⟨n, fun j hj => defaults (j + 1) (by omega)⟩

theorem Reachable.trans {u : State} (first : Reachable s t) (last : Reachable t u) :
    Reachable s u := by
  induction last with
  | refl => exact first
  | next _ legal move ih => exact .next ih legal move

theorem Reachable.ofRun {n : Nat} (moved : run n (.running s) = .running t) : Reachable s t :=
  Legal.reachable (σ := fun _ => none) (fun _ _ _ => trivial) ((trace_default s n).trans moved)

end SomeLang.Runtime
