import SomeLang.Machine.Step

/-!
Use `step` for one instruction. Use `run` to resume a state with an instruction
allowance. A running result means the allowance ran out before a stop.
-/

namespace SomeLang

/-- Run at most the specified number of operations and terminators. -/
def run (p : Program) : Nat → Status → Status
  | 0, s => s
  | _ + 1, .stopped o => .stopped o
  | k + 1, .running s => run p k (step p s)

/-- Apply the selected function to host arguments and execute up to `fuel` instructions. -/
def execute (p : Program) (args : List Value) (fuel : Nat) : Status :=
  run p fuel (init p p.entry args)

@[simp] theorem run_zero (p : Program) (s : Status) : run p 0 s = s := rfl

theorem run_one (p : Program) (s : State) : run p 1 (.running s) = step p s := rfl

@[simp] theorem run_stopped (p : Program) (k : Nat) (o : Outcome) :
    run p k (.stopped o) = .stopped o := by cases k <;> rfl

theorem run_succ (p : Program) (k : Nat) (s : State) :
    run p (k + 1) (.running s) = run p k (step p s) := rfl

/-- Compose execution segments without unfolding either segment. -/
theorem run_add (p : Program) (j k : Nat) (s : Status) :
    run p (j + k) s = run p k (run p j s) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    cases s with
    | stopped => simp
    | running s => rw [Nat.succ_add, run_succ, run_succ p j, ih]

/-- Once execution stops, increasing the allowance cannot change the outcome. -/
theorem run_stable {p : Program} {s : Status} {j k : Nat} {o : Outcome}
    (h : run p j s = .stopped o) (le : j ≤ k) : run p k s = .stopped o := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, h, run_stopped]

theorem run_unique {p : Program} {s : Status} {j k : Nat} {o₁ o₂ : Outcome}
    (left : run p j s = .stopped o₁) (right : run p k s = .stopped o₂) : o₁ = o₂ := by
  cases Nat.le_total j k with
  | inl h => exact Status.stopped.inj ((run_stable left h).symm.trans right)
  | inr h => exact Status.stopped.inj (left.symm.trans (run_stable right h))

/-- Zero or more transitions between running states. -/
inductive Reachable (p : Program) (s : State) : State → Prop where
  | refl : Reachable p s s
  | next {t u} : Reachable p s t → step p t = .running u → Reachable p s u

/-- Execution reaches a final instruction, which produces the outcome. -/
def Finishes (p : Program) (s : State) (o : Outcome) : Prop :=
  ∃ t, Reachable p s t ∧ step p t = .stopped o

theorem run_spec (p : Program) (s : State) (k : Nat) :
    match run p k (.running s) with
    | .running t => Reachable p s t
    | .stopped o => Finishes p s o := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [run_add]
    cases h : run p k (.running s) with
    | stopped o =>
      rw [h] at ih
      exact ih
    | running t =>
      rw [h] at ih
      rw [run_one]
      cases hstep : step p t with
      | running u => exact Reachable.next ih hstep
      | stopped o => exact ⟨t, ih, hstep⟩

theorem reachable_iff {p : Program} {s t : State} :
    Reachable p s t ↔ ∃ k, run p k (.running s) = .running t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | next _ h ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rw [run_add, hk, run_one, h]⟩
  · rintro ⟨k, hk⟩
    have h := run_spec p s k
    rw [hk] at h
    exact h

theorem finishes_iff {p : Program} {s : State} {o : Outcome} :
    Finishes p s o ↔ ∃ k, run p k (.running s) = .stopped o := by
  constructor
  · rintro ⟨t, hr, hs⟩
    obtain ⟨k, hk⟩ := reachable_iff.mp hr
    exact ⟨k + 1, by rw [run_add, hk, run_one, hs]⟩
  · rintro ⟨k, hk⟩
    have h := run_spec p s k
    rw [hk] at h
    exact h

private def collect (p : Program) : Nat → Status → List State → List State × Status
  | 0, s, acc => (acc.reverse, s)
  | _ + 1, .stopped o, acc => (acc.reverse, .stopped o)
  | k + 1, .running s, acc => collect p k (step p s) (s :: acc)

/-- Record the state before each executed instruction and return the final status. -/
def runTrace (p : Program) (fuel : Nat) (s : Status) : List State × Status :=
  collect p fuel s []

private theorem collect_spec (p : Program) (k : Nat) (s : Status) (acc : List State) :
    collect p k s acc = (acc.reverse ++ (runTrace p k s).1, run p k s) := by
  induction k generalizing s acc with
  | zero => simp [collect, runTrace]
  | succ k ih =>
    cases s with
    | stopped o => simp [collect, runTrace]
    | running s =>
      rw [runTrace, collect, collect, ih, ih _ [s], run_succ]
      simp

@[simp] theorem runTrace_result (p : Program) (k : Nat) (s : Status) :
    (runTrace p k s).2 = run p k s := congrArg Prod.snd (collect_spec p k s [])

def Status.state? : Status → Option State
  | .running s => some s
  | .stopped _ => none

/-- Each observation agrees with a resumed prefix, including the last pre-stop point. -/
theorem runTrace_get? (p : Program) (k : Nat) (s : Status) (i : Nat) :
    (runTrace p k s).1[i]? = if i < k then (run p i s).state? else none := by
  induction k generalizing s i with
  | zero => simp [runTrace, collect]
  | succ k ih =>
    cases s with
    | stopped o => simp [runTrace, collect, Status.state?]
    | running s =>
      rw [runTrace, collect, collect_spec]
      cases i with
      | zero => simp [Status.state?]
      | succ i => simpa [run_succ] using ih (step p s) i

end SomeLang
