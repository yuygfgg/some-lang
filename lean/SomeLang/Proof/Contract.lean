import SomeLang.Machine.Call

/-!
A call contract checks argument installation before it interprets the body.
A postcondition receives all outcomes, including errors and source aborts.
-/

namespace SomeLang.Proof

def Start (p : Program) (args : List Value) (pre : State → Prop) : Prop :=
  match init p p.entry args with
  | .running s => pre s
  | .stopped _ => False

def SafeFrom (p : Program) (post : Outcome → Prop) (s : State) : Prop :=
  ∀ fuel o, run p fuel (.running s) = .stopped o → post o

def TotalFrom (p : Program) (post : Outcome → Prop) (s : State) : Prop :=
  ∃ fuel o, run p fuel (.running s) = .stopped o ∧ post o

/-- Every finite execution that stops satisfies the outcome contract. -/
def Safe (p : Program) (args : List Value) (post : Outcome → Prop) : Prop :=
  Start p args (SafeFrom p post)

/-- The deterministic execution reaches an allowed outcome in finitely many steps. -/
def Total (p : Program) (args : List Value) (post : Outcome → Prop) : Prop :=
  Start p args (TotalFrom p post)

/-- A successful return excludes all faults, including source aborts.
Updates specify the final slot of each exclusive argument in parameter order. -/
def Returns (p : Program) (args : List Value) (v : Value) (updates : List Slot := []) : Prop :=
  Total p args (fun o => o = .returned v updates)

/-- The call must abort for the specified reason. A malformed call cannot satisfy it. -/
def Aborts (p : Program) (args : List Value) (reason : AbortReason) : Prop :=
  Total p args fun
    | .failed _ (.abort actual) => actual = reason
    | _ => False

variable {p : Program} {args : List Value} {post : Outcome → Prop} {v : Value}

/-- Extract the witness from a total contract. The returned value and
the exclusive updates can both depend on this witness. -/
theorem Returns.exists_of_total {α : Type} {property : α → Prop}
    {result : α → Value} {updates : α → List Slot}
    (h : Total p args (fun o => ∃ y, o = .returned (result y) (updates y) ∧ property y)) :
    ∃ y, property y ∧ Returns p args (result y) (updates y) := by
  unfold Returns Total Start at *
  cases initial : init p p.entry args <;> rw [initial] at h
  case stopped => exact False.elim h
  case running =>
    obtain ⟨fuel, o, stop, y, eq, ok⟩ := h
    exact ⟨y, ok, fuel, o, stop, eq⟩

theorem Start.intro {pre : State → Prop} {body : Body} {frame : Frame}
    (lookup : p.bodies[p.entry]? = some body)
    (enter : Machine.enter p.entry body args p.layouts = .ok frame)
    (valid : ∀ v ∈ args, v.valid)
    (verify : pre { frame }) : Start p args pre := by
  unfold Start
  rw [init_eq_running lookup valid enter]
  exact verify

theorem Start.map {pre pre' : State → Prop} (h : Start p args pre)
    (f : ∀ s, pre s → pre' s) : Start p args pre' := by
  unfold Start at *
  cases he : init p p.entry args with
  | running s => rw [he] at h; exact f s h
  | stopped => rw [he] at h; exact h

/-- A safety proof also establishes any weaker postcondition. -/
theorem Safe.mono {next : Outcome → Prop} (h : Safe p args post)
    (implies : ∀ o, post o → next o) : Safe p args next :=
  Start.map h fun _ safe n o stopped => implies o (safe n o stopped)

/-- Retain the same terminating execution when weakening its postcondition. -/
theorem Total.mono {next : Outcome → Prop} (h : Total p args post)
    (implies : ∀ o, post o → next o) : Total p args next := by
  refine Start.map h ?_
  rintro _ ⟨n, o, stopped, valid⟩
  exact ⟨n, o, stopped, implies o valid⟩

/-- A complete proof also excludes a forbidden stop in a shorter prefix. -/
theorem Total.safe (h : Total p args post) : Safe p args post := by
  refine Start.map h fun s hs n o stop => ?_
  obtain ⟨k, result, runResult, ok⟩ := hs
  rw [run_unique stop runResult]
  exact ok

/-- A concrete stopped run is enough to use a partial correctness theorem. -/
theorem Safe.result {k : Nat} {o : Outcome} (h : Safe p args post)
    (stop : execute p args k = .stopped o) : post o := by
  unfold Safe Start at h
  unfold execute at stop
  cases he : init p p.entry args <;> rw [he] at stop h
  · exact h k o stop
  · exact False.elim h

theorem Total.execute (h : Total p args post) :
    ∃ fuel o, SomeLang.execute p args fuel = .stopped o ∧ post o := by
  unfold Total Start at h
  unfold SomeLang.execute
  cases he : init p p.entry args with
  | stopped => rw [he] at h; exact False.elim h
  | running s =>
    simp only [he] at h
    exact h

/-- A theorem about the selected entry applies to the same body in a caller's program. -/
theorem Total.finishes {callee : Nat} {s : State}
    (h : Total { p with entry := callee } args post)
    (start : init p callee args = .running s) : ∃ o, Finishes p s o ∧ post o := by
  obtain ⟨fuel, o, stop, ok⟩ := h.execute
  change run { p with entry := callee } fuel (init p callee args) = .stopped o at stop
  rw [run_with_entry, start] at stop
  exact ⟨o, finishes_iff.mpr ⟨fuel, stop⟩, ok⟩

variable {updates : List Slot} {reason : AbortReason}

theorem Returns.execute (h : Returns p args v updates) :
    ∃ fuel, SomeLang.execute p args fuel = .stopped (.returned v updates) := by
  obtain ⟨n, _, stop, rfl⟩ := Total.execute h
  exact ⟨n, stop⟩

theorem Returns.finishes {callee : Nat} {s : State}
    (h : Returns { p with entry := callee } args v updates)
    (start : init p callee args = .running s) : Finishes p s (.returned v updates) := by
  obtain ⟨_, done, rfl⟩ := Total.finishes h start
  exact done

/-- Compose a direct call with the caller's continuation without rerunning the callee. -/
theorem Returns.resume {callee : Nat} {s : State} {caller : Caller} {frame : Frame}
    (h : Returns { p with entry := callee } args v updates)
    (start : init p callee args = .running s)
    (write : Machine.resume p.bodies caller v p.layouts updates = .ok frame)
    (older : List Caller) :
    ∃ n, 0 < n ∧
      run p n (.running (s.extend (caller :: older))) = .running ⟨frame, older⟩ :=
  (h.finishes start).resume write older

theorem Aborts.finishes {callee : Nat} {s : State}
    (h : Aborts { p with entry := callee } args reason)
    (start : init p callee args = .running s) :
    ∃ pc, Finishes p s (.failed pc (.abort reason)) := by
  obtain ⟨o, done, ok⟩ := Total.finishes h start
  split at ok
  · subst reason
    exact ⟨_, done⟩
  · contradiction

/-- A callee abort stops the caller at the same point without writing any result. -/
theorem Aborts.propagate {callee : Nat} {s : State}
    (h : Aborts { p with entry := callee } args reason)
    (start : init p callee args = .running s) (older : List Caller) :
    ∃ pc, Finishes p (s.extend older) (.failed pc (.abort reason)) := by
  obtain ⟨pc, done⟩ := h.finishes start
  exact ⟨pc, done.propagate older⟩

end SomeLang.Proof
