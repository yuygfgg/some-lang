import SomeLang.Runtime

/-!
Observe one entry with fresh inputs, the default scheduler and the default
foreign world. A statement about this run cannot replace a call in a
different store. Use Runtime.Assertion.Call for a call in a running program.
-/

namespace SomeLang.Proof

/-- A complete result includes all exclusive inputs in parameter order. -/
def Returns (p : Program) (args : List Value) (v : Value) (updates : List Slot := []) : Prop :=
  ∃ fuel, execute p args fuel = .stopped (.returned v updates)

def Aborts (p : Program) (args : List Value) (reason : AbortReason) : Prop :=
  ∃ fuel pc, execute p args fuel = .stopped (.failed pc (.abort reason))

/-- The runtime must accept the inputs. A result that the observer cannot
represent does not establish the postcondition. -/
def Total (p : Program) (args : List Value) (post : Outcome → Prop) : Prop :=
  ∃ s, Runtime.init p args = .running s ∧
    ∃ n o, (Runtime.run n (.running s)).observe = .stopped o ∧ post o

def Safe (p : Program) (args : List Value) (post : Outcome → Prop) : Prop :=
  ∃ s, Runtime.init p args = .running s ∧
    ∀ n result, Runtime.run n (.running s) = .stopped result →
      ∃ o, result.erase = .ok o ∧ post o

variable {p : Program} {args : List Value} {v : Value} {updates : List Slot}
  {post : Outcome → Prop} {reason : AbortReason} {n m : Nat} {o : Outcome}

theorem Returns.execute (h : Returns p args v updates) :
    ∃ n, SomeLang.execute p args n = .stopped (.returned v updates) := h

theorem Total.execute (h : Total p args post) :
    ∃ n o, SomeLang.execute p args n = .stopped o ∧ post o := by
  obtain ⟨s, start, k, result, stop, valid⟩ := h
  exact ⟨k, result, by rw [SomeLang.execute, Runtime.execute, start, stop], valid⟩

theorem Total.mono {next : Outcome → Prop} (h : Total p args post)
    (implies : ∀ o, post o → next o) : Total p args next := by
  obtain ⟨s, start, k, result, stop, valid⟩ := h
  exact ⟨s, start, k, result, stop, implies _ valid⟩

private theorem unique {s : Runtime.Status} {x y : Runtime.Outcome}
    (a : Runtime.run n s = .stopped x) (b : Runtime.run m s = .stopped y) : x = y := by
  have eq : Runtime.run (n + m) s = Runtime.run (m + n) s := by rw [Nat.add_comm]
  rw [Runtime.run_add, Runtime.run_add m, a, b, Runtime.run_stopped, Runtime.run_stopped] at eq
  exact Runtime.Status.stopped.inj eq

theorem Total.safe (h : Total p args post) : Safe p args post := by
  obtain ⟨s, start, k, o, seen, valid⟩ := h
  refine ⟨s, start, ?_⟩
  intro n result stop
  cases finish : Runtime.run k (.running s) with
  | running => rw [finish] at seen; contradiction
  | stopped out =>
    rw [finish, Runtime.Status.observe] at seen
    rw [unique stop finish]
    split at seen
    · cases seen
      exact ⟨_, by assumption, valid⟩
    · contradiction

theorem Safe.result (h : Safe p args post) (stop : execute p args n = .stopped o) : post o := by
  obtain ⟨s, start, safe⟩ := h
  rw [execute, Runtime.execute, start] at stop
  cases done : Runtime.run n (.running s) with
  | running => rw [done] at stop; contradiction
  | stopped out =>
    obtain ⟨_, observed, valid⟩ := safe _ _ done
    rw [done, Runtime.Status.observe, observed] at stop
    cases stop
    exact valid

theorem Returns.safe (h : Returns p args v updates) :
    Safe p args (· = .returned v updates) := by
  obtain ⟨n, stop⟩ := h
  apply Total.safe
  rw [SomeLang.execute, Runtime.execute] at stop
  unfold Runtime.init at *
  split at stop
  · rename_i s start
    refine ⟨s, ?_, n, _, stop, rfl⟩
    rw [Runtime.init, start]
  · cases n <;> cases stop

end SomeLang.Proof
