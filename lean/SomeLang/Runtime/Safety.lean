import SomeLang.Runtime.Trace

/-! Runtime safety is independent of the truth of any source assertion. -/

namespace SomeLang.Runtime

/-- A source abort, a failed assertion and a stalled computation are
possible language outcomes. An internal runtime fault needs a separate
safety argument. -/
def validStop : Outcome → Bool
  | .returned .. | .failed _ (.abort _) | .failed _ .stalled
  | .failed _ (.assertionFailed _) => true
  | .failed .. => false

def ValidStep : Status → Prop
  | .stopped o => validStop o = true
  | .running _ => True

def ValidExecution (initial : State) : Prop :=
  ∀ s, Reachable initial s → ∀ choice, LegalChoice s choice → ValidStep (step s choice)

/-- Every legal prefix respects the stop condition. This property
requires no fairness assumption on the rest of the schedule. -/
theorem ValidExecution.trace_valid {s : State} {σ : Schedule}
    (valid : ValidExecution s) (legal : Legal s σ) (n : Nat) :
    ValidStep (trace s σ n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [trace]
    cases seen : trace s σ n with
    | running u => exact valid u (legal.reachable seen) _ (legal n _ seen)
    | stopped => rw [seen] at ih; exact ih

end SomeLang.Runtime
