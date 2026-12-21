import SomeLang.Runtime.Assertion.Segment

/-!
Evaluate one visit in the real machine. The checker stops at the result
before executing the continuation. A scheduling choice, a timeout or a
stop before the result leaves this proof rule inapplicable.
-/

namespace SomeLang.Runtime.Assertion

variable {body site activation fuel : Nat} {s : State} {choice : Option Nat} {value : Bool}

def evaluate (body site activation : Nat) : Nat → State → Option Bool
  | 0, _ => none
  | n + 1, s =>
    if s.extra.ready.toList.isEmpty then
      let e := event body site s none
      if e.activation? == some activation then
        match e with
        | .result _ value => some value
        | _ => none
      else
        match step s with
        | .running t => evaluate body site activation n t
        | .stopped _ => none
    else none

theorem EvaluatesTo.ofEvaluation (computed : evaluate body site activation fuel s = some value) :
    EvaluatesTo body site activation s value := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [evaluate] at computed
    split at computed
    · rename_i alone
      apply EvaluatesTo.ofStep
      intro c legal
      obtain ⟨move, seen⟩ := soleChoice (body := body) (site := site) alone legal
      rw [move, seen]
      dsimp only at computed
      split at computed
      · rename_i same
        split at computed <;> try contradiction
        rename_i observed
        rw [observed] at same
        simp only [Event.activation?, beq_iff_eq, Option.some.injEq] at same
        cases computed
        exact .inl (by rw [observed, same])
      · rename_i other
        split at computed
        · rename_i u go
          exact .inr ⟨by simpa using other, u, go, ih computed⟩
        · contradiction
    · contradiction

/-- Start at the chosen dispatch. The bound counts steps after the marker. -/
def valueAt (body site : Nat) (s : State) (choice : Option Nat) (fuel : Nat) : Option Bool :=
  match event body site s choice with
  | .start id =>
    match step s choice with
    | .running t => evaluate body site id fuel t
    | .stopped _ => none
  | _ => none

/-- A computed value leaves exactly the Boolean equality to prove. This
rule proves one visit. The caller still has to cover all reachable starts. -/
theorem accepted_iff_value (computed : valueAt body site s choice fuel = some value) :
    Accepted body site s choice ↔ value = true := by
  unfold valueAt at computed
  split at computed <;> try contradiction
  rename_i id start
  split at computed <;> try contradiction
  rename_i t move
  have result := EvaluatesTo.ofEvaluation computed
  constructor
  · intro valid
    obtain ⟨_, moved, must⟩ := valid id start
    cases move.symm.trans moved
    exact result.unique must
  · intro eq activation observed
    cases start.symm.trans observed
    subst value
    exact ⟨t, move, result⟩

end SomeLang.Runtime.Assertion
