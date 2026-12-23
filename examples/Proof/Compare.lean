import SomeLang

/-!
The example compares two bytes in the caller's live state. Plain limits
the callback to an empty capture and the program to a graph without
resources or custom destructors. Refines compares its behavior with a
named reference function.
-/

namespace Comparison
open SomeLang SomeLang.Runtime

@[some_law "less: fn(&u8, &u8) -> bool"]
def Plain (op : Law.Operation) : Prop :=
  op.program.resources = [] ∧ op.program.destructors = [] ∧
    ∃ c, op.environment = some c ∧ op.program.layouts[c.layout]? = some (.callable [[]])

-- Use the reference function in the ordinary closure calling convention.
def adapter (layout target : Nat) : Body where
  entry := 0
  returnLocal := 3
  locals := [⟨.exclusive (.aggregate layout), .parameter⟩, ⟨.shared (.int .u8), .parameter⟩,
    ⟨.shared (.int .u8), .parameter⟩, ⟨.bool, .returnValue⟩]
  blocks := [⟨[.storageLive 0, .storageLive 1, .storageLive 2, .storageLive 3],
    .call (.direct target) [.local 1, .local 2] 3 1⟩, ⟨[], .ret⟩]

def baseline (op reference : Law.Operation) (c : Law.Closure) : Program :=
  { op.program with bodies := op.program.bodies.set op.body (adapter c.layout reference.body) }

/-- The implementation can take a different number of steps. Where the
reference call returns, the actual call must restore the same caller state
and store, including the result and all effects. -/
@[some_law "less: fn(&u8, &u8) -> bool, reference: fn(&u8, &u8) -> bool"]
def Refines (op reference : Law.Operation) : Prop :=
  ∃ c, op.environment = some c ∧ reference.environment = none ∧
    ∀ body site (s t : State),
      s.program = op.program →
      t.program = baseline op reference c →
      Assertion.Call body site op.body {s with program := baseline op reference c} t →
      Assertion.Call body site op.body s {t with program := op.program}

end Comparison
