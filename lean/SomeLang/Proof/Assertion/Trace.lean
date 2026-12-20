import SomeLang.Machine

/-!
A reached assertion must finish its own evaluation. The interpreter can
stop or run forever before a visit, or after a successful check. A failure,
early return or infinite computation during the evaluation cannot discharge
the obligation.
-/

namespace SomeLang.Proof
namespace Assertion

inductive Event where
  | start | passed | other
  deriving DecidableEq, Repr

/-- The check reads the operand that MIR has already computed. -/
def event (p : Program) (site : Nat) (s : State) : Event :=
  let f := s.frame
  if f.body != p.entry then .other else
  match p.bodies[f.body]? with
  | none => .other
  | some body =>
    match body.blocks[f.block]?.bind (fun block => block.ops[f.operation]?) with
    | some (.proofStart id) => if id == site then .start else .other
    | some (.proofAssert id condition) =>
      if id != site then .other else
      match Machine.operand body.forExecution f.locals condition p.layouts with
      | .ok (.bool b) => if b then .passed else .other
      | _ => .other
    | _ => .other

/-- The site must exist even if the source statement is unreachable. -/
def existsStart (p : Program) (site : Nat) : Bool :=
  p.bodies[p.entry]?.any fun body => body.blocks.any fun block =>
    block.ops.any fun
      | .proofStart id => id == site
      | _ => false

/-- A finite execution to the matching true check. Returning from this
activation would cross below its depth. Revisiting the same start at that
depth would begin a different evaluation. -/
inductive Pending (p : Program) (site depth : Nat) : State → Prop
  | hit {s} (same : s.stack.length = depth) (success : event p site s = .passed) :
      Pending p site depth s
  | more {s t} (active : depth ≤ s.stack.length)
      (fresh : s.stack.length = depth → event p site s ≠ .start)
      (advance : step p s = .running t) (rest : Pending p site depth t) :
      Pending p site depth s

/-- Every visit starts a new finite obligation, including visits in recursive calls. -/
def Accepted (p : Program) (site : Nat) (s : State) : Prop :=
  event p site s = .start →
    ∃ t, step p s = .running t ∧ Pending p site s.stack.length t

def Visits (p : Program) (site : Nat) (initial : State) : Prop :=
  ∀ s, Reachable p initial s → Accepted p site s

variable {p : Program} {site depth : Nat} {s t : State}

-- The interpreter either pushes one caller, pops one caller or leaves
-- the stack unchanged. Nothing can replace an activation at the same depth.
private theorem sameCallers (advance : step p s = .running t)
    (before : depth ≤ s.stack.length) (after : depth ≤ t.stack.length) :
    t.stack.drop (t.stack.length - depth) = s.stack.drop (s.stack.length - depth) := by
  unfold step at advance
  cases moved : Machine.transition p.bodies p.layouts s.frame with
  | error => rw [moved] at advance; contradiction
  | ok act =>
    rw [moved] at advance
    cases act with
    | next => cases advance; rfl
    | call =>
      cases advance
      simp [Nat.succ_sub before]
    | ret v updates =>
      cases stack : s.stack with
      | nil => simp [Machine.dispatch, Machine.finish, stack] at advance
      | cons c older =>
        simp only [Machine.dispatch, Machine.finish, stack] at advance
        cases restored : Machine.resume p.bodies c v p.layouts updates <;> rw [restored] at advance
        · contradiction
        cases advance
        change depth ≤ older.length at after
        simp [Nat.succ_sub after]

private theorem Pending.active (h : Pending p site depth s) : depth ≤ s.stack.length := by
  cases h with
  | hit same _ => exact Nat.le_of_eq same.symm
  | more kept _ _ _ => exact kept

theorem Pending.reaches (h : Pending p site depth s) :
    ∃ k t, run p k (.running s) = .running t ∧ t.stack = s.stack.drop (s.stack.length - depth) ∧
      event p site t = .passed := by
  induction h with
  | hit same success => exact ⟨0, _, rfl, by simp [same], success⟩
  | more kept _ advance rest ih =>
    obtain ⟨k, t, stop, same, success⟩ := ih
    exact ⟨k + 1, t, by rw [run_succ, advance, stop],
      same.trans (sameCallers advance kept rest.active), success⟩

theorem Accepted.reaches (h : Accepted p site s) (start : event p site s = .start) :
    ∃ k t, 0 < k ∧ run p k (.running s) = .running t ∧ t.stack = s.stack ∧
      event p site t = .passed := by
  obtain ⟨_, advance, rest⟩ := h start
  obtain ⟨k, t, stop, same, success⟩ := rest.reaches
  have callers := sameCallers advance (Nat.le_refl _) rest.active
  simp only [Nat.sub_self, List.drop_zero] at callers
  exact ⟨k + 1, t, by omega, by rw [run_succ, advance, stop], same.trans callers, success⟩

end Assertion

/-- For every legal entry and every reachable start, the corresponding
evaluation finishes in the same activation and its Boolean result is true. -/
def AssertionHolds (p : Program) (site : Nat) : Prop :=
  Assertion.existsStart p site = true ∧
    ∀ args initial, init p p.entry args = .running initial → Assertion.Visits p site initial

end SomeLang.Proof
