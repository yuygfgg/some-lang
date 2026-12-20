import SomeLang.Proof.Assertion.Region
import SomeLang.Proof.Plan

/-!
Scan each executed instruction for a selected assertion. A cut discharges
the current segment only when no assertion is pending. The surrounding
loop does not need a termination argument.
-/

namespace SomeLang.Proof.Assertion

private inductive Checked (p : Program) (site : Nat) (cut : State → Prop) : State → Prop
  | stop {s o} (here : Accepted p site s) (done : step p s = .stopped o) :
      Checked p site cut s
  | boundary {s t} (here : Accepted p site s) (advance : step p s = .running t) (atCut : cut t) :
      Checked p site cut s
  | more {s t} (here : Accepted p site s) (advance : step p s = .running t)
      (rest : Checked p site cut t) : Checked p site cut s

variable {p : Program} {site n : Nat} {cut : State → Prop} {s : State}

private theorem Checked.visits (start : Checked p site cut s)
    (back : ∀ t, cut t → Checked p site cut t ∨ Visits p site t) : Visits p site s := by
  intro t reachable
  obtain ⟨k, path⟩ := reachable_iff.mp reachable
  clear reachable
  induction k generalizing s with
  | zero =>
    cases Status.running.inj path
    cases start <;> assumption
  | succ k ih =>
    rw [run_succ] at path
    cases start with
    | stop _ done => rw [done, run_stopped] at path; contradiction
    | boundary _ advance reached =>
      rw [advance] at path
      rcases back _ reached with checked | safe
      · exact ih checked path
      · exact safe _ (reachable_iff.mpr ⟨k, path⟩)
    | more _ advance rest => rw [advance] at path; exact ih rest path

-- The outer option reports an invalid boundary. The inner option records
-- the activation depth of an evaluation in progress. A second start during
-- this evaluation needs a separate proof of the recursive call.
private def track (e : Event) (depth : Nat) : Option Nat → Option (Option Nat)
  | none => some (if e = .start then some depth else none)
  | some d =>
    if e = .start ∨ depth < d then none
    else if e = .passed ∧ depth = d then some none else some (some d)

private def owed (p : Program) (site : Nat) (watch : Option Nat) (s : State) : Prop :=
  ∀ d, watch = some d → Pending p site d s

private theorem tracked {watch active : Option Nat}
    (h : track (event p site s) s.stack.length watch = some active)
    (next : match step p s with
      | .stopped _ => active = none
      | .running t => owed p site active t) :
    Accepted p site s ∧ owed p site watch s := by
  have follows (d : Nat) (eq : active = some d) :
      ∃ t, step p s = .running t ∧ Pending p site d t := by
    cases moved : step p s with
    | stopped o => rw [moved] at next; simp [eq] at next
    | running t => rw [moved] at next; exact ⟨t, rfl, next d eq⟩
  cases watch with
  | none =>
    refine ⟨fun start => follows _ ?_, by simp [owed]⟩
    simpa [track, start] using h.symm
  | some d =>
    simp only [track] at h
    split at h
    · contradiction
    rename_i kept
    have fresh : event p site s ≠ .start := fun e => kept (.inl e)
    refine ⟨fun start => False.elim (fresh start), ?_⟩
    intro depth matchDepth
    cases matchDepth
    split at h
    · rename_i passed
      exact .hit passed.2 passed.1
    obtain ⟨t, stepTo, rest⟩ := follows d (Option.some.inj h).symm
    exact .more (Nat.le_of_not_lt (fun lt => kept (.inr lt))) (fun _ => fresh) stepTo rest

private def stopped (o : Outcome) (s : State) : Prop :=
  match o with
  | .failed pc e => Obligation pc (some e) False
  | .returned .. => Obligation s.frame.point none False

/-- Run a finite part of the ordinary interpreter. Each open path must
establish a cut invariant. Exhaustion always leaves an unsatisfied goal. -/
def scan (p : Program) (site : Nat) (cuts : List Nat) (cut : State → Prop) :
    Nat → Option Nat → State → Prop
  | 0, _, s => Obligation s.frame.point none Exhausted
  | n + 1, watch, s =>
    match track (event p site s) s.stack.length watch with
    | none => Obligation s.frame.point none Exhausted
    | some active =>
      match step p s with
      | .stopped o => if active.isSome then stopped o s else True
      | .running t =>
        if atCut p cuts t then
          if active.isSome then Obligation t.frame.point none Exhausted
          else Obligation t.frame.point none (cut t)
        else scan p site cuts cut n active t

private theorem scan_sound {cuts : List Nat} {watch : Option Nat}
    (vc : scan p site cuts cut n watch s) :
    Checked p site cut s ∧ owed p site watch s := by
  induction n generalizing s watch with
  | zero => exact False.elim vc
  | succ n ih =>
    rw [scan] at vc
    cases recorded : track (event p site s) s.stack.length watch with
    | none => rw [recorded] at vc; exact False.elim vc
    | some active =>
      simp only [recorded] at vc
      have advance := tracked recorded
      cases outcome : step p s with
      | stopped o =>
        rw [outcome] at advance vc
        have idle : active = none := by
          cases active with
          | none => rfl
          | some d => cases o <;> exact False.elim vc
        exact ⟨.stop (advance idle).1 outcome, (advance idle).2⟩
      | running t =>
        rw [outcome] at advance
        simp only [outcome] at vc
        split at vc
        · cases active with
          | some d => exact False.elim vc
          | none =>
            obtain ⟨here, prev⟩ := advance (by simp [owed])
            exact ⟨.boundary here outcome vc, prev⟩
        obtain ⟨tail, rest⟩ := ih vc
        exact ⟨.more (advance rest).1 outcome tail, (advance rest).2⟩

/-- A block bound times the longest block gives an instruction allowance.
The allowance affects tactic completeness only. -/
def allowance (p : Program) : Nat :=
  let width := p.bodies.foldl (fun m b =>
    b.blocks.foldl (fun n block => max n (block.ops.length + 1)) m) 1
  blockBound p p.bodies.length p.entry * width

end SomeLang.Proof.Assertion

namespace SomeLang.Proof

/-- One instance of the assertion for a concrete argument list. -/
structure AssertionAt (p : Program) (site : Nat) (args : List Value) : Prop where
  check : Start p args (Assertion.Visits p site)

namespace AssertionAt
open Assertion

variable {p : Program} {site : Nat} {args : List Value}

theorem straight (entry : Start p args (scan p site [] (fun _ => False) (allowance p) none)) :
    AssertionAt p site args := by
  refine ⟨entry.map fun _ vc => (scan_sound vc).1.visits ?_⟩
  exact fun _ h => False.elim h

/-- Stop at a closed region only after the current visit has finished. -/
theorem pruned (region : List Nat) (closed : closedRegion p site region = true)
    (entry : Start p args (scan p site region (fun t => atCut p region t = true)
      (allowance p) none)) : AssertionAt p site args := by
  refine ⟨entry.map fun _ vc => (scan_sound vc).1.visits ?_⟩
  exact fun _ atExit => .inr (visits_of_closed closed atExit)

theorem loop {α : Type} (plan : Plan α) {p : Program} {site : Nat} {args : List Value}
    (entry : Start p args (scan p site plan.blocks (fun t => ∃ x, plan.holds p x t)
      (allowance p) none))
    (back : ∀ x old, plan.invariant x →
      scan p site plan.blocks (fun t => ∃ y, plan.holds p y t)
        (allowance p) none (plan.rebuild p x old)) :
    AssertionAt p site args := by
  refine ⟨entry.map fun _ vc => (scan_sound vc).1.visits ?_⟩
  rintro t ⟨x, eq, _, valid⟩
  exact .inl (eq.symm ▸ (scan_sound (back x t valid)).1)

end AssertionAt
end SomeLang.Proof
