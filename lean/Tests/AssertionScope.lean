import SomeLang.Proof.Assertion

/-! Independent inputs, recursive calls and global interruption. -/

namespace SomeLang.Runtime.ScopeTests
open Assertion SomeLang.Proof

private def guarded : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.bool, .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0, returnLocal := 1
    blocks := [⟨[.storageLive 1, .proofStart 0, .proofAssert 0 (.local 0),
      .proofStart 1, .proofAssert 1 (.local 0), .proofStart 2], .ret⟩] }]

-- A false entry condition excludes this input only from the independent check.
example : RequireHoldsAt guarded 0 0 := by some_auto
example : RequireHoldsWith guarded 0 0 [] := by some_auto
example : AssertionHolds guarded 1 := by some_auto
@[some_contract] theorem guarded_reach : ReachHoldsAt guarded 0 2 (some [0]) := by some_auto

example : ReachHoldsAt guarded 0 2 (some [0]) := by some_auto fuel 0
example : ReachHoldsWith guarded 0 2 (some [0]) [] := by some_auto
example : True := by
  fail_if_success
    have : ReachHoldsAt guarded 0 2 none := by some_auto fuel 0
  trivial

example : inspectReach guarded 0 2 none 8 {} [.bool false] =
    some (.failed (.assertionFailed 0)) := by decide +kernel

private def unfinished (term : Term) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0, returnLocal := 0
    blocks := [⟨[.proofStart 0], .goto 1⟩, ⟨[], term⟩] }]

example : inspectRequire (.none 0 0) (unfinished .abort) 4 {} [] =
    some (.failed (.abort .sourceAbort)) := by decide +kernel

-- A divergent header does not exclude the input.
example : ¬ RequireHoldsAt (unfinished (.goto 1)) 0 0 := by
  intro h
  obtain ⟨s, f, start, _, visits⟩ := h.check [] ⟨rfl, by simp⟩
  let entry := match init (unfinished (.goto 1)) [] with | .running s => s | _ => default
  have st : init (unfinished (.goto 1)) [] = .running entry := rfl
  rw [st] at start
  have entryEq := Status.running.inj start
  subst s
  obtain ⟨t, moved, finish⟩ := visits entry .refl none trivial 0 rfl
  let pending := match step entry with | .running s => s | _ => default
  have advance : step entry = .running pending := rfl
  rw [advance] at moved
  have pendingEq := Status.running.inj moved
  subst t
  let loop := match step pending with | .running s => s | _ => default
  have forever (i : Nat) : trace pending (fun _ => none) (i + 1) = .running loop := by
    induction i with
    | zero => rfl
    | succ i ih => rw [trace, ih]; rfl
  obtain ⟨n, _, hit, _⟩ := finish.default
  cases n with
  | zero => contradiction
  | succ i => rw [atTime, forever] at hit; contradiction

-- In a recursive call the same precondition must succeed. Reaching the
-- marker in the recursive call cannot satisfy the outer invocation.
private def recursive (check : Bool) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.bool, .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0, returnLocal := 1
    blocks := [
      ⟨if check then [.proofStart 0, .proofAssert 0 (.local 0)] else [], .branch (.local 0) 1 2⟩,
      ⟨[.storageLive 1], .call (.direct 0) [.constant (.bool false)] 1 3⟩,
      ⟨[.proofStart 1], .abort⟩, ⟨[], .ret⟩] }]

example : ¬ RequireHoldsAt (recursive true) 0 0 := by
  have counterexample : (match init (recursive true) [.bool true] with
    | .running entry =>
      match entry.stack.head?, run 5 (.running entry) with
      | some root, .running child =>
        root.id == 0 && event 0 0 child none == .start 1 && valueAt 0 0 child none 1 == some false
      | _, _ => false
    | _ => false) = true := by decide +kernel
  intro h
  obtain ⟨s, f, start, frame, visits⟩ :=
    h.check [.bool true] ⟨rfl, by simp [Value.valid, Value.matchesLayout]⟩
  simp only [start, frame] at counterexample
  cases moved : run 5 (.running s) <;> rw [moved] at counterexample
  · rename_i child
    simp only [Bool.and_eq_true, beq_iff_eq] at counterexample
    obtain ⟨⟨initial, actual⟩, bad⟩ := counterexample
    apply Bool.false_ne_true
    apply (accepted_iff_value bad).mp
    intro id seen
    have called : id ≠ f.id := by rw [initial, Event.start.inj (seen.symm.trans actual)]; decide
    obtain ⟨t, step, finish⟩ := visits child (.ofRun moved) none trivial id seen
    exact ⟨t, step, finish.mustFinish called⟩
  · contradiction

example : inspectReach (recursive true) 0 1 (some [0]) 12 {} [.bool true] =
    some (.failed (.assertionFailed 0)) := by decide +kernel
example : ReachHoldsAt (recursive false) 0 1 none := by some_auto

-- A finite default execution ending in a source abort before the marker
-- refutes the unbounded proposition, independent of any search budget.
private def abortsFirst (body site initial : Nat) (root : Option (List Nat)) :
    Nat → Status → Bool
  | _, .stopped (.failed _ (.abort .sourceAbort)) => true
  | _, .stopped _ => false
  | 0, .running _ => false
  | n + 1, .running s =>
    (reachEvent body site initial root s none).isNone &&
      abortsFirst body site initial root n (step s)

private theorem missed {body site initial bound : Nat} {root : Option (List Nat)} {s : State}
    (abort : abortsFirst body site initial root bound (.running s) = true) :
    ¬ Reaches body site initial root s := by
  intro reaches
  obtain ⟨k, t, event, reached, hit⟩ := reaches.default
  clear reaches
  induction bound generalizing s k with
  | zero => contradiction
  | succ n ih =>
    rw [abortsFirst, Bool.and_eq_true] at abort
    cases k with
    | zero =>
      cases reached
      simp [hit] at abort
    | succ k =>
      rw [run] at reached
      cases move : step s with
      | stopped => rw [move, run_stopped] at reached; contradiction
      | running u =>
        rw [move] at reached
        exact ih (move ▸ abort.2) k reached

private theorem interrupted {p : Program} {body site : Nat} {root : Option (List Nat)}
    (args : List Value) (valid : Arguments p args) (bound : Nat)
    (abort : (match init p args with
      | .running s => s.stack.head?.any fun f =>
          abortsFirst body site f.id root bound (.running s)
      | _ => false) = true) :
    ¬ ReachHoldsAt p body site root := by
  intro claim
  obtain ⟨s, f, start, frame, reaches⟩ := claim.check args valid
  simp only [start, frame, Option.any] at abort
  exact missed abort reaches

example : ¬ ReachHoldsAt (recursive false) 0 1 (some []) :=
  interrupted [.bool true] ⟨rfl, by simp [Value.valid, Value.matchesLayout]⟩ 8 (by decide +kernel)

private def worker : Body where
  locals := [⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 0
  blocks := [⟨[.proofStart 0, .proofAssert 0 (.constant (.bool true)), .proofStart 1,
    .storageLive 0], .ret⟩]

-- The two closures run as separate tasks. One calls the same worker that
-- runs in isolation below. The other aborts between proofStart and proofAssert.
private def parallel : Program where
  entry := 0
  layouts := [.callable [[]], .tuple []]
  resources := [(1, .task .unit)]
  bodies := [
    { locals := [⟨.aggregate 0, .temporary⟩, ⟨.aggregate 0, .temporary⟩,
        ⟨.aggregate 1, .binding⟩, ⟨.aggregate 1, .binding⟩, ⟨.unit, .returnValue⟩]
      entry := 0, returnLocal := 4
      blocks := [
        ⟨[.storageLive 0, .construct (some 0) [] 0, .storageLive 1, .construct (some 0) [] 1,
          .storageLive 2, .storageLive 3], .call (.spawn [1]) [.local 0] 2 1⟩,
        ⟨[.storageLive 4], .call (.spawn [2]) [.local 1] 3 2⟩,
        ⟨[], .call .join [.local 2] 4 3⟩, ⟨[], .call .join [.local 3] 4 4⟩, ⟨[], .ret⟩] },
    { locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.unit, .returnValue⟩]
      entry := 0, returnLocal := 1
      blocks := [⟨[.storageLive 1], .call (.direct 3) [] 1 1⟩, ⟨[], .ret⟩] },
    { locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.unit, .returnValue⟩]
      entry := 0, returnLocal := 1
      blocks := [⟨[], .abort⟩] },
    worker]

example : AssertionHolds { parallel with entry := 3 } 0 := by some_auto
example : ReachHoldsAt { parallel with entry := 3 } 3 1 (some []) := by some_auto

-- The default schedule starts the worker's assertion at step 11 and
-- dispatches the aborting task before the worker can report its result.
example : ¬ AssertionHoldsAt parallel 3 0 := by
  have observed : (match execute parallel [] 11 with
    | .running s =>
      match step s with
      | .running t =>
        event 3 0 s none == .start 2 && event 3 0 t none == .other &&
          (step t matches .stopped (.failed _ (.abort .sourceAbort)))
      | _ => false
    | _ => false) = true := by decide +kernel
  intro claim
  cases started : execute parallel [] 11 <;> simp only [started] at observed
  · rename_i s
    cases next : step s <;> simp only [next] at observed
    · rename_i t
      simp only [Bool.and_eq_true, beq_iff_eq] at observed
      obtain ⟨⟨start, other⟩, aborted⟩ := observed
      obtain ⟨u, move, finish⟩ := claim.atRun (args := []) (n := 11) ⟨rfl, by simp⟩ started 2 start
      rw [next] at move
      cases move
      obtain ⟨k, hit, _⟩ := finish.default
      cases k with
      | zero => exact Event.noConfusion (other.symm.trans hit)
      | succ n =>
        rw [atTime, trace_default, run] at hit
        cases stop : step t with
        | running => rw [stop] at aborted; exact Bool.false_ne_true aborted
        | stopped => rw [stop, run_stopped] at hit; exact Event.noConfusion hit
    · exact Bool.false_ne_true observed
  · exact Bool.false_ne_true observed

example : ¬ ReachHoldsAt parallel 3 1 none :=
  interrupted [] ⟨rfl, by simp⟩ 16 (by decide +kernel)

end SomeLang.Runtime.ScopeTests
