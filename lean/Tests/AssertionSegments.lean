import SomeLang.Proof

/-! A pending visit crosses two actual calls before the suffix checks its result. -/

namespace SomeLang.Runtime.Assertion.Tests

private def twice (result : Bool) : Program where
  entry := 0
  layouts := []
  bodies := [
    { locals := [⟨.unit, .returnValue⟩, ⟨.bool, .temporary⟩, ⟨.bool, .temporary⟩]
      entry := 0
      returnLocal := 0
      blocks := [
        ⟨[.storageLive 0, .storageLive 1, .storageLive 2, .proofStart 0], .call (.direct 1) [] 1 1⟩,
        ⟨[], .call (.direct 1) [] 2 2⟩,
        ⟨[.proofAssert 0 (.local 2)], .ret⟩] },
    { locals := [⟨.bool, .returnValue⟩]
      entry := 0
      returnLocal := 0
      blocks := [⟨[.storageLive 0, .constant (.bool result) 0], .ret⟩] }]

private def before : State :=
  ((fromEntry (twice true) 0 0 {} 4).get (by decide +kernel)).2

private def after : State :=
  (Call.check 0 0 1 4 before).get (by decide +kernel)

private theorem firstCall : Contract 0 0 1 (· = before) (fun _ t => t = after) := by
  rintro s rfl
  refine ⟨after, ?_, rfl⟩
  unfold after
  exact Call.ofCheckSome (fuel := 4) (by decide +kernel)

example : AssertionHoldsAt (twice true) 0 0 := by
  refine .ofApproachSome (fuel := 4) (by decide +kernel) ?_
  refine firstCall.resume rfl ?_
  intro t returned
  rw [returned]
  refine (Call.ofCheckSome (callee := 1) (fuel := 4) (by decide +kernel)).resume ?_
  exact .ofScan (fuel := 2) (by decide +kernel)

private def atStep (n : Nat) : State :=
  ((fromEntry (twice true) 0 0 {} n).getD ([], default)).2

-- The check must cover the selected body through its first return.
example : (Call.check 0 0 2 4 (atStep 4)).isSome = false := by decide +kernel
example : (Call.check 0 0 1 3 (atStep 4)).isSome = false := by decide +kernel
example : (Call.check 0 0 1 5 (atStep 4)).map State.point = some (atStep 8).point := by decide +kernel
example : (Call.check 0 0 1 8 (atStep 4)).map State.point = some (atStep 8).point := by decide +kernel

-- An empty pending list would wrongly accept this abort as a legal stop.
private def aborted : State :=
  { program := { bodies := [{locals := [], entry := 0, returnLocal := 0,
                              blocks := [⟨[], .abort⟩]}], entry := 0, layouts := [] }
    stack := [{id := 0, body := 0, block := 0, locals := #[]}] }

example : scan 0 0 1 [] (.running aborted) = none := by decide +kernel
example : scan 0 0 1 [0] (.running aborted) = some (.failed (.abort .sourceAbort)) := by
  decide +kernel

-- A successful return from the first call is still inside the assertion.
example : (fromEntry (twice true) 0 0 {} 8).map Prod.fst = some [0] := by decide +kernel

-- Neither end of a visit can be hidden by a silent segment.
example : (quiet 0 0 1 (atStep 3)).isSome = false := by decide +kernel
example : (quiet 0 0 1 (atStep 12)).isSome = false := by decide +kernel

-- A duplicate start, a competing task, and a stopped run all reject the cut.
example : (approach 0 0 1 [0] (atStep 3)).isSome = false := by decide +kernel

private def competing : State :=
  let s := atStep 4
  { s with extra := { s.extra with tasks := s.extra.tasks.insert 1 {}, ready := {front := [1]} } }

example : (quiet 0 0 1 competing).isSome = false := by decide +kernel
example : (quiet 0 0 1 (atStep 13)).isSome = false := by decide +kernel

-- A false result prevents the exact same proof from completing.
private def failed : State := ((fromEntry (twice false) 0 0 {} 12).getD ([], default)).2

example : scan 0 0 2 [0] (.running failed) = some (.failed (.assertionFailed 0)) := by
  decide +kernel

-- A label only proposes a rule. Both invocations must return to the
-- correct activation. An inapplicable rule falls through to the next.
def caller := twice true
def caller.sources : List Compiler.BodyInfo :=
  [⟨"main", [], [], [], []⟩, ⟨"flags::read", [], [], [], []⟩]

example : AssertionHoldsAt caller 0 0 := by
  fail_if_success some_auto fuel 8
  some_auto fuel 8 using [replay_sound 4]

@[some_contract "flags::read"]
theorem flags : Summary (replay 4) (fun _ _ => True) := replay_sound 4

@[local some_contract "flags::read"]
theorem tooShort : Summary (replay 2) (fun _ _ => True) := replay_sound 2

theorem twoCalls : AssertionHoldsAt caller 0 0 := by some_auto fuel 8

-- An insufficient explicit rule cannot suppress the registered one.
example : AssertionHoldsAt caller 0 0 := by some_auto fuel 8 using [replay_sound 1]

-- A valid but opaque checker can block kernel reduction. In this case
-- the ordinary scan must still work.
private opaque opaqueChecker : {run : CheckCall // Summary run (fun _ _ => True)} :=
  ⟨replay 4, replay_sound 4⟩

example : AssertionHoldsAt caller 0 0 := by some_auto fuel 8 using [opaqueChecker.property]
example : AssertionHoldsAt (twice true) 0 0 := by some_auto using [opaqueChecker.property]

example : (run 4 (init caller [])).observe = .running before.point := by
  fail_if_success
    have : run 4 (init caller []) = .running after := by mir_step
  mir_step

def changed := twice false
def changed.sources := caller.sources

example : True := by
  fail_if_success
    have : AssertionHoldsAt changed 0 0 := by some_auto fuel 8
  trivial

-- Reusing a callee name must not hide the marker in its body.
private def marked : Program :=
  { caller with bodies := caller.bodies.modify 1 fun b =>
    { b with blocks := [⟨[.storageLive 0, .constant (.bool true) 0, .proofStart 0,
      .proofAssert 0 (.local 0)], .ret⟩] } }

private def calling : State := ((fromEntry marked 1 0 {} 4).getD ([], default)).2

example : (Call.check 1 0 1 32 calling).isSome = false := by decide +kernel
example : (Call.check 0 0 1 32 competing).isSome = false := by decide +kernel

example : AssertionHoldsAt marked 1 0 := by
  fail_if_success some_auto fuel 8 using [replay_sound 32]
  some_auto using [replay_sound 32]

end SomeLang.Runtime.Assertion.Tests
