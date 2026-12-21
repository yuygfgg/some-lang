import SomeLang.Proof

/-! Test entry contracts using the same runtime as whole-program assertions. -/

namespace ProofTests
open SomeLang SomeLang.Proof

private def voidBody (blocks : List Block) : Body where
  locals := [⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 0
  blocks := blocks

private def spin : Program where
  entry := 0
  layouts := []
  bodies := [voidBody [⟨[], .goto 0⟩]]

private def spinning : Runtime.State :=
  match Runtime.init spin [] with
  | .running s => s
  | _ => default

-- A repeating runtime state is safe for every finite prefix. A timeout
-- alone cannot establish this result or a successful return.
theorem spin_safe : Safe spin [] (fun _ => False) := by
  fail_if_success (mir_vcg fuel 2; done)
  have cycle : Runtime.step spinning = .running spinning := rfl
  have forever (n : Nat) : Runtime.run n (.running spinning) = .running spinning := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Runtime.run, cycle, ih]
  refine ⟨spinning, rfl, ?_⟩
  intro n out stopped
  rw [forever] at stopped
  contradiction

example : ¬Returns spin [] .unit := by
  rintro ⟨_, stop⟩
  exact spin_safe.result stop

-- A wrong arity must not establish even a trivial postcondition.
example : ¬Total spin [.unit] (fun _ => True) := by
  rintro ⟨_, start, _⟩
  cases start

private def alwaysAbort : Program where
  entry := 0
  layouts := []
  bodies := [voidBody [⟨[], .abort⟩]]

example : Aborts alwaysAbort [] .sourceAbort := by
  fail_if_success (mir_vcg fuel 0; done)
  mir_vcg fuel 1

example : Total alwaysAbort [] (fun _ => True) := by some_auto

example : ¬Returns alwaysAbort [] .unit := by
  intro h
  have failed : Aborts alwaysAbort [] .sourceAbort := by some_auto
  obtain ⟨_, _, stop⟩ := failed
  cases h.safe.result stop

section
-- A local normal form can hide transitivity from arithmetic solvers.
private def earlier (a b : Int) : Prop := a < b
@[local simp] private theorem asEarlier (a b : Int) : a < b ↔ earlier a b := Iff.rfl

example (a b c : Int) (ab : a < b) (bc : b < c) :
    Total alwaysAbort [] (fun _ => a < c) := by
  fail_if_success (mir_vcg; done)
  some_auto

-- If neither attempt closes the goal, continue from the simplified state.
private def gap (a b : Int) : Prop := 2 * a < 2 * b

example (a b c : Int) (ab : a < b) (bc : gap b c) :
    Total alwaysAbort [] (fun _ => a < c) := by
  some_auto
  guard_hyp ab :ₛ earlier a b
  unfold earlier at ab ⊢
  unfold gap at bc
  omega
end

-- A symbolic payload passes through the runtime's cells and observer.
private def same (t : Ty) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨t, .parameter⟩, ⟨t, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .copy 0 1], .ret⟩] }]

example (x : Bool) : Returns (same .bool) [.bool x] (.bool x) := by mir_vcg
example (x : Int) (h : IntTy.i64.inRange x) :
    Returns (same (.int .i64)) [.int .i64 x] (.int .i64 x) := by mir_vcg

-- An explicit binding still executes the assertion in the selected body.
private def guarded : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.bool, .temporary⟩, ⟨.int .i64, .returnValue⟩]
    entry := 0
    returnLocal := 2
    blocks := [⟨[.storageLive 1, .storageLive 2, .proofStart 0,
      .binary .eq (.local 0) (.local 0) 1, .proofAssert 0 (.local 1), .copy 0 2], .ret⟩] }]

example (x : Int) (h : IntTy.i64.inRange x) :
    Returns guarded [.int .i64 x] (.int .i64 x) := by mir_vcg

private def inc : Body where
  locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .binary .add (.local 0) (.constant (.int .i64 1)) 1], .ret⟩]

private def call : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1], .call (.direct 1) [.local 0] 1 1⟩, ⟨[], .ret⟩]
  }, inc]

private theorem fits (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    Returns call [.int .i64 x] (.int .i64 (x + 1)) := by
  mir_vcg

-- The explicit theorem can close the goal without running another step.
example (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    Returns call [.int .i64 x] (.int .i64 (x + 1)) := by
  some_auto fuel 0 using [fits]

example (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    Safe call [.int .i64 x] (· = .returned (.int .i64 (x + 1))) := by
  mir_vcg

-- Both outcomes use the same call site. A theorem for the first one
-- cannot discharge an input at the upper bound.
example : Aborts call [.int .i64 9223372036854775807] .arithmeticOverflow := by
  some_auto using [fits]

example (x : Int) (hx : IntTy.i64.inRange x) :
    Total call [.int .i64 x] (fun o => o = .returned (.int .i64 (x + 1)) ∨
      ∃ pc, o = .failed pc (.abort .arithmeticOverflow)) := by
  mir_vcg

-- A valid first call cannot bypass the second call's abort.
private def twoCalls : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩, ⟨.int .i64, .temporary⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.storageLive 0, .storageLive 1], .call (.direct 1) [.constant (.int .i64 3)] 1 1⟩,
      ⟨[], .call (.direct 2) [] 0 2⟩, ⟨[], .ret⟩]
  }, inc, voidBody [⟨[], .abort⟩]]

example : Aborts twoCalls [] .sourceAbort := by mir_vcg

private def testFlag : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.bool, .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .proofStart 0, .proofAssert 0 (.local 0)], .ret⟩]
  }]

example (x : Bool) : Total testFlag [.bool x] (fun out =>
    if x then out = .returned .unit else out = .failed ⟨0, 0, 2⟩ (.assertionFailed 0)) := by
  mir_vcg

private def unchanged : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.exclusive (.int .i64), .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .drop 0 .return], .ret⟩]
  }]

-- An exclusive input remains observable after the callee releases its reference.
example (x : Int) (hx : IntTy.i64.inRange x) :
    ¬Returns unchanged [.unique (.int .i64 x)] .unit := by
  have full : Returns unchanged [.unique (.int .i64 x)] .unit [.present (.int .i64 x)] := by
    mir_vcg
  rintro ⟨_, stop⟩
  cases full.safe.result stop

end ProofTests
