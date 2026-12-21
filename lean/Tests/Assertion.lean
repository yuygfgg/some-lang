import SomeLang.Proof.Assertion

/-! Theorems about assertion visits in hand-written MIR. -/

namespace SomeLang.Runtime.AssertionTests
open Assertion SomeLang.Proof

private def scalar : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 2
    blocks := [⟨[.storageLive 1, .storageLive 2, .proofStart 0,
      .binary .eq (.local 0) (.local 0) 1, .proofAssert 0 (.local 1)], .ret⟩]
  }]

example : AssertionHolds scalar 0 := by mir_assert

private def scalar.assertion0 := AssertionHolds scalar 0

example : scalar.assertion0 := by mir_assert
example : scalar.assertion0 := by some_auto
example (x y : Int) (h : x ≤ y) : x < y + 1 := by some_auto
example {α β : Type} (f : α → β) (x y : α) (h : x = y) : f x = f y := by some_auto

example : ¬AssertionHolds scalar 1 := by
  intro h
  exact Bool.false_ne_true h.1

-- The callee writes through an exclusive reference. It also has its own
-- assertion with the same local number as its caller.
private def effect : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.exclusive (.int .i64), .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .proofStart 0, .borrow .exclusive 0 1],
        .call (.direct 1) [.local 1] 2 1⟩,
      ⟨[.proofAssert 0 (.local 2), .proofStart 1,
        .binary .eq (.local 0) (.constant (.int .i64 7)) 2, .proofAssert 1 (.local 2)], .ret⟩]
  }, {
    locals := [⟨.exclusive (.int .i64), .parameter⟩, ⟨.bool, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .drop ⟨0, [.dereference]⟩ .assignmentOverwrite,
      .constant (.int .i64 7) ⟨0, [.dereference]⟩,
      .constant (.bool true) 1, .proofStart 0, .proofAssert 0 (.local 1), .drop 0 .return], .ret⟩]
  }]

example : AssertionHolds effect 0 := by mir_assert
example : AssertionHolds effect 1 := by mir_assert
example : AssertionHoldsAt effect 1 0 := by some_auto

-- Each legal byte and both flag values are inputs to the same runtime.
private def guarded (op : BinaryOp) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.bool, .parameter⟩, ⟨.int .u8, .parameter⟩, ⟨.bool, .temporary⟩,
      ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨[.storageLive 2, .storageLive 3], .branch (.local 0) 1 2⟩,
      ⟨[.proofStart 0, .binary op (.local 1) (.constant (.int .u8 255)) 2,
        .proofAssert 0 (.local 2)], .ret⟩,
      ⟨[], .ret⟩]
  }]

example : AssertionHolds (guarded .le) 0 := by some_auto
example : inspectWith (.none 0 0) (guarded .lt) 8 {} [.bool true, .int .u8 255] =
    some (.failed (.assertionFailed 0)) := by decide +kernel

-- A finite visit reduces to the value of the actual expression.
-- It includes a read from the selected frame and an integer comparison.
private def compareAt (n : Int) : State :=
  match execute (guarded .lt) [.bool true, .int .u8 n] 3 with
  | .running s => s
  | _ => default

example : Accepted 0 0 (compareAt 7) none := by
  fail_if_success some_auto fuel 1
  some_auto fuel 2

example : ¬Accepted 0 0 (compareAt 255) none := by
  have result : valueAt 0 0 (compareAt 255) none 2 = some false := by mir_step
  exact fun h => Bool.false_ne_true ((accepted_iff_value result).mp h)

-- Forget an earlier reply only after the kernel checks the same
-- continuation for every possible history, including the empty one.
private def historyCheck (sensitive : Bool) (w : FFI.World) : Option Issue :=
  if sensitive && w.history.isEmpty then some .exhausted else none

open Lean Elab Meta Tactic in
private def verifyReuse (expected : Bool) : TacticM Unit := withMainContext do
  let_expr Eq _ scan rhs := (← getMainTarget) | failure
  let earlier := scan.replace fun e =>
    if e.isAppOfArity ``List.cons 3 && e.getAppArgs[0]!.isConstOf ``FFI.Record then
      some e.appArg!
    else none
  if earlier == scan then throwError "expected two distinct histories"
  unless (← External.History.close? scan).isSome == expected do
    throwError "expected the reduction to hold exactly when the history is irrelevant"
  let cache ← IO.mkRef {}
  discard <| External.History.prove cache earlier (mkEqRefl rhs)
  let reused := !(← cache.get).isEmpty
  unless reused == expected do throwError "unexpected history reuse"
  let proof ← External.History.prove cache scan do
    if expected then throwError "did not reuse the proof for the new history"
    mkEqRefl rhs
  (← getMainGoal).assign proof
  replaceMainGoal []

example : historyCheck false (.mk [] default 2 [.mk "a" [] .unit, .mk "b" [] .unit]) = none := by
  run_tac verifyReuse true

example : historyCheck true (.mk [] default 2 [.mk "a" [] .unit, .mk "b" [] .unit]) = none := by
  run_tac verifyReuse false

private def proof (value : Bool) (finish : Term := .abort) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨[.proofStart 0, .proofAssert 0 (.constant (.bool value))], finish⟩]
  }]

example : Runtime.AssertionHolds (proof true) 0 := by mir_assert
example : Runtime.AssertionHoldsAt (proof true) 0 0 := by some_auto

example : Runtime.AssertionHoldsAt (proof true) 0 0 := by
  fail_if_success mir_assert fuel 2
  mir_assert fuel 3

example : inspect (proof true) 0 0 2 = some .exhausted := by decide +kernel

example : inspect (proof false) 0 0 3 = some (.failed (.assertionFailed 0)) := by decide +kernel

-- Failure before the marker leaves no pending evaluation. The same
-- fault during evaluation prevents the selected result from arriving.
private def interrupted (ops : List Op) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨ops, .unreachable⟩, ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool false))], .ret⟩] }]

example : AssertionHolds (interrupted []) 0 := by some_auto
example : AssertionHolds (proof true .unreachable) 0 := by some_auto
example : inspect (interrupted [.proofStart 0]) 0 0 2 = some (.failed .unreachable) := by
  decide +kernel
example : AssertionHolds (interrupted [.proofStart 1, .proofAssert 1 (.constant (.bool false))]) 0 :=
  by some_auto

-- The check succeeds after two steps. Only the third step restores the
-- complete initial state and proves all future iterations.
example : Runtime.AssertionHoldsAt (proof true (.goto 0)) 0 0 := by
  fail_if_success mir_assert fuel 2
  mir_assert fuel 3

example (world : FFI.World) : Runtime.AssertionHoldsAt (proof true (.goto 0)) 0 0 world := by
  mir_assert fuel 3

-- The same infinite execution is harmless before a start and refutes
-- an evaluation that entered the loop. Neither claim uses a time limit.
private def spin (started : Bool) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := if started then 0 else 1
    returnLocal := 0
    blocks := [⟨[.proofStart 0], .goto 1⟩, ⟨[], .goto 1⟩] }]

example : AssertionHolds (spin false) 0 := by mir_assert fuel 1

private def spinEntry : State :=
  match init (spin true) [] with
  | .running s => s
  | _ => default

private def pending : State :=
  match step spinEntry with
  | .running s => s
  | _ => default

example : ¬AssertionHolds (spin true) 0 := by
  intro proof
  have reached : run 0 (init (spin true) []) = .running spinEntry := rfl
  obtain ⟨t, move, result⟩ := proof.atRun ⟨rfl, by simp⟩ reached 0 rfl
  have moved : step spinEntry = .running pending := rfl
  rw [moved] at move
  cases move
  let loop := match step pending with | .running s => s | _ => default
  have forever (i : Nat) : trace pending (fun _ => none) (i + 1) = .running loop := by
    induction i with
    | zero => rfl
    | succ i ih => rw [trace, ih]; rfl
  obtain ⟨n, hit, _⟩ := result.default
  cases n with
  | zero => contradiction
  | succ i => rw [atTime, forever] at hit; contradiction

private def onEntry (v : Bool) : State :=
  match init (proof v) [] with
  | .running s => s
  | _ => default

-- The same visit rule computes both outcomes. It needs no information
-- about execution after the condition.
example : Accepted 0 0 (onEntry true) none := by some_auto fuel 1
example (b : Bool) (h : b = true) : Accepted 0 0 (onEntry b) none := by some_auto fuel 1
example : ¬Accepted 0 0 (onEntry false) none := by
  have result : valueAt 0 0 (onEntry false) none 1 = some false := rfl
  exact fun h => Bool.false_ne_true ((accepted_iff_value result).mp h)

example : ¬Runtime.AssertionHolds (proof false) 0 := by
  intro h
  have reached : run 0 (init (proof false) []) = .running (onEntry false) := rfl
  have result : valueAt 0 0 (onEntry false) none 1 = some false := rfl
  exact Bool.false_ne_true ((accepted_iff_value result).mp (h.atRun ⟨rfl, by simp⟩ reached))

-- One theorem can cover the surrounding program and leave the value
-- at the only start as a separate obligation for the caller.
private theorem onlyVisit (b : Bool) (check : Accepted 0 0 (onEntry b) none) :
    AssertionHolds (proof b) 0 := by
  apply AssertionHoldsAt.noArgs (s := onEntry b) (by rfl)
  change Visits 0 0 (onEntry b)
  apply Visits.ofStep
  intro choice legal
  obtain ⟨move, seen⟩ := soleChoice (body := 0) (site := 0) (by rfl) legal
  refine ⟨by simpa only [Accepted, move, seen] using check, ?_⟩
  intro t reached
  rw [move] at reached
  apply Visits.ofScanWith (rule := .none 0 0) (fuel := 2)
  rw [← reached]
  cases b <;> rfl

example : AssertionHolds (proof true) 0 := by
  fail_if_success some_auto fuel 1
  some_auto fuel 1 using [onlyVisit]

example : True := by
  fail_if_success
    have : AssertionHolds (proof false) 0 := by some_auto fuel 1 using [onlyVisit]
  trivial

-- A dispatch can change which occurrence of this body executes next.
private def ready : State where
  program := proof true
  stack := [{id := 3, body := 0, block := 0, locals := #[]}]
  extra := {
    tasks := (default : Extra).tasks.insert 1 {
      stack := [{id := 8, body := 0, block := 0, operation := 1, locals := #[]}] }
    ready := {front := [1]} }

example : event 0 0 ready none = .start 3 := by decide +kernel
example : valueAt 0 0 ready none 10 = none := by decide +kernel
example : event 0 0 ready (some 1) = .result 8 true := by decide +kernel
example : event 0 0 ready (some 1) ≠ .result 3 true := by decide +kernel

-- Round-robin lets the parent request cancellation before the child reads
-- its flag. Selecting the child twice in a row exposes the false check.
private def race : Program where
  entry := 0
  layouts := [.callable [[]], .tuple []]
  resources := [(1, .task .bool)]
  bodies := [
    { locals := [⟨.aggregate 0, .temporary⟩, ⟨.aggregate 1, .binding⟩,
                 ⟨.shared (.aggregate 1), .temporary⟩, ⟨.unit, .temporary⟩, ⟨.bool, .returnValue⟩]
      entry := 0, returnLocal := 4
      blocks := [
        ⟨[.storageLive 0, .construct (some 0) [] 0, .storageLive 1,
          .storageLive 2, .storageLive 3, .storageLive 4], .call (.spawn [1]) [.local 0] 1 1⟩,
        ⟨[.borrow .shared 1 2], .call (.intrinsic .requestCancel) [.local 2] 3 2⟩,
        ⟨[], .call .join [.local 1] 4 3⟩, ⟨[], .ret⟩] },
    { locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.bool, .returnValue⟩]
      entry := 0, returnLocal := 1
      blocks := [
        ⟨[.storageLive 1, .proofStart 0], .call (.intrinsic .cancelRequested) [] 1 1⟩,
        ⟨[.proofAssert 0 (.local 1)], .ret⟩] }]

private def defaultPasses : Bool :=
  match execute race [] 128 with
  | .stopped (.returned (.scalar (.bool true)) _) => true
  | _ => false

example : defaultPasses = true := by decide +kernel
example : inspect race 1 0 128 = some (.failed (.assertionFailed 0)) := by decide +kernel

private def parameter (ty : Ty) (layout : Layout) : Program where
  entry := 0
  layouts := [layout]
  bodies := [{
    locals := [⟨ty, .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.proofStart 0, .proofAssert 0 (.constant (.bool true))], .ret⟩]
  }]

private def resource : Program :=
  {parameter (.shared (.aggregate 0)) (.tuple []) with resources := [(0, .atomic .bool)]}

-- A resource descriptor is not a host argument with zero fields.
example : ¬Runtime.AssertionHolds resource 0 := by
  intro h
  have input := h.independent (.shared (.aggregate 0)) (.head _)
  cases input with
  | shared inner => cases inner with | aggregate => contradiction

-- There is no callback tag in an empty environment table.
example : ¬Runtime.AssertionHolds (parameter (.aggregate 0) (.callable [])) 0 := by
  intro h
  obtain ⟨args, types, valid⟩ := h.inhabited
  change args.map Value.ty = [.aggregate 0] at types
  cases args with
  | nil => contradiction
  | cons v _ =>
    have ty := (List.cons.inj types).1
    have shape := (valid v (.head _)).2
    cases v <;> try contradiction
    case aggregate id tag fields =>
      simp only [Value.ty, Ty.aggregate.injEq] at ty
      cases tag <;> simp [parameter, ty, Value.matchesLayout, Layout.checkedMembers,
        Layout.members] at shape

end SomeLang.Runtime.AssertionTests
