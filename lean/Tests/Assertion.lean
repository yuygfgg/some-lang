import SomeLang.Proof.Assertion

/-! Theorems about assertion visits in hand-written MIR. -/

namespace AssertionTests
open SomeLang SomeLang.Proof

private def scalar : Program where
  entry := 0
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
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.exclusive (.int .i64), .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .proofStart 0, .borrow .exclusive 0 1],
        .call 1 [.local 1] 2 1⟩,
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
example : AssertionHolds {effect with entry := 1} 0 := by mir_assert

private def loop : Program where
  entry := 0
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .binding⟩, ⟨.bool, .temporary⟩,
      ⟨.int .i64, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 4
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .constant (.int .i64 0) 1], .goto 1⟩,
      ⟨[.binary .lt (.local 1) (.local 0) 2], .branch (.local 2) 2 3⟩,
      ⟨[.proofStart 0, .binary .ge (.local 1) (.constant (.int .i64 0)) 2, .proofAssert 0 (.local 2),
        .binary .add (.local 1) (.constant (.int .i64 1)) 3, .store 1 (.local 3)], .goto 1⟩,
      ⟨[], .ret⟩]
  }]

example : AssertionHolds loop 0 := by
  refine AssertionHolds.ofInputs ?_
  intro n hn
  mir_assert (Plan.loop 1 (fun i => [.int .i64 n, .int .i64 i]) (fun i => 0 ≤ i ∧ i ≤ max n 0))

-- A closed suffix can diverge. A back edge to the site or a call
-- that can reenter the function prevents the same cut.
private def suffix (term : Term) : Program where
  entry := 0
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool true))], .goto 1⟩,
      ⟨[], .goto 2⟩, ⟨[], term⟩]
  }]

example : AssertionHolds (suffix (.goto 1)) 0 := by
  refine AssertionHolds.ofInputs ?_
  apply AssertionAt.pruned [1, 2] (by rfl)
  cbv

example : Assertion.exitBlocks (suffix (.goto 1)) 0 = [1, 2] := by decide +kernel
example : Assertion.exitBlocks (suffix (.goto 0)) 0 = [] := by decide +kernel
example : Assertion.closedRegion (suffix (.call 0 [] 0 1)) 0 [1, 2] = false := by decide +kernel
example : Assertion.closedRegion (suffix (.invoke 0 [0] [] 0 1)) 0 [1, 2] = false := by decide +kernel

private def check (ops : List Op) (endTerm : Term) : Program where
  entry := 0
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨.proofStart 0 :: ops, endTerm⟩]
  }]

-- A successful visit is enough, even if a later operation aborts.
example : AssertionHolds (check [.proofAssert 0 (.constant (.bool true))] .abort) 0 := by
  mir_assert

private def initial : State := { frame := ⟨0, 0, 0, [.dead]⟩ }
private def testing : State := { frame := ⟨0, 0, 1, [.dead]⟩ }

private theorem pending {ops : List Op} {term : Term}
    (h : AssertionHolds (check ops term) 0) :
    Assertion.Pending (check ops term) 0 0 testing := by
  obtain ⟨s, advance, rest⟩ := h.2 [] initial rfl initial .refl rfl
  have first : step (check ops term) initial = .running testing := rfl
  rw [first] at advance
  cases advance
  exact rest

private theorem incomplete {ops : List Op} {term : Term} {o : Outcome}
    (miss : Assertion.event (check ops term) 0 testing ≠ .passed)
    (stop : step (check ops term) testing = .stopped o) :
    ¬AssertionHolds (check ops term) 0 := by
  intro h
  cases pending h with
  | hit _ pass => exact miss pass
  | more _ _ moved _ => rw [stop] at moved; contradiction

example : ¬AssertionHolds (check [.proofAssert 0 (.constant (.bool false))] .ret) 0 :=
  incomplete (o := .failed ⟨0, 0, 1⟩ (.assertionFailed 0)) (by decide) rfl

example : ¬AssertionHolds (check [] .abort) 0 :=
  incomplete (o := .failed ⟨0, 0, 1⟩ (.abort .sourceAbort)) (by decide) rfl

example : ¬AssertionHolds (check [] .ret) 0 :=
  incomplete (o := .returned .unit) (by decide) rfl

-- Returning to the start without a result is not a successful iteration.
example : ¬AssertionHolds (check [] (.goto 0)) 0 := by
  intro h
  cases pending h with
  | hit _ pass => contradiction
  | more _ _ moved rest =>
    have again : step (check [] (.goto 0)) testing = .running initial := rfl
    rw [again] at moved
    cases moved
    cases rest with
    | hit _ pass => contradiction
    | more _ fresh _ _ => exact fresh rfl rfl

-- The containing loop can diverge if every reached evaluation finishes.
private def forever : Program where
  entry := 0
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨[.storageLive 0], .goto 1⟩,
      ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool true))], .goto 1⟩]
  }]

example : AssertionHolds forever 0 := by
  mir_assert (Plan.loop 1 (fun _ : Unit => []) (fun _ => True))

end AssertionTests

namespace SomeLang.Runtime.AssertionTests
open Assertion SomeLang.Proof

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

-- The check succeeds after two steps. Only the third step restores the
-- complete initial state and proves all future iterations.
example : Runtime.AssertionHoldsAt (proof true (.goto 0)) 0 0 := by
  fail_if_success mir_assert fuel 2
  mir_assert fuel 3

example (world : FFI.World) : Runtime.AssertionHoldsAt (proof true (.goto 0)) 0 0 world := by
  mir_assert fuel 3

private def onEntry (v : Bool) : State :=
  match init (proof v) [] with
  | .running s => s
  | _ => default

private def atCheck : State :=
  match step (onEntry false) with
  | .running s => s
  | _ => default

-- The default scheduler is legal. A stopped evaluation cannot use fairness
-- as a reason to skip the failed check.
example : ¬Runtime.AssertionHolds (proof false) 0 := by
  intro h
  obtain ⟨s, start, visits⟩ := h.check [] ⟨rfl, by simp⟩
  have initOk : init (proof false) [] = .running (onEntry false) := rfl
  rw [initOk] at start
  cases start
  obtain ⟨t, move, must⟩ := (visits _ .refl none trivial).2 0 rfl
  have moved : step (onEntry false) = .running atCheck := rfl
  rw [moved] at move
  cases move
  obtain ⟨n, pass, _⟩ := must.default
  cases n with
  | zero => contradiction
  | succ k =>
    have stopped (i : Nat) : trace atCheck (fun _ => none) (i + 1) =
        .stopped (.failed ⟨0, 0, 1⟩ (.assertionFailed 0)) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [trace, ih]
    simp [atTime, stopped] at pass

-- A dispatch can change which occurrence of this body executes next.
private def ready : State where
  program := proof true
  stack := [{id := 3, body := 0, block := 0, locals := #[]}]
  extra := {
    tasks := (default : Extra).tasks.insert 1 {
      stack := [{id := 8, body := 0, block := 0, operation := 1, locals := #[]}] }
    ready := {front := [1]} }

example : event 0 0 ready none = .start 3 := by decide +kernel
example : event 0 0 ready (some 1) = .passed 8 := by decide +kernel
example : event 0 0 ready (some 1) ≠ .passed 3 := by decide +kernel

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
