import SomeLang.Proof.Assertion

/-! Select concrete entry callbacks while preserving the full runtime graph. -/
namespace SomeLang.Runtime.SelectionTests
open SomeLang.Proof

private def callback (value : Bool) : Body where
  locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.bool, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .constant (.bool value) 1], .ret⟩]

-- The first and third arguments share a signature. A third implementation
-- of the same signature captures an integer. The middle input is a guard.
private def pair : Program where
  entry := 0
  layouts := [.callable [[], [], [.int .i32]]]
  bodies := [{
    locals := [⟨.aggregate 0, .parameter⟩, ⟨.bool, .parameter⟩, ⟨.aggregate 0, .parameter⟩,
      ⟨.unit, .returnValue⟩, ⟨.exclusive (.aggregate 0), .temporary⟩, ⟨.bool, .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.bool, .temporary⟩]
    entry := 0, returnLocal := 3
    blocks := [
      ⟨[.proofStart 0, .proofAssert 0 (.local 1), .proofStart 1,
        .storageLive 3, .storageLive 4, .storageLive 5, .storageLive 6, .storageLive 7,
        .borrowExclusive 0 4], .call (.callable 0 [1, 2, 3]) [.local 4] 5 1⟩,
      ⟨[.borrowExclusive 2 4], .call (.callable 2 [1, 2, 3]) [.local 4] 6 2⟩,
      ⟨[], .branch (.local 5) 3 4⟩,
      ⟨[.unary .not (.local 6) 7], .goto 5⟩,
      ⟨[.constant (.bool false) 7], .goto 5⟩,
      ⟨[.proofAssert 1 (.local 7)], .ret⟩] },
    callback true, callback false, callback false]

private def tags : Selection.Tags := [some 0, none, some 1]

-- The selected callbacks must return true and false respectively.
set_option maxHeartbeats 1800000
example : SelectedHoldsAt pair 0 0 tags .requirement := by some_auto
example : SelectedHoldsAt pair 0 1 tags (.reach [0]) := by some_auto
example : SelectedHoldsAt pair 0 1 tags .assertion := by some_auto
example : SelectedHoldsWith pair 0 1 tags .assertion [] := by some_auto

example : True := by
  fail_if_success
    have : SelectedHoldsAt pair 0 1 [some 0, none, some 0] .assertion := by some_auto
  fail_if_success
    have : SelectedHoldsAt pair 0 1 tags (.reach []) := by some_auto
  trivial

-- Filtering out every possible value must not prove any statement.
example : ¬ SelectedHoldsAt pair 0 1 [some 9] .assertion := by
  intro h
  obtain ⟨args, ⟨types, valid⟩, allowed⟩ := h.inhabited
  change args.map Value.ty = [.aggregate 0, .bool, .aggregate 0] at types
  cases args with
  | nil => contradiction
  | cons v vs =>
    have keep := ((Selection.accepts_cons ..).mp allowed).1
    have shape := (valid v (.head _)).2
    have head := (List.cons.inj types).1
    cases v <;> try contradiction
    case aggregate id tag fields =>
      cases Ty.aggregate.inj head
      change tag = some 9 at keep
      subst tag
      simp [pair, Value.matchesLayout, Layout.checkedMembers, Layout.members] at shape

end SomeLang.Runtime.SelectionTests
