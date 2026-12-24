import SomeLang

/-! Program safety and assertion visits are independent obligations. -/

namespace ForeignTests
open SomeLang.Runtime

example (out : Outcome) : Assertion.scan 0 0 0 [] (.stopped out) = none := rfl

example (pc : SomeLang.Point) (fault : SomeLang.Fault) :
    Assertion.scan 0 0 0 [7] (.stopped (.failed pc fault)) = some (.failed fault) := rfl

example (pc : SomeLang.Point) : ¬ValidStep (.stopped (.failed pc .foreignContract)) := by
  intro valid
  contradiction

example (pc : SomeLang.Point) : ValidStep (.stopped (.failed pc (.assertionFailed 0))) := rfl

-- Quantify over both the entry argument and the independent external
-- reply. The call may stop or wait before it reaches the selected site.
private def compareReply (check : SomeLang.BinaryOp) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .u8, .parameter⟩, ⟨.int .u8, .temporary⟩, ⟨.bool, .temporary⟩,
      ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3], .call (.direct 1) [] 1 1⟩,
      ⟨[.binary .lt (.local 0) (.local 1) 2], .branch (.local 2) 2 3⟩,
      ⟨[.drop 2 .lastUse, .proofStart 0, .binary check (.local 0) (.local 1) 2,
        .proofAssert 0 (.local 2)], .ret⟩,
      ⟨[], .ret⟩]
  }, {
    locals := [⟨.int .u8, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨[.storageLive 0], .external ⟨"read_byte", ⟨[], .int .u8⟩, []⟩⟩, ⟨[], .ret⟩]
  }]

example : AssertionHoldsWith (compareReply .le) 0 0 [] := by some_auto

example : True := by
  fail_if_success
    have : AssertionHoldsWith (compareReply .eq) 0 0 [] := by some_auto
  trivial

-- Each array element and handle has its own path. There is no host word
-- limit on a symbolic handle identity.
open SomeLang.FFI in
example :
    ∃ choices, (Scalar.record "Block" [("items", .array (.int .i8) 2), ("owner", .handle)]).draw
      choices = .record [.array [.int (-128), .int 127], .handle (2^70)] := by
  apply Scalar.draw_iff.mpr
  simp [Scalar.accepts, acceptsFields]

end ForeignTests
