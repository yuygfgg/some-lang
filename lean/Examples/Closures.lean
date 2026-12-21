import SomeLang.Compiler
import SomeLang.Proof

/-!
Prove the captured callbacks at their own entries. Test the calls from
the enclosing functions, where the first result becomes the next input.
-/

namespace SomeLang.Examples.Closures
open SomeLang.Proof

-- closures.lang:6:1
-- fn offset(n: i64, bias: i64) -> i64
some_lang offset from "closures.lang" function "offset"

-- closures.lang:11:1
-- fn counter(start: i64) -> i64
some_lang counter from "closures.lang" function "counter"

-- closures.lang:34:1
-- fn adjusted(n: i64, bias: i64, subtract: bool, enabled: bool) -> i64
some_lang adjusted from "closures.lang" function "adjusted"

/-- A read-only capture must be returned unchanged. -/
def checkedResult (expected : Int) (capture : Value) : Outcome → Prop
  | .returned v updates =>
    IntTy.i64.inRange expected ∧ v = .int .i64 expected ∧ updates = [.present capture]
  | .failed _ (.abort .arithmeticOverflow) => ¬IntTy.i64.inRange expected
  | _ => False

def biasCell (bias : Int) : Value :=
  .aggregate offset.functions.closure0.layout (some offset.functions.closure0.tag)
    (.present (.int .i64 bias) .nil)

theorem offset_callback (n bias : Int) (hn : IntTy.i64.inRange n) (hb : IntTy.i64.inRange bias) :
    Total {offset with entry := offset.functions.closure0}
      [.unique (biasCell bias), .int .i64 n] (checkedResult (n + bias) (biasCell bias)) := by
  unfold biasCell
  mir_vcg <;> simp [checkedResult] <;> first | omega | exact ⟨by omega, rfl⟩

-- The compiler supplies the environment layout and tag separately from
-- the function number. The exclusive argument carries the updated counter.
def counterCell (x : Int) : Value :=
  .aggregate counter.functions.closure0.layout (some counter.functions.closure0.tag)
    (.present (.int .i64 x) .nil)

theorem next_correct (x : Int) (hx : IntTy.i64.inRange x) (room : IntTy.i64.inRange (x + 1)) :
    Returns {counter with entry := counter.functions.closure0} [.unique (counterCell x)]
      (.int .i64 (x + 1)) [.present (counterCell (x + 1))] := by
  unfold counterCell
  mir_vcg

theorem next_overflow (x : Int) (hx : IntTy.i64.inRange x) (full : ¬IntTy.i64.inRange (x + 1)) :
    Aborts {counter with entry := counter.functions.closure0} [.unique (counterCell x)]
      .arithmeticOverflow := by
  unfold counterCell
  mir_vcg

-- A named function captures nothing. The other two implementations have
-- identical signatures and capture one integer each.
def adjustedValue (n bias : Int) (subtract enabled : Bool) : Int :=
  if !enabled then n else if subtract then n - bias - bias else n + bias + bias

def identityCell : Value :=
  .aggregate adjusted.functions.closure0.layout (some adjusted.functions.closure0.tag) .nil

theorem identity_callback (n : Int) (hn : IntTy.i64.inRange n) :
    Returns {adjusted with entry := adjusted.functions.closure0}
      [.unique identityCell, .int .i64 n] (.int .i64 n) [.present identityCell] := by
  mir_vcg

def adjustment (subtract : Bool) : Runtime.Program :=
  {adjusted with entry := if subtract then adjusted.functions.closure1 else adjusted.functions.closure2}

def adjustmentCell (bias : Int) (subtract : Bool) : Value :=
  .aggregate adjusted.functions.closure1.layout
    (some (if subtract then adjusted.functions.closure1.tag else adjusted.functions.closure2.tag))
    (.present (.int .i64 bias) .nil)

theorem adjustment_callback (n bias : Int) (subtract : Bool)
    (hn : IntTy.i64.inRange n) (hb : IntTy.i64.inRange bias) :
    Total (adjustment subtract) [.unique (adjustmentCell bias subtract), .int .i64 n]
      (checkedResult (if subtract then n - bias else n + bias) (adjustmentCell bias subtract)) := by
  cases subtract <;> unfold adjustment adjustmentCell <;> mir_vcg
  all_goals simp [checkedResult] <;> first | omega | exact ⟨by omega, rfl⟩

private def check (name : String) (p : Runtime.Program) (args : List Value) (expected : Int) :
    IO Unit := do
  let actual := (Runtime.execute p args 512).observe
  if IntTy.i64.inRange expected then
    unless actual == .stopped (.returned (.int .i64 expected)) do
      throw <| IO.userError s!"{name} returned {repr actual} for {repr args}"
  else
    let .stopped (.failed _ (.abort .arithmeticOverflow)) := actual
      | throw <| IO.userError s!"{name} missed an overflow for {repr args}"

-- Exercise both calls. Include overflow in either invocation and the
-- disabled case, which chooses the named identity function.
run_cmd do
  let lo : Int := -9223372036854775808
  let hi : Int := 9223372036854775807
  for n in [lo, -2, 10, hi - 1, hi] do
    check "counter" counter [.int .i64 n] (n + 2)
    for bias in [lo, -1, 0, 1, hi] do
      check "offset" offset [.int .i64 n, .int .i64 bias] (n + bias + bias)
      for subtract in [false, true] do
        for enabled in [false, true] do
          check "adjusted" adjusted [.int .i64 n, .int .i64 bias, .bool subtract, .bool enabled]
            (adjustedValue n bias subtract enabled)

end SomeLang.Examples.Closures
