import Examples.Contracts.Algorithm.Reverse
import Examples.Contracts.Ascii.EqualCase
import Examples.Contracts.Bytes.Find

/-!
Use existing theorems for direct calls in a different source file.
The caller has its own body numbers, source locations and return layout.
-/

namespace SomeLang.Examples.Reuse

open SomeLang.Proof SomeLang.Examples.Contracts
open scoped SomeLang.Examples.Contracts.Ascii SomeLang.Examples.Contracts.Bytes

-- reuse.lang:5:1
-- fn matches(a: &[u8], b: &[u8], ignore_case: bool) -> bool
some_lang compareText from "reuse.lang" function "matches"

-- reuse.lang:10:1
-- fn flip(data: &mut [u8], value: u8) -> (u8, bool)
some_lang flip from "reuse.lang" function "flip"

-- reuse.lang:15:1
-- fn exchange(data: &mut [u8], i: usize, j: usize) -> void
some_lang exchange from "reuse.lang" function "exchange"

-- reuse.lang:19:1
-- fn find_text(data: &[u8], needle: &[u8]) -> Option<usize>
some_lang findText from "reuse.lang" function "find_text"

theorem matches_correct (a b : List UInt8) (ignoreCase : Bool)
    (ha : IntTy.usize.inRange a.length) (hb : IntTy.usize.inRange b.length) :
    Returns compareText [.bytes a, .bytes b, .bool ignoreCase]
      (.bool (if ignoreCase then Ascii.equalIgnoringCase a b else Bytes.sameBytes a b)) := by
  cases ignoreCase <;> mir_vcg using [Ascii.equalCase_correct, Bytes.equalBytes_correct]

section
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

def output (b : Int) : Value := .aggregate flip.resultLayout none (.ofList
  [.int .u8 (Ascii.toLower b), .bool (decide (48 ≤ b ∧ b ≤ 57))])

theorem flip_correct (xs : List UInt8) (b : Int) (size : IntTy.usize.inRange xs.length)
    (byte : IntTy.u8.inRange b) :
    Returns flip [.uniqueSlice (.int .u8) (.bytes xs), .int .u8 b]
      (output b) [.present (.buffer (.int .u8) (.bytes xs.reverse))] := by
  unfold output
  mir_vcg using [Algorithm.reverse_correct, Ascii.lower_correct, Ascii.isDigit_correct]

theorem exchange_correct (xs : List UInt8) (i j : Int) (size : IntTy.usize.inRange xs.length)
    (hi : 0 ≤ i ∧ i < xs.length) (hj : 0 ≤ j ∧ j < xs.length) :
    Returns exchange [.uniqueSlice (.int .u8) (.bytes xs), .int .usize i, .int .usize j]
      .unit [.present (.buffer (.int .u8) (.bytes (Algorithm.swapAt xs i.toNat j.toNat)))] := by
  mir_vcg using [Algorithm.swap_correct]

theorem exchange_outside (xs : List UInt8) (i j : Int)
    (hi : IntTy.usize.inRange i) (hj : IntTy.usize.inRange j)
    (outside : xs.length ≤ i ∨ xs.length ≤ j) :
    Aborts exchange [.uniqueSlice (.int .u8) (.bytes xs), .int .usize i, .int .usize j]
      .boundsFailure := by
  mir_vcg using [Algorithm.swap_outside]

end

theorem findText_correct (xs needle : List UInt8)
    (hx : IntTy.usize.inRange xs.length) (hn : IntTy.usize.inRange needle.length) :
    Returns findText [.bytes xs, .bytes needle] (Bytes.findResult xs needle) := by
  mir_vcg using [Bytes.findBytes_correct]

end SomeLang.Examples.Reuse
