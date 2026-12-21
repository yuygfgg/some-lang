import Examples.Contracts.Algorithm.Reverse

/-! Reuse the standard reversal theorem for one window of a larger slice. -/

namespace SomeLang.Examples.Reverse
open SomeLang.Proof SomeLang.Examples.Contracts.Algorithm
open scoped SomeLang.ByteUpdates

-- reverse.lang:3:1
-- fn reverse_window(data: &mut [u8], start: usize, stop: usize) -> void
some_lang window from "reverse.lang" function "reverse_window"

/-- Reverse the half-open range from start to stop. -/
def reverseWindow (xs : List UInt8) (start stop : Nat) : List UInt8 :=
  xs.take start ++ (byteSlice xs start (stop - start)).reverse ++ xs.drop stop

attribute [local cbv_opaque] reverseWindow Nat.add

theorem window_correct (xs : List UInt8) (start stop : Int) (size : IntTy.usize.inRange xs.length)
    (bounds : 0 ≤ start ∧ start ≤ stop ∧ stop ≤ xs.length) :
    Returns window [.uniqueSlice (.int .u8) (.bytes xs), .int .usize start, .int .usize stop]
      .unit [.present (.buffer (.int .u8) (.bytes (reverseWindow xs start.toNat stop.toNat)))] := by
  mir_vcg using [reverseBytes_correct]
  simp only [byteOverwrite, reverseWindow, List.length_reverse, byteSlice_length]
  rw [show start.toNat + min (stop - start).toNat (xs.length - start.toNat) = stop.toNat by omega,
      show (stop - start).toNat = stop.toNat - start.toNat by omega]

theorem window_outside (xs : List UInt8) (start stop : Int)
    (hstart : IntTy.usize.inRange start) (hstop : IntTy.usize.inRange stop)
    (outside : stop < start ∨ xs.length < stop) :
    Aborts window [.uniqueSlice (.int .u8) (.bytes xs), .int .usize start, .int .usize stop]
      .boundsFailure := by
  simp at hstart hstop
  mir_vcg using [reverseBytes_correct]

@[simp] theorem reverseWindow_length (xs : List UInt8) {start stop : Nat}
    (ordered : start ≤ stop) (fit : stop ≤ xs.length) :
    (reverseWindow xs start stop).length = xs.length := by
  simp [reverseWindow]
  omega

/-- Every position outside the range keeps its original value. -/
theorem get_reverseWindow (xs : List UInt8) {start stop i : Nat}
    (ordered : start ≤ stop) (fit : stop ≤ xs.length) :
    (reverseWindow xs start stop)[i]? =
      xs[if start ≤ i ∧ i < stop then start + stop - 1 - i else i]? := by
  have front : (xs.take start).length = start := by simp <;> omega
  have middle : (byteSlice xs start (stop - start)).length = stop - start := by simp <;> omega
  simp only [reverseWindow, List.getElem?_append, List.length_append, List.length_reverse,
    front, middle]
  by_cases earlier : i < start
  · simp [earlier, show i < start + (stop - start) by omega, show ¬start ≤ i by omega]
  by_cases inside : i < stop
  · have h : i - start < (byteSlice xs start (stop - start)).length := by omega
    simp only [show i < start + (stop - start) by omega, ite_true, earlier, ite_false,
      List.getElem?_reverse h, middle]
    simp [byteSlice, show stop - start - 1 - (i - start) < stop - start by omega,
      show start ≤ i by omega, inside]
    congr 1
    omega
  · simp [inside, show ¬i < start + (stop - start) by omega]
    congr 1
    omega

end SomeLang.Examples.Reverse
