import Examples.Contracts.Algorithm.Reverse

/-! Specify a reversal on a subrange of a larger slice. -/

namespace SomeLang.Examples.Reverse

-- reverse.lang:3:1
-- fn reverse_window(data: &mut [u8], start: usize, stop: usize) -> void
some_lang window from "reverse.lang" function "reverse_window"

/-- Reverse the half-open range from start to stop. -/
def reverseWindow (xs : List UInt8) (start stop : Nat) : List UInt8 :=
  xs.take start ++ (byteSlice xs start (stop - start)).reverse ++ xs.drop stop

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
