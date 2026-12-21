import Examples.Contracts.Algorithm.Sort.Order

/-! The sample routine takes two or three comparisons to select a median. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Model

def median3 (xs : List UInt8) (a b c : Nat) : Nat :=
  let ab := decide (byteAt xs a < byteAt xs b)
  let bc := decide (byteAt xs b < byteAt xs c)
  if ab = bc then b
  else if decide (byteAt xs a < byteAt xs c) = ab then c else a

/-- At least two samples lie on each side of the median, counting ties. -/
def IsMedian (a b c m : Int) : Prop :=
  ((a ≤ m ∧ b ≤ m) ∨ (b ≤ m ∧ c ≤ m) ∨ (c ≤ m ∧ a ≤ m)) ∧
  ((m ≤ a ∧ m ≤ b) ∨ (m ≤ b ∧ m ≤ c) ∨ (m ≤ c ∧ m ≤ a))

theorem median3_selects_median (xs : List UInt8) (a b c : Nat) :
    let i := median3 xs a b c
    (i = a ∨ i = b ∨ i = c) ∧
      IsMedian (byteAt xs a) (byteAt xs b) (byteAt xs c) (byteAt xs i) := by
  simp only [median3]
  split <;> first | grind [IsMedian] | split <;> grind [IsMedian]

end SomeLang.Examples.Contracts.Algorithm.Sort.Model
