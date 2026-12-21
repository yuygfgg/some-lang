import Examples.Contracts.Algorithm.StableSort.Routing

/-! Compute one destination per source position. Equal keys take the
left position before the right position. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

namespace Routing

def fill (xs : List UInt8) (ds : List Nat) (mid left right out : Nat) : List Nat :=
  if out < xs.length then
    if left < mid ∧ (right = xs.length ∨
        (byteAt xs left).tdiv 16 ≤ (byteAt xs right).tdiv 16) then
      fill xs (ds.set left out) mid (left + 1) right (out + 1)
    else
      fill xs (ds.set right out) mid left (right + 1) (out + 1)
  else ds
termination_by xs.length - out

theorem fill_correct {xs : List UInt8} {ds : List Nat} {mid left right out : Nat}
    (len : ds.length = xs.length) (h : Routing xs ds mid left right out)
    (bounds : left ≤ mid ∧ mid ≤ right ∧ right ≤ xs.length)
    (count : out + mid = left + right) :
    Destinations xs (fill xs ds mid left right out) (combine xs mid) := by
  rw [fill]
  split
  · split
    · apply fill_correct (by simp [len]) (h.takeLeft len (by omega) (by omega) (by omega)
        (by intro; omega)) (by omega) (by omega)
    · apply fill_correct (by simp [len]) (h.takeRight len (by omega) (by omega) (by omega)
        (by intro; omega)) (by omega) (by omega)
  · have a : left = mid := by omega
    have b : right = xs.length := by omega
    have c : out = xs.length := by omega
    rw [a, b, c] at h
    exact h.finish len
termination_by xs.length - out
decreasing_by all_goals omega

end Routing

namespace Model

def mergeDestinations (xs : List UInt8) (ds : List Nat) (mid : Nat) : List Nat :=
  Routing.fill xs ds mid 0 mid 0

theorem mergeDestinations_correct {xs : List UInt8} {ds : List Nat} {mid : Nat}
    (len : ds.length = xs.length) (inside : mid ≤ xs.length) :
    Destinations xs (mergeDestinations xs ds mid) (combine xs mid) :=
  Routing.fill_correct len (.initial ..) (by omega) (by omega)

end Model
end SomeLang.Examples.Contracts.Algorithm.StableSort
