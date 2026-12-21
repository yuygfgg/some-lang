import Examples.Contracts.Algorithm.Reverse

namespace SomeLang.Examples.Contracts.Algorithm.Sort

theorem swapAt_perm {xs : List UInt8} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (swapAt xs i j).Perm xs := by
  have step := Array.swap_perm (xs := xs.toArray) (i := i) (j := j)
    (by simpa using hi) (by simpa using hj)
  simpa [swapAt, hi, hj] using Array.perm_iff_toList_perm.mp step

end SomeLang.Examples.Contracts.Algorithm.Sort
