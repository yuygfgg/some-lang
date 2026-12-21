import Examples.Contracts.Algorithm.StableSort.Indices

/-! A destination table maps each source position to a distinct output position. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

structure Destinations (xs : List UInt8) (ds : List Nat) (ys : List UInt8) : Prop where
  perm : ds.Perm (List.range xs.length)
  size : ys.length = xs.length
  get : ∀ i, i < xs.length → xs[i]? = ys[indexAt ds i]?

theorem Destinations.length {xs ds ys} (h : Destinations xs ds ys) : ds.length = xs.length := by
  simpa using h.perm.length_eq

theorem Destinations.valid {xs ds ys} (h : Destinations xs ds ys)
    (size : IntTy.usize.inRange xs.length) : ValidIndices ds :=
  fun i mem => ValidIndices.range size i (h.perm.mem_iff.mp mem)

end SomeLang.Examples.Contracts.Algorithm.StableSort
