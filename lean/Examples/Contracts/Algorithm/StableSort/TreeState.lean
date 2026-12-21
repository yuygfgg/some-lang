import Examples.Contracts.Algorithm.StableSort.Merge
import Examples.Contracts.Algorithm.StableSort.IndexSlices
import Examples.Contracts.Algorithm.StableSort.Ranges

/-!
One tree frame owns an ordered interval and the next normalized run. A
recursive child leaves the prefix before its first run intact. Its parent
can therefore merge the two ordered intervals and reuse the child's lookahead.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort.Tree
open Model

theorem suffixLength (xs ys : List UInt8) (i : Nat)
    (ok : i + ys.length ≤ xs.length) : (byteOverwrite xs i ys).length = xs.length := by
  simp only [byteOverwrite, List.length_append, List.length_take, List.length_drop]
  omega

theorem mergedLength (xs : List UInt8) (i n k : Nat) :
    (byteOverwrite xs i (combine (byteSlice xs i n) k)).length = xs.length := by
  simp [byteOverwrite]
  omega

theorem usedLength (ds : List Nat) (n : Nat) (fit : n ≤ ds.length) :
    (indexOverwrite ds 0 (List.range n)).length = ds.length := by
  simp [indexOverwrite]
  omega

abbrev Cursor := Int × Int × Int × List UInt8 × List Nat

def ready (xs : List UInt8) (lo first : Int) (s : Cursor) : Prop :=
  let (mid, right, power, ys, ds) := s
  first ≤ mid ∧ mid ≤ right ∧ right ≤ xs.length ∧ 0 ≤ power ∧ power ≤ xs.length ∧
  (0 < power → mid < right) ∧ (power = 0 → mid = xs.length) ∧
  ys.length = xs.length ∧ ds.length = xs.length ∧ ValidIndices ds ∧
  Stable xs ys ∧ ys.take lo.toNat = xs.take lo.toNat ∧
  SortedRange ys lo mid ∧ SortedRange ys mid right

theorem exhausted {xs : List UInt8} {ds : List Nat} {lo first : Int}
    (len : ds.length = xs.length) (valid : ValidIndices ds)
    (last : first = xs.length) (sorted : SortedRange xs lo first) :
    ready xs lo first (xs.length, xs.length, 0, xs, ds) := by
  subst first
  refine ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, by omega, by omega, by omega,
    rfl, len, valid, .refl .., rfl, sorted, ?_⟩
  simp [SortedRange, Ordered, OrderedBy]

theorem started {xs ys : List UInt8} {ds : List Nat} {lo first length power : Int}
    (len : ds.length = xs.length) (valid : ValidIndices ds)
    (inside : 0 ≤ lo ∧ lo < first ∧ first < xs.length)
    (sorted : SortedRange xs lo first)
    (scan : Normalized (byteSlice xs first.toNat (xs.length - first.toNat)) length ys)
    (p : 0 < power ∧ power ≤ xs.length) :
    ready xs lo first (first, first + length, power, byteOverwrite xs first.toNat ys, ds) := by
  obtain ⟨stable, same, left, right⟩ := normalizedSuffix (by omega) sorted scan
  unfold Normalized at scan
  simp only [byteSlice_length, Nat.min_self] at scan
  refine ⟨Int.le_refl _, by omega, by omega, by omega, p.2, by omega, by omega,
    stable.perm.length_eq, len, valid, stable, take_before (by omega) same, left, right⟩

private theorem reuse {ds : List Nat} {n : Nat} (valid : ValidIndices ds)
    (size : IntTy.usize.inRange n) (fits : n ≤ ds.length) :
    let next := indexOverwrite ds 0 (List.range n)
    next.length = ds.length ∧ ValidIndices next := by
  simp only [indexOverwrite, List.take_zero, List.nil_append, List.length_append,
    List.length_range, Nat.zero_add, List.length_drop]
  refine ⟨by omega, ?_⟩
  intro i mem
  rcases List.mem_append.mp mem with old | rest
  · exact ValidIndices.range size i old
  · exact valid i (List.mem_of_mem_drop rest)

theorem advanced {xs ys zs : List UInt8} {ds es : List Nat}
    {lo first mid right power hi boundary next : Int}
    (size : IntTy.usize.inRange xs.length) (inside : 0 ≤ lo ∧ lo < first)
    (parent : ready xs lo first (mid, right, power, ys, ds))
    (child : ready ys mid right (hi, boundary, next, zs, es)) :
    let data := byteSlice zs lo.toNat (hi - lo).toNat
    let merged := mergeRuns data (indexSlice es 0 data.length) (mid - lo).toNat
    ready xs lo first (hi, boundary, next, byteOverwrite zs lo.toNat merged.1,
      indexOverwrite es 0 merged.2) := by
  obtain ⟨min, mr, _, _, _, _, _, len, _, _, keep, same, sorted, _⟩ := parent
  obtain ⟨rh, hb, finish, nonneg, bound, more, last, len', n, valid, keep', same',
    sorted', lookahead⟩ := child
  obtain ⟨stable, prefixEq, merged, after⟩ :=
    mergedRange (by omega) (sorted.of_take same') sorted' lookahead
  have cap : (byteSlice zs lo.toNat (hi - lo).toNat).length ≤ es.length := by
    rw [byteSlice_length]
    omega
  dsimp only
  rw [mergeRuns_correct (by rw [indexSlice_length]; omega)
    (by rw [byteSlice_length]; omega)]
  obtain ⟨full, work⟩ := reuse valid
    (by simp only [IntTy.inRange_usize] at *; omega) cap
  exact ⟨by omega, hb, by omega, nonneg, by omega, more, by omega,
    stable.perm.length_eq.trans (len'.trans len), full.trans (n.trans len), work,
    keep.trans (keep'.trans stable), prefixEq.trans ((take_before (by omega) same').trans same),
    merged, after⟩

/-- A zero threshold can return only after consuming the complete input. -/
theorem root {xs : List UInt8} {first : Int} {r : Cursor} (valid : ready xs 0 first r)
    (stop : r.2.2.1 ≤ 0) :
    r.2.2.2.1.length = xs.length ∧ r.2.2.2.2.length = xs.length ∧
      Stable xs r.2.2.2.1 ∧ Ordered r.2.2.2.1 := by
  obtain ⟨_, _, _, nonneg, _, _, exhausted, len, full, _, stable, _, ordered, _⟩ := valid
  have finish : r.1 = xs.length := exhausted (by grind)
  rw [SortedRange, finish, Int.toNat_natCast, ← len, List.take_length] at ordered
  exact ⟨len, full, stable, ordered⟩

end SomeLang.Examples.Contracts.Algorithm.StableSort.Tree
