import Examples.Contracts.Algorithm.StableSort.Destinations
import Examples.Contracts.Algorithm.StableSort.Runs

/-!
Record the destination of each selected source position. The unconsumed
suffix of the specification is the merge of the two remaining ranges.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

private def picked (mid left right i : Nat) : Prop :=
  i < left ∨ mid ≤ i ∧ i < right

private noncomputable def remaining (xs : List UInt8) (mid left right : Nat) :=
  ((xs.take mid).drop left).merge (xs.drop right) fun a b => decide (key a ≤ key b)

structure Routing (xs : List UInt8) (ds : List Nat) (mid left right out : Nat) : Prop where
  rest : (combine xs mid).drop out = remaining xs mid left right
  get : ∀ i, picked mid left right i → xs[i]? = (combine xs mid)[indexAt ds i]?
  filled : ∀ k, k < out → ∃ i, picked mid left right i ∧ ds[i]? = some k

namespace Routing

variable {xs : List UInt8} {ds : List Nat} {mid left right out : Nat}

theorem initial (xs : List UInt8) (ds : List Nat) (mid : Nat) :
    Routing xs ds mid 0 mid 0 := by
  exact ⟨by simp [remaining, combine], by simp [picked]; omega, by simp⟩

private theorem advance {left' right' source : Nat}
    (h : Routing xs ds mid left right out)
    (len : ds.length = xs.length) (inside : source < xs.length)
    (fresh : ¬ picked mid left right source)
    (positions : ∀ i, picked mid left' right' i ↔ picked mid left right i ∨ i = source)
    (step : remaining xs mid left right = xs[source] :: remaining xs mid left' right') :
    Routing xs (ds.set source out) mid left' right' (out + 1) := by
  have sourceIn : source < ds.length := by omega
  have next := h.rest.trans step
  constructor
  · rw [← List.drop_drop, next]
    rfl
  · intro i hi
    rcases (positions i).mp hi with old | rfl
    · have ne : source ≠ i := by rintro rfl; exact fresh old
      simpa [indexAt, List.getElem?_set, ne] using h.get i old
    · have equal := congrArg (fun xs => xs[0]?) next
      simpa [indexAt, sourceIn, inside] using equal.symm
  · intro k hk
    by_cases eq : k = out
    · exact ⟨source, (positions source).mpr (.inr rfl),
        by simp [eq, sourceIn]⟩
    · obtain ⟨i, old, value⟩ := h.filled k (by omega)
      have ne : source ≠ i := by rintro rfl; exact fresh old
      exact ⟨i, (positions i).mpr (.inl old), by simp [ne, value]⟩

-- The table and the output have the same length. Coverage therefore
-- excludes duplicate destinations and positions outside the output.
private theorem perm {indices : List Nat} (distinct : indices.Nodup)
    (len : ds.length = indices.length) (cover : indices ⊆ ds) : ds.Perm indices := by
  induction indices generalizing ds with
  | nil => simp_all
  | cons a indices ih =>
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (cover (List.mem_cons_self ..))
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply ih distinct.tail (by simp at len ⊢; omega)
    intro b hb
    have ne : b ≠ a := by rintro rfl; exact (List.nodup_cons.mp distinct).1 hb
    simpa [ne] using cover (List.mem_cons_of_mem a hb)

theorem finish (h : Routing xs ds mid mid xs.length xs.length) (len : ds.length = xs.length) :
    Destinations xs ds (combine xs mid) := by
  refine ⟨perm List.nodup_range (by simpa) ?_, combine_length .., ?_⟩
  · intro k hk
    obtain ⟨i, _, atIndex⟩ := h.filled k (List.mem_range.mp hk)
    exact List.mem_iff_getElem?.mpr ⟨i, atIndex⟩
  · intro i hi
    exact h.get i (by unfold picked; omega)

theorem takeLeft (h : Routing xs ds mid left right out) (len : ds.length = xs.length)
    (hl : left < mid) (hm : mid ≤ right) (hr : right ≤ xs.length)
    (first : right < xs.length → (byteAt xs left).tdiv 16 ≤ (byteAt xs right).tdiv 16) :
    Routing xs (ds.set left out) mid (left + 1) right (out + 1) := by
  have inside : left < xs.length := by omega
  refine advance h len inside (by unfold picked; omega) (by unfold picked; omega) ?_
  unfold remaining
  have leftIn : left < (xs.take mid).length := by simp; omega
  rw [List.drop_eq_getElem_cons leftIn, List.getElem_take]
  by_cases rightIn : right < xs.length
  · have keys : key xs[left] ≤ key xs[right] := by
      simpa [key_at inside, key_at rightIn] using first rightIn
    rw [List.drop_eq_getElem_cons rightIn, List.cons_merge_cons, ite_eq_left (by simpa)]
  · simp [List.drop_of_length_le (by omega : xs.length ≤ right)]

theorem takeRight (h : Routing xs ds mid left right out) (len : ds.length = xs.length)
    (hl : left ≤ mid) (hm : mid ≤ right) (hr : right < xs.length)
    (first : left < mid → (byteAt xs right).tdiv 16 < (byteAt xs left).tdiv 16) :
    Routing xs (ds.set right out) mid left (right + 1) (out + 1) := by
  refine advance h len hr (by unfold picked; omega) (by unfold picked; omega) ?_
  unfold remaining
  rw [List.drop_eq_getElem_cons hr]
  by_cases leftIn : left < mid
  · have inside : left < xs.length := by omega
    have keys : key xs[right] < key xs[left] := by
      simpa [key_at inside, key_at hr] using first leftIn
    have inLeft : left < (xs.take mid).length := by simp; omega
    rw [List.drop_eq_getElem_cons inLeft, List.getElem_take, List.cons_merge_cons,
      ite_eq_right (by simpa)]
  · simp [List.drop_of_length_le (by simp; omega : (xs.take mid).length ≤ left)]

end Routing
end SomeLang.Examples.Contracts.Algorithm.StableSort
