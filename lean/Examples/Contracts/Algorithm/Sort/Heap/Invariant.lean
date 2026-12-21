import Examples.Contracts.Algorithm.Sort.Order

/-!
The prefix is a forest of max-heaps. Each root removed from the forest
joins a sorted suffix. During a sift, only one parent can be out of order.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Heap

/-- A parent has at most two children in the half-open heap prefix. -/
def Child (stop p c : Nat) : Prop :=
  2 * p < c ∧ c ≤ 2 * p + 2 ∧ c < stop

/-- Every suffix element is at least as large as all earlier elements. -/
def Suffix (ys : List UInt8) (stop : Nat) : Prop :=
  ∀ i j, i < j → stop ≤ j → j < ys.length → byteAt ys i ≤ byteAt ys j

structure Built (ys : List UInt8) (stop start : Nat) : Prop where
  suffix : Suffix ys stop
  edge : ∀ p c, start ≤ p → Child stop p c → byteAt ys c ≤ byteAt ys p

/-- The parent above the moving root bounds both children of the root.
Promoting the larger child therefore preserves the incoming edge. -/
structure Repair (ys : List UInt8) (stop start root : Nat) : Prop where
  suffix : Suffix ys stop
  reached : start ≤ root
  edge : ∀ p c, start ≤ p → Child stop p c → p ≠ root → byteAt ys c ≤ byteAt ys p
  above : ∀ p c, start ≤ p → Child stop p root → Child stop root c → byteAt ys c ≤ byteAt ys p

structure Largest (ys : List UInt8) (stop root c : Nat) : Prop where
  child : Child stop root c
  max : ∀ i, Child stop root i → byteAt ys i ≤ byteAt ys c

variable {xs ys : List UInt8} {stop start root child : Nat}

theorem initial (ys : List UInt8) : Built ys ys.length (ys.length / 2) := by
  constructor
  · intro i j _ after inside
    omega
  · rintro p c built ⟨lt, _, inside⟩
    omega

theorem Built.done (h : Built ys stop start) (perm : ys.Perm xs) (last : stop ≤ 1) :
    ys = sorted xs := by
  apply run_sorted perm
  intro i j lt hj
  exact decide_eq_false (Int.not_lt.mpr (h.suffix i j lt (by omega) hj))

theorem Built.extend (h : Built ys stop start) (prev : root + 1 = start) :
    Repair ys stop root root := by
  refine ⟨h.suffix, Nat.le_refl _, ?_, ?_⟩
  · intro p c hp link ne
    exact h.edge p c (by omega) link
  · rintro p c hp ⟨_, _, _⟩ _
    omega

private theorem Built.maximum (h : Built ys stop 0) (i : Nat) (hi : i < stop) :
    byteAt ys i ≤ byteAt ys 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases zero : i = 0
    · rw [zero]
      exact Int.le_refl _
    have earlier : (i - 1) / 2 < i := by omega
    exact Int.le_trans (h.edge _ i (Nat.zero_le _) ⟨by omega, by omega, hi⟩)
      (ih ((i - 1) / 2) earlier (by omega))

private theorem Suffix.swap (h : Suffix ys stop) (inside : stop ≤ ys.length)
    {a b : Nat} (ha : a < stop) (hb : b < stop) : Suffix (swapAt ys a b) stop := by
  intro i j lt after bound
  rw [swapAt_length] at bound
  have a' := Nat.lt_of_lt_of_le ha inside
  have b' := Nat.lt_of_lt_of_le hb inside
  rw [byteAt_swap a' b', byteAt_swap a' b']
  simp only [ite_eq_right (show b ≠ j by omega), ite_eq_right (show a ≠ j by omega)]
  apply h _ j _ after bound
  split <;> first | omega | split <;> omega

theorem Built.extract (h : Built ys stop 0) (inside : stop ≤ ys.length)
    {last : Nat} (smaller : last + 1 = stop) (pos : 0 < last) :
    Repair (swapAt ys 0 last) last 0 0 := by
  have a : 0 < ys.length := by omega
  have b : last < ys.length := by omega
  refine ⟨?_, Nat.le_refl _, ?_, ?_⟩
  · intro i j lt after bound
    by_cases head : j = last
    · subst j
      rw [byteAt_swap a b, byteAt_swap a b, ite_eq_left rfl]
      apply h.maximum
      split <;> first | omega | split <;> omega
    exact h.suffix.swap inside (by omega : 0 < stop) (by omega : last < stop)
      i j lt (by omega) bound
  · rintro p c hp ⟨lo, hi, endc⟩ ne
    rw [byteAt_swap a b, byteAt_swap a b]
    simp only [ite_eq_right (show last ≠ c by omega), ite_eq_right (show 0 ≠ c by omega),
      ite_eq_right (show last ≠ p by omega), ite_eq_right (Ne.symm ne)]
    exact h.edge p c hp ⟨lo, hi, by omega⟩
  · rintro p c _ ⟨_, _, _⟩ _
    omega

theorem Largest.left {right : Nat} (first : child = 2 * root + 1) (inside : child < stop)
    (next : right = child + 1) (ge : right < stop → byteAt ys right ≤ byteAt ys child) :
    Largest ys stop root child := by
  subst right
  refine ⟨⟨by omega, by omega, inside⟩, ?_⟩
  rintro i ⟨_, _, _⟩
  rcases show i = child ∨ i = child + 1 by omega with rfl | rfl
  · exact Int.le_refl _
  · exact ge (by omega)

theorem Largest.right {right : Nat} (first : child = 2 * root + 1) (inside : right < stop)
    (next : right = child + 1) (lt : byteAt ys child < byteAt ys right) :
    Largest ys stop root right := by
  subst right
  refine ⟨⟨by omega, by omega, inside⟩, ?_⟩
  rintro i ⟨_, _, _⟩
  rcases show i = child ∨ i = child + 1 by omega with rfl | rfl
  · exact Int.le_of_lt lt
  · exact Int.le_refl _

theorem Repair.finish (h : Repair ys stop start root)
    (ok : ∀ c, Child stop root c → byteAt ys c ≤ byteAt ys root) : Built ys stop start := by
  refine ⟨h.suffix, ?_⟩
  intro p c hp link
  by_cases atRoot : p = root
  · subst p
    exact ok c link
  exact h.edge p c hp link atRoot

theorem Repair.leaf (h : Repair ys stop start root) (leaf : stop / 2 ≤ root) :
    Built ys stop start := by
  apply h.finish
  rintro c ⟨_, _, _⟩
  omega

theorem Repair.settled (h : Repair ys stop start root) (big : Largest ys stop root child)
    (ok : byteAt ys child ≤ byteAt ys root) : Built ys stop start :=
  h.finish fun i link => Int.le_trans (big.max i link) ok

theorem Repair.step (h : Repair ys stop start root) (bound : stop ≤ ys.length)
    (big : Largest ys stop root child) (up : byteAt ys root < byteAt ys child) :
    Repair (swapAt ys root child) stop start child := by
  obtain ⟨⟨lo, hi, inside⟩, greatest⟩ := big
  have r : root < ys.length := by omega
  have c : child < ys.length := by omega
  have higher := h.reached
  have parent : byteAt (swapAt ys root child) root = byteAt ys child := by
    rw [byteAt_swap r c]
    simp [show child ≠ root by omega]
  have moved : byteAt (swapAt ys root child) child = byteAt ys root := by
    rw [byteAt_swap r c, ite_eq_left rfl]
  have same (i : Nat) (r' : i ≠ root) (c' : i ≠ child) :
      byteAt (swapAt ys root child) i = byteAt ys i := by
    rw [byteAt_swap r c, ite_eq_right (Ne.symm c'), ite_eq_right (Ne.symm r')]
  refine ⟨h.suffix.swap bound (by omega) inside, by omega, ?_, ?_⟩
  · rintro p i hp link ne
    obtain ⟨low, high, _⟩ := link
    by_cases promotes : p = root
    · subst p
      rw [parent]
      by_cases shifted : i = child
      · rw [shifted, moved]
        exact Int.le_of_lt up
      rw [same i (by omega) shifted]
      exact greatest i ⟨low, high, by omega⟩
    rw [same p promotes ne]
    by_cases incoming : i = root
    · subst i
      rw [parent]
      exact h.above p child hp ⟨low, high, by omega⟩ ⟨lo, hi, inside⟩
    rw [same i incoming (by omega)]
    exact h.edge p i hp ⟨low, high, by omega⟩ promotes
  · rintro p i _ ⟨_, _, _⟩ link
    obtain ⟨low, high, fits⟩ := link
    rw [show p = root by omega, parent, same i (by omega) (by omega)]
    exact h.edge child i (by omega) ⟨low, high, fits⟩ (by omega)

end SomeLang.Examples.Contracts.Algorithm.Sort.Heap
