import Init

/-!
A stable transformation preserves a permutation and the complete subsequence
of records with each key. These properties compose across consecutive runs.
-/

namespace SomeLang.Std.Algorithm

variable {α : Type} {f : α → Nat} {xs ys zs : List α}

def OrderedBy (f : α → Nat) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => f a ≤ f b)

structure Preserves (f : α → Nat) (xs ys : List α) : Prop where
  perm : ys.Perm xs
  stable : ∀ k : Nat, ys.filter (fun a => f a == k) = xs.filter (fun a => f a == k)

theorem Preserves.refl (f : α → Nat) (xs : List α) : Preserves f xs xs :=
  ⟨.refl _, fun _ => rfl⟩

theorem Preserves.trans (h : Preserves f xs ys) (h' : Preserves f ys zs) :
    Preserves f xs zs :=
  ⟨h'.perm.trans h.perm, fun k => (h'.stable k).trans (h.stable k)⟩

theorem Preserves.append {xs' ys' : List α}
    (h : Preserves f xs ys) (h' : Preserves f xs' ys') :
    Preserves f (xs ++ xs') (ys ++ ys') := by
  refine ⟨h.perm.append h'.perm, ?_⟩
  intro k
  rw [List.filter_append, List.filter_append, h.stable, h'.stable]

/-- Only a strict descending run permits reversal. No two records in
that run have the same key. -/
theorem normalizeDescending (h : xs.Pairwise (fun a b => f b < f a)) :
    OrderedBy f xs.reverse ∧ Preserves f xs xs.reverse := by
  refine ⟨?_, List.reverse_perm xs, ?_⟩
  · rw [OrderedBy, List.pairwise_reverse]
    exact h.imp (fun step => Nat.le_of_lt step)
  intro k
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : f a = k
    · have empty : xs.filter (fun x => f x == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have lt : f b < f a := List.rel_of_pairwise_cons h hb
        simp [← ha, Nat.ne_of_lt lt]
      simp [List.reverse_cons, ha, empty]
    · simpa [List.reverse_cons, ha] using ih h.tail

/-- A right head selected before a left run has a smaller key than
every element of that left run. The move therefore preserves all ties. -/
private theorem takeRight {y : α} (smaller : ∀ a ∈ xs, f y < f a) :
    Preserves f (xs ++ y :: ys) (y :: (xs ++ ys)) := by
  refine ⟨List.perm_middle.symm, ?_⟩
  intro k
  by_cases hy : f y = k
  · have empty : xs.filter (fun x => f x == k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp [← hy, Nat.ne_of_gt (smaller a ha)]
    simp [hy, empty]
  · simp [hy]

theorem stableMerge (left : OrderedBy f xs) :
    Preserves f (xs ++ ys) (xs.merge ys fun a b => decide (f a ≤ f b)) := by
  induction xs generalizing ys with
  | nil => simpa using Preserves.refl f ys
  | cons x xs ih =>
    induction ys with
    | nil => simpa using Preserves.refl f (x :: xs)
    | cons y ys ih' =>
      rw [List.cons_merge_cons]
      split
      · exact (Preserves.refl f [x]).append (ih left.tail)
      · rename_i right
        have lt : f y < f x := Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr right))
        have smaller : ∀ a ∈ x :: xs, f y < f a := by
          rintro a ha
          rcases List.mem_cons.mp ha with rfl | hin
          · exact lt
          · exact Nat.lt_of_lt_of_le lt (List.rel_of_pairwise_cons left hin)
        exact (takeRight smaller).trans ((Preserves.refl f [y]).append ih')

theorem orderedMerge (left : OrderedBy f xs) (right : OrderedBy f ys) :
    OrderedBy f (xs.merge ys fun a b => decide (f a ≤ f b)) := by
  let le := fun a b => decide (f a ≤ f b)
  have trans : ∀ a b c, le a b → le b c → le a c := by simp [le]; omega
  have total : ∀ a b, le a b || le b a := by simp [le]; omega
  have l : xs.Pairwise (fun a b => le a b) := by simpa [le, OrderedBy] using left
  have r : ys.Pairwise (fun a b => le a b) := by simpa [le, OrderedBy] using right
  simpa only [le, OrderedBy, decide_eq_true_eq] using List.pairwise_merge trans total xs ys l r

private theorem head_le {a b : α} (ordered : OrderedBy f (a :: xs))
    (mem : b ∈ a :: xs) : f a ≤ f b := by
  rcases List.mem_cons.mp mem with rfl | later
  · exact Nat.le_refl _
  · exact List.rel_of_pairwise_cons ordered later

theorem Preserves.unique (same : Preserves f xs ys)
    (left : OrderedBy f xs) (right : OrderedBy f ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact same.perm.symm.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => exact same.perm.nil_eq.symm
    | cons y ys =>
      have xy := head_le left (same.perm.mem_iff.mp (List.mem_cons_self ..))
      have yx := head_le right (same.perm.mem_iff.mpr (List.mem_cons_self ..))
      have eq : f x = f y := Nat.le_antisymm xy yx
      have head : y = x := by
        have := same.stable (f y)
        simp [eq] at this
        exact this.1
      subst y
      refine congrArg (List.cons x) (ih ⟨same.perm.cons_inv, ?_⟩ left.tail right.tail)
      intro k
      have := same.stable k
      by_cases hit : f x = k <;> simpa [hit] using this

/-- The standard reference sort preserves each complete equal-key sublist. -/
theorem reference_correct (f : α → Nat) (xs : List α) :
    let output := xs.mergeSort (fun a b => decide (f a ≤ f b))
    OrderedBy f output ∧ Preserves f xs output := by
  let le := fun a b => decide (f a ≤ f b)
  have trans : ∀ a b c, le a b → le b c → le a c := by simp [le]; omega
  have total : ∀ a b, le a b || le b a := by simp [le]; omega
  have perm := List.mergeSort_perm xs le
  refine ⟨?_, perm, ?_⟩
  · simpa [le, OrderedBy] using List.pairwise_mergeSort trans total xs
  intro k
  let tag := fun a => f a == k
  have atKey : ∀ a ∈ xs.filter tag, f a = k := by simp [tag]
  have sorted : (xs.filter tag).Pairwise (fun a b => le a b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    simp [le, atKey _ (List.getElem_mem hi), atKey _ (List.getElem_mem hj)]
  have sub := List.sublist_mergeSort trans total sorted List.filter_sublist
  have all := sub.filter tag
  have fixed : (xs.filter tag).filter tag = xs.filter tag :=
    List.filter_eq_self.mpr (fun a mem => by simp [tag, atKey a mem])
  rw [fixed] at all
  exact (all.eq_of_length (perm.filter tag).length_eq.symm).symm

/-- Comparing against the canonical output checks exactly the ordered
permutation and equal-key subsequence requirements. -/
theorem eq_reference_iff (f : α → Nat) (xs ys : List α) :
    ys = xs.mergeSort (fun a b => decide (f a ≤ f b)) ↔
      OrderedBy f ys ∧ Preserves f xs ys := by
  obtain ⟨ordered, ref⟩ := reference_correct f xs
  constructor
  · rintro rfl
    exact ⟨ordered, ref⟩
  · rintro ⟨sorted, keep⟩
    exact Preserves.unique ⟨ref.perm.trans keep.perm.symm,
      fun k => (ref.stable k).trans (keep.stable k).symm⟩ sorted ordered

/-- Attach each record's original position before sorting. -/
def indexedSort (f : α → Nat) (xs : List α) : List (α × Nat) :=
  xs.zipIdx.mergeSort (fun a b => decide (f a.1 ≤ f b.1))

/-- Each key sees exactly the original sequence of indices. This also
distinguishes two occurrences of identical records. -/
theorem indexedSort_correct (f : α → Nat) (xs : List α) :
    let pairs := indexedSort f xs
    pairs.map Prod.fst = xs.mergeSort (fun a b => decide (f a ≤ f b)) ∧
    pairs.Perm xs.zipIdx ∧ OrderedBy (fun entry => f entry.1) pairs ∧
    ∀ k, (pairs.filter (fun entry => f entry.1 == k)).map Prod.snd =
      (xs.zipIdx.filter (fun entry => f entry.1 == k)).map Prod.snd := by
  obtain ⟨ordered, keep⟩ := reference_correct (fun p : α × Nat => f p.1) xs.zipIdx
  refine ⟨?_, keep.perm, ordered, fun k => congrArg (List.map Prod.snd) (keep.stable k)⟩
  rw [indexedSort, List.map_mergeSort (s := fun a b => decide (f a ≤ f b)) (by intros; rfl)]
  simp

/-- A stable result admits labels by original position. Within each key
the labels occur in exactly the same sequence as they did on input. -/
def OriginalIndices (f : α → Nat) (xs ys : List α) : Prop :=
  ∃ pairs : List (α × Nat), pairs.map Prod.fst = ys ∧ pairs.Perm xs.zipIdx ∧
    ∀ k, (pairs.filter (fun p => f p.1 == k)).map Prod.snd =
      (xs.zipIdx.filter (fun p => f p.1 == k)).map Prod.snd

theorem Preserves.originalIndices (keep : Preserves f xs ys) (ordered : OrderedBy f ys) :
    OriginalIndices f xs ys := by
  obtain ⟨values, perm, _, indices⟩ := indexedSort_correct f xs
  exact ⟨_, values.trans ((eq_reference_iff f xs ys).mpr ⟨ordered, keep⟩).symm,
    perm, indices⟩

/-- Test only keys that occur in the input. The permutation check
excludes new keys. This finite test reduces in the Lean kernel. -/
def checkOrder [DecidableEq α] (f : α → Nat) (stable : Bool) (xs ys : List α) : Bool :=
  decide (ys.Pairwise (fun a b => f a ≤ f b) ∧ ys.Perm xs ∧
    (stable → ∀ a ∈ xs, ys.filter (fun b => f b == f a) = xs.filter (fun b => f b == f a)))

theorem checkOrder_iff [DecidableEq α] (f : α → Nat) (stable : Bool) (xs ys : List α) :
    checkOrder f stable xs ys = true ↔
      OrderedBy f ys ∧ ys.Perm xs ∧ (stable → Preserves f xs ys ∧ OriginalIndices f xs ys) := by
  rw [checkOrder, decide_eq_true_eq]
  constructor
  · rintro ⟨ordered, perm, same⟩
    refine ⟨ordered, perm, fun required => ?_⟩
    have kept : Preserves f xs ys := by
      refine ⟨perm, ?_⟩
      intro k
      by_cases present : ∃ a ∈ xs, f a = k
      · obtain ⟨a, ha, rfl⟩ := present
        exact same required a ha
      · have missing : ∀ a ∈ xs, f a ≠ k := by simpa using present
        have missing' : ∀ a ∈ ys, f a ≠ k := fun a h => missing a (perm.mem_iff.mp h)
        rw [List.filter_eq_nil_iff.mpr (by simpa using missing'),
            List.filter_eq_nil_iff.mpr (by simpa using missing)]
    exact ⟨kept, kept.originalIndices ordered⟩
  · rintro ⟨ordered, perm, keep⟩
    exact ⟨ordered, perm, fun required a _ => (keep required).1.stable (f a)⟩

end SomeLang.Std.Algorithm
