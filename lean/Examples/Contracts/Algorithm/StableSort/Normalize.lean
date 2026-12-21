import Examples.Contracts.Algorithm.StableSort.Stability

/-!
Scan adjacent elements until the comparison changes. A descending run
must be strict. Otherwise reversing it could reverse two equal keys.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

variable {α : Type} {f : α → Nat} {xs ys : List α}

/-- A merge tree can combine only adjacent ranges in their original order.
A leaf is either nondecreasing or strictly decreasing. -/
inductive MergeTree (f : α → Nat) : List α → List α → Prop where
  | ascending {xs : List α} (ordered : OrderedBy f xs) : MergeTree f xs xs
  | descending {xs : List α} (strict : xs.Pairwise (fun a b => f b < f a)) : MergeTree f xs xs.reverse
  | join {left right a b} (l : MergeTree f left a) (r : MergeTree f right b) :
      MergeTree f (left ++ right) (a.merge b fun x y => decide (f x ≤ f y))

/-- The tree shape does not affect ordering, permutation, or stability. -/
theorem MergeTree.correct (tree : MergeTree f xs ys) :
    OrderedBy f ys ∧ Preserves f xs ys := by
  induction tree with
  | ascending h => exact ⟨h, .refl ..⟩
  | descending h => exact normalizeDescending h
  | join _ _ l r =>
    exact ⟨orderedMerge l.1 r.1, (l.2.append r.2).trans (stableMerge l.1)⟩

namespace Natural

/-- All elements after the first in the run, followed by the untouched suffix. -/
def scan (f : α → Nat) (down : Bool) (first : α) : List α → List α × List α
  | [] => ([], [])
  | a :: rest =>
    if decide (f a < f first) = down then
      let next := scan f down a rest
      (a :: next.1, next.2)
    else ([], a :: rest)

theorem scan_correct (f : α → Nat) (down : Bool) (first : α) (xs : List α) :
    let result := scan f down first xs
    result.1 ++ result.2 = xs ∧
      (first :: result.1).Pairwise (fun a b => decide (f b < f a) = down) := by
  induction xs generalizing first with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan]
    split
    · rename_i take
      obtain ⟨split, ordered⟩ := ih a
      refine ⟨by simp [split], List.pairwise_cons.mpr ⟨?_, ordered⟩⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | earlier
      · exact take
      have next := List.rel_of_pairwise_cons ordered earlier
      cases down <;> simp at take next ⊢ <;> omega
    · simp

/-- A block records the untouched source and the result of its merge tree. -/
structure Block (f : α → Nat) where
  input : List α
  output : List α
  valid : MergeTree f input output

-- Traverse each run structurally so the kernel can evaluate a certificate.
-- Consume right elements only while their keys are strictly smaller.
private def mergeBy (f : α → Nat) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys =>
    let next := mergeBy f xs
    let rec consume : List α → List α
      | [] => x :: xs
      | y :: ys => if f x ≤ f y then x :: next (y :: ys) else y :: consume ys
    consume ys
termination_by structural xs _ => xs

private theorem mergeBy_eq (f : α → Nat) (xs ys : List α) :
    mergeBy f xs ys = xs.merge ys (fun a b => decide (f a ≤ f b)) := by
  induction xs generalizing ys with
  | nil => simp [mergeBy]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeBy, mergeBy.consume]
    | cons y ys more =>
      rw [mergeBy] at more ⊢
      simp only [mergeBy.consume, List.cons_merge_cons, decide_eq_true_eq, ih, more]

def Block.join (l r : Block f) : Block f :=
  ⟨l.input ++ r.input, mergeBy f l.output r.output, by
    rw [mergeBy_eq]
    exact .join l.valid r.valid⟩

-- The first comparison selects the direction and admits the second
-- element. The next comparison starts at the third element.
private def startScan (f : α → Nat) (a : α) : List α → Bool × List α × List α
  | [] => (false, [], [])
  | b :: rest =>
    let down := decide (f b < f a)
    let next := scan f down b rest
    (down, b :: next.1, next.2)

private theorem startScan_eq (f : α → Nat) (a : α) (xs : List α) :
    (startScan f a xs).2 = scan f (startScan f a xs).1 a xs := by
  cases xs <;> simp [startScan, scan]

def firstRun (f : α → Nat) (a : α) (rest : List α) : Block f × List α :=
  let step := startScan f a rest
  let down := step.1
  let pair := step.2
  let input := a :: pair.1
  let output := if down then input.reverse else input
  have valid : MergeTree f input output := by
    have sorted := (scan_correct f down a rest).2
    rw [← startScan_eq f a rest] at sorted
    unfold output
    split
    · rename_i h
      apply MergeTree.descending
      exact sorted.imp (fun cmp => of_decide_eq_true (cmp.trans h))
    · rename_i h
      apply MergeTree.ascending
      exact sorted.imp (fun cmp => Nat.le_of_not_gt
        (of_decide_eq_false (cmp.trans (Bool.eq_false_iff.mpr h))))
  (⟨input, output, valid⟩, pair.2)

theorem firstRun_split (f : α → Nat) (a : α) (xs : List α) :
    (firstRun f a xs).1.input ++ (firstRun f a xs).2 = a :: xs := by
  simp only [firstRun, startScan_eq, List.cons_append]
  exact congrArg (List.cons a) (scan_correct f _ a xs).1

theorem firstRun_shorter (f : α → Nat) (a : α) (xs : List α) :
    (firstRun f a xs).2.length < (a :: xs).length := by
  have len := congrArg List.length (firstRun_split f a xs)
  simp only [firstRun, List.length_append, List.length_cons] at len ⊢
  omega

def runs (f : α → Nat) : List α → List (Block f)
  | [] => []
  | a :: xs =>
    let step := firstRun f a xs
    step.1 :: runs f step.2
termination_by xs => xs.length
decreasing_by exact firstRun_shorter f a xs

def source (blocks : List (Block f)) := blocks.flatMap Block.input

theorem source_runs (f : α → Nat) (xs : List α) : source (runs f xs) = xs := by
  induction xs using runs.induct f with
  | case1 => simp [runs, source]
  | case2 a xs step ih =>
    rw [runs]
    change (firstRun f a xs).1.input ++ source (runs f (firstRun f a xs).2) = _
    rw [ih, firstRun_split]

end Natural
end SomeLang.Examples.Contracts.Algorithm.StableSort
