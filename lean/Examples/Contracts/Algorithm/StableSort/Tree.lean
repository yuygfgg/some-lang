import Examples.Contracts.Algorithm.StableSort.Normalize
import Examples.Contracts.Algorithm.StableSort.Power

/-!
Powersort associates a boundary power with each pair of adjacent natural
runs. Pending left children form a stack. Closing a boundary merges a
left child into the right child that has just become complete.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort
open Natural

variable {α : Type} {f : α → Nat}

namespace Schedule

abbrev Pending (f : α → Nat) := List (Natural.Block f × Int)

/-- The most recent boundary is at the head of the stack. -/
def before (stack : Pending f) (current : List α) : List α :=
  stack.foldl (fun xs entry => entry.1.input ++ xs) current

theorem before_append (stack : Pending f) (xs ys : List α) :
    before stack (xs ++ ys) = before stack xs ++ ys := by
  induction stack generalizing xs with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [before, List.foldl_cons, List.append_assoc] using ih (entry.1.input ++ xs)

def close (limit : Int) (current : Natural.Block f) : Pending f → Natural.Block f × Pending f
  | [] => (current, [])
  | (left, power) :: rest =>
    if limit ≤ power then close limit (left.join current) rest
    else (current, (left, power) :: rest)

theorem close_source (limit : Int) (current : Natural.Block f) (stack : Pending f) :
    before (close limit current stack).2 (close limit current stack).1.input =
      before stack current.input := by
  induction stack generalizing current with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨left, power⟩
    rw [close]
    split
    · exact ih (left.join current)
    · rfl

/-- Boundary powers strictly decrease from the top of the stack. -/
def Decreasing (stack : Pending f) : Prop := stack.Pairwise (fun a b => b.2 < a.2)

theorem close_decreasing (limit : Int) (current : Natural.Block f) (stack : Pending f)
    (ok : Decreasing stack) :
    Decreasing (((close limit current stack).1, limit) :: (close limit current stack).2) := by
  induction stack generalizing current with
  | nil => simp [close, Decreasing]
  | cons entry rest ih =>
    rcases entry with ⟨left, power⟩
    rw [close]
    split
    · exact ih _ ok.tail
    · rename_i stop
      refine List.pairwise_cons.mpr ⟨?_, ok⟩
      intro item mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact Int.lt_of_not_ge stop
      · exact Int.lt_trans (List.rel_of_pairwise_cons ok old) (Int.lt_of_not_ge stop)

def finish (current : Natural.Block f) (stack : Pending f) : Natural.Block f :=
  stack.foldl (fun right entry => entry.1.join right) current

theorem finish_source (current : Natural.Block f) (stack : Pending f) :
    (finish current stack).input = before stack current.input := by
  induction stack generalizing current with
  | nil => rfl
  | cons entry rest ih => exact ih (entry.1.join current)

/-- Compute each power from the original neighboring runs, before either
is merged with any earlier range. -/
def build (n lo : Nat) (current : Natural.Block f) (stack : Pending f) :
    List (Natural.Block f) → Natural.Block f
  | [] => finish current stack
  | next :: rest =>
    let mid := lo + current.input.length
    let hi := mid + next.input.length
    let power := firstDifference n (lo + mid) (mid + hi)
    let closed := close power current stack
    build n mid next ((closed.1, power) :: closed.2) rest

theorem build_source (n lo : Nat) (current : Natural.Block f) (stack : Pending f)
    (runs : List (Natural.Block f)) :
    (build n lo current stack runs).input = before stack current.input ++ source runs := by
  induction runs generalizing lo current stack with
  | nil => simp [build, finish_source, source]
  | cons next rest ih =>
    rw [build, ih]
    simp only [before, List.foldl_cons, source, List.flatMap_cons]
    rw [← before, before_append, close_source, before, List.append_assoc]

end Schedule

/-- The list algorithm uses the same adjacent natural runs, midpoint
powers and merge order as the recursive implementation. -/
def powerSort (f : α → Nat) (xs : List α) : List α :=
  match runs f xs with
  | [] => []
  | first :: rest => (Schedule.build xs.length 0 first [] rest).output

theorem powerSort_tree (f : α → Nat) (xs : List α) : MergeTree f xs (powerSort f xs) := by
  have original := source_runs f xs
  unfold powerSort
  cases h : runs f xs with
  | nil =>
    rw [h] at original
    rw [← original]
    exact .ascending .nil
  | cons first rest =>
    rw [h] at original
    have ok := (Schedule.build xs.length 0 first [] rest).valid
    rw [Schedule.build_source] at ok
    change MergeTree f (source (first :: rest)) _ at ok
    rwa [original] at ok

theorem powerSort_correct (f : α → Nat) (xs : List α) :
    OrderedBy f (powerSort f xs) ∧ Preserves f xs (powerSort f xs) :=
  (powerSort_tree f xs).correct

end SomeLang.Examples.Contracts.Algorithm.StableSort
