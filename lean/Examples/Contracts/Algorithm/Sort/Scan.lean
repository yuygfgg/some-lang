import Examples.Contracts.Algorithm.Sort.Quick

/-! Model the initial natural run, the small-input shortcut and the
depth-limited sort for either partition strategy. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Model

def runEnd (xs : List UInt8) (down : Bool) (i : Nat) : Nat :=
  if i < xs.length ∧ decide (byteAt xs i < byteAt xs (i - 1)) = down then
    runEnd xs down (i + 1)
  else i
termination_by xs.length - i

theorem runEnd_correct {xs : List UInt8} {down : Bool} {i : Nat} (run : Run xs i down)
    (inside : 0 < i ∧ i ≤ xs.length) :
    Run xs (runEnd xs down i) down ∧
      (Run xs xs.length down → runEnd xs down i = xs.length) := by
  rw [runEnd]
  split
  · rename_i take
    exact runEnd_correct (run.advance inside.1 take.2) (by omega)
  · rename_i stop
    refine ⟨run, fun whole => ?_⟩
    by_cases more : i < xs.length
    · exact False.elim (stop ⟨more, whole (i - 1) i (by omega) more⟩)
    · omega
termination_by xs.length - i
decreasing_by omega

def PartitionKind.limit : PartitionKind → Nat
  | .lomuto => 32
  | .hoare => 16

def ipnsort (kind : PartitionKind) (xs : List UInt8) : List UInt8 :=
  if xs.length < 2 then xs
  else
    let down := decide (byteAt xs 1 < byteAt xs 0)
    if runEnd xs down 2 = xs.length then
      if down then xs.reverse else xs
    else if xs.length ≤ kind.limit then Insertion.sort xs
    else quickSort kind kind.limit xs 0 (depthLimit xs.length)

theorem ipnsort_correct (kind : PartitionKind) (xs : List UInt8) : ipnsort kind xs = sorted xs := by
  unfold ipnsort
  split
  · exact sorted_tiny (by omega)
  have scan := (runEnd_correct (initial_run xs) (by omega)).1
  dsimp only
  split
  · rename_i complete
    rw [complete] at scan
    split
    · rename_i desc
      rw [desc] at scan
      exact run_sorted (List.reverse_perm _) scan.reverse
    · rename_i asc
      rw [Bool.eq_false_iff.mpr asc] at scan
      exact run_sorted (.refl _) scan
  split
  · exact Insertion.sort_correct _
  · exact quickSort_correct kind _ (by cases kind <;> decide) xs 0 _ (by omega) (.empty _)

end SomeLang.Examples.Contracts.Algorithm.Sort.Model
