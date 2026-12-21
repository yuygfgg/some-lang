import Examples.Contracts.Algorithm.Sort.Depth
import Examples.Contracts.Algorithm.Sort.Heap
import Examples.Contracts.Algorithm.Sort.Hoare
import Examples.Contracts.Algorithm.Sort.Insert
import Examples.Contracts.Algorithm.Sort.Partition
import Examples.Contracts.Algorithm.Sort.Partition.Pivot

/-!
The left recursion and the next iteration each use one unit of depth.
A repeated ancestor pivot lets the algorithm skip an entire equal class.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Model

inductive PartitionKind where
  | lomuto | hoare

def PartitionKind.divide : PartitionKind → List UInt8 → Nat → Nat → Bool → List UInt8 × Nat
  | .lomuto => Partition.lomuto
  | .hoare => Hoare.partition

theorem PartitionKind.divide_correct (kind : PartitionKind) {xs : List UInt8}
    {lo pivot : Nat} {equal : Bool} (inside : lo ≤ pivot ∧ pivot < xs.length)
    (prior : Partition.Prior xs lo (byteAt xs pivot) equal) :
    Partition.Result xs lo equal (kind.divide xs lo pivot equal) := by
  cases kind
  · exact Partition.lomuto_correct inside prior
  · exact Hoare.partition_correct inside prior

def duplicate (xs : List UInt8) (lo pivot : Nat) : Bool :=
  decide (0 < lo ∧ byteAt xs pivot ≤ byteAt xs (lo - 1))

def quickSort (kind : PartitionKind) (small : Nat) (xs : List UInt8) (lo depth : Nat) :
    List UInt8 :=
  if xs.length - lo ≤ small then
    byteOverwrite xs lo (Insertion.sort (byteSlice xs lo (xs.length - lo)))
  else match depth with
    | 0 => byteOverwrite xs lo (Heap.sort (byteSlice xs lo (xs.length - lo)))
    | d + 1 =>
      let pivot := choosePivot xs lo (xs.length - lo)
      let equal := duplicate xs lo pivot
      let (ys, cut) := kind.divide xs lo pivot equal
      let next := if equal then ys else
        byteOverwrite ys 0 (quickSort kind small (byteSlice ys 0 cut) lo d)
      quickSort kind small next (cut + 1) d
termination_by depth

private theorem afterLeft {xs ys : List UInt8} {lo cut : Nat} {equal : Bool}
    (inside : cut < ys.length) (divided : Partition.Divided xs lo equal ys cut) :
    let next := if equal then ys else byteOverwrite ys 0 (sorted (byteSlice ys 0 cut))
    next.Perm xs ∧ Prefix next (cut + 1) := by
  split
  · exact ⟨divided.perm, divided.skip (by assumption)⟩
  · exact ⟨(byteOverwrite_perm (sorted_perm _)).trans divided.perm,
      prefix_after_left inside divided.low divided.high⟩

/-- The pivot sampler requires at least eight positions. Both partition
strategies and every larger insertion threshold give the same byte order. -/
theorem quickSort_correct (kind : PartitionKind) (small : Nat) (large : 8 ≤ small)
    (xs : List UInt8) (lo depth : Nat) (inside : lo ≤ xs.length) (ready : Prefix xs lo) :
    quickSort kind small xs lo depth = sorted xs := by
  induction depth generalizing xs lo with
  | zero =>
    rw [quickSort]
    split
    · rw [Insertion.sort_correct, ready.finish inside]
    · rw [Heap.sort_correct, ready.finish inside]
  | succ d ih =>
    rw [quickSort]
    split
    · rw [Insertion.sort_correct, ready.finish inside]
    · let pivot := choosePivot xs lo (xs.length - lo)
      let equal := duplicate xs lo pivot
      have sample := choosePivot_correct xs lo (xs.length - lo) (by omega)
      have prior : Partition.Prior xs lo (byteAt xs pivot) equal :=
        ⟨ready, of_decide_eq_true⟩
      have result := kind.divide_correct (by unfold pivot; omega) prior
      generalize pair : kind.divide xs lo pivot equal = choice at result
      obtain ⟨ys, cut⟩ := choice
      obtain ⟨a, b, len, div⟩ := result
      simp only at a b len div
      have front := ih (byteSlice ys 0 cut) lo (by simp; omega) (div.ready.take cut)
      obtain ⟨perm, prefixOK⟩ := afterLeft (by omega) div
      have more := ih _ (cut + 1) (by rw [perm.length_eq]; omega) prefixOK
      have finish := run_sorted ((sorted_perm _).trans perm) (Run.ascending (sorted_pairwise _))
      simp only [pivot, equal] at pair
      simp only [pair, front]
      exact more.trans finish

end SomeLang.Examples.Contracts.Algorithm.Sort.Model
