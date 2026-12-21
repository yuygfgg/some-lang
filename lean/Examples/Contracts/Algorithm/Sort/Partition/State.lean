import Examples.Contracts.Algorithm.Sort.Base
import SomeLang.Proof.Phase

/-!
The partition pass preserves the input multiset and returns the comparator.
Depth bounds both recursive calls and tail iterations. The inner scans use
the distance between their cursors as a second measure.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

abbrev Window := Int × Int × Int × List UInt8
abbrev Samples := Int × Int × Int × Int × Bool × Bool × Int
abbrev Scan := Window × Int × Int × Samples
abbrev Cuts := Window ⊕ Scan ⊕ Scan ⊕ Scan ⊕ Scan

def arguments (xs : List UInt8) (lo hi depth : Int) : List Value :=
  [.uniqueSlice (.int .u8) (.bytes xs), .int .usize lo, .int .usize hi, .int .usize depth,
    .int .usize 16, compareBytes]

def post (xs : List UInt8) (out : Outcome) : Prop :=
  ∃ ys : List UInt8, out = .returned compareBytes [.present (.buffer (.int .u8) (.bytes ys))] ∧
    (ys.length = xs.length ∧ ys.Perm xs)

/-- Recursive calls have strictly smaller depth, possibly with a different slice. -/
def Smaller (limit : Nat) : Prop :=
  ∀ (xs : List UInt8) (lo hi depth : Int), IntTy.usize.inRange xs.length →
    (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length) → IntTy.usize.inRange depth → depth.toNat < limit →
    ∃ ys : List UInt8, (ys.length = xs.length ∧ ys.Perm xs) ∧
      Returns partitionRuns [.uniqueSlice (.int .u8) (.bytes xs), .int .usize lo, .int .usize hi,
        .int .usize depth, .int .usize 16, compareBytes] compareBytes
        [.present (.buffer (.int .u8) (.bytes ys))]

def valid (xs : List UInt8) (s : Window) : Prop :=
  let (lo, hi, depth, ys) := s
  0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length ∧ IntTy.usize.inRange depth ∧
    ys.length = xs.length ∧ ys.Perm xs

def active (xs : List UInt8) (limit : Nat) (s : Scan) : Prop :=
  let ((lo, hi, depth, _), left, right, _) := s
  valid xs s.1 ∧ depth.toNat < limit ∧ lo ≤ left ∧ left < hi ∧ lo ≤ right ∧ right < hi

def windowValues (s : Window) : List Value :=
  let (lo, hi, depth, ys) := s
  arguments ys lo hi depth

-- The sample variables remain live until the end of the outer iteration.
-- Their values no longer affect control flow once the pivot is in place.
def scanValues (s : Scan) : List Value :=
  let (w, left, right, step, a, b, c, ab, bc, pivot) := s
  windowValues w ++ [.int .usize (w.2.1 - 1), .int .usize step, .int .usize a, .int .usize b,
    .int .usize c, .bool ab, .bool bc, .int .usize pivot, .int .usize left, .int .usize right]

-- At most four units per byte suffice for the two directional scans.
-- A complete outer iteration always consumes one unit of depth.
def outerRank (s : Window) : Nat := 2 ^ 67 * s.2.2.1.toNat

def innerRank (s : Scan) (phase : Nat) : Nat :=
  outerRank s.1 + 4 * (s.2.2.1 - s.2.1).toNat + phase

-- At loop2 an exhausted interval only needs to place its pivot.
-- A nonempty one must still advance both scans before returning here.
def plan (xs : List UInt8) (limit : Nat) : Plan Cuts :=
  let scan := fun block rank => Plan.loop block scanValues (active xs limit) rank
  Plan.join
    (Plan.loop order.functions.partition_runs.loop0 windowValues
      (fun w => valid xs w ∧ w.2.2.1.toNat ≤ limit) outerRank)
    (Plan.join (scan order.functions.partition_runs.loop1 (fun s => innerRank s 1))
      (Plan.join (scan order.functions.partition_runs.loop2
          (fun s => innerRank s (if s.2.1 < s.2.2.1 then 4 else 1)))
        (Plan.join (scan order.functions.partition_runs.loop3 (fun s => innerRank s 3))
          (scan order.functions.partition_runs.loop4 (fun s => innerRank s 2)))))

theorem afterSwap {i j : Nat} {xs ys : List UInt8}
    (eq : ys.Perm xs) (hi : i < ys.length) (hj : j < ys.length) :
    (swapAt ys i j).Perm xs :=
  (swapAt_perm hi hj).trans eq

attribute [scoped simp] active valid innerRank outerRank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem start (xs : List UInt8) (lo hi depth : Int) (limit : Nat)
    (size : IntTy.usize.inRange xs.length) (range : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length)
    (fuel : IntTy.usize.inRange depth) (cap : depth.toNat ≤ limit) :
    (plan xs limit).entry partitionRuns (arguments xs lo hi depth) (post xs) := by
  unfold arguments compareBytes
  mir_vcg_phase

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
