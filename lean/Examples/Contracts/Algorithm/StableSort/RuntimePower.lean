import Examples.Contracts.Algorithm.StableSort.Image
import Examples.Contracts.Algorithm.StableSort.Power
import SomeLang.Std.Algorithm.NodePower
import SomeLang.Proof

/-! Instantiate the precompiled midpoint loop in the stable sort graph.
Entry and return are ordinary runtime transitions. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort
open SomeLang.Proof SomeLang.Std.Algorithm.NodePower

namespace RuntimePower

-- Extract the frame layout once. The setup proof must reconstruct the
-- entire state with the actual arguments in the proposed cells.
private def sample : Runtime.State :=
  let cut := Runtime.Assertion.fromEntry nodePower 0 0 {} 70 (List.replicate 4 (.int .usize 0))
  (cut.getD ([], default)).2

private def scope : Runtime.Assertion.Local.Scope :=
  let s := mir_checkpoint nodePower sample
  ⟨s, s.stack.headD default, 0, slotCount⟩

private theorem setup (p : Input) (owner : p.owner = 0) (size : p.n < 2^64)
    (lo : p.lo < p.mid) (mid : p.mid < p.hi) (hi : p.hi ≤ p.n) :
    Runtime.execute nodePower [.int .usize p.lo, .int .usize p.mid, .int .usize p.hi, .int .usize p.n]
      70 = .running (start scope p) := by
  rcases p with ⟨owner, lo, mid, hi, n⟩
  dsimp only at *
  subst owner
  mir_step

private theorem last (p : Input) (a b u v power : Nat) :
    (Runtime.run 14 (.running (stop scope p a b u v power))).observe =
      .stopped (.returned (.int .usize power)) := by
  mir_step

private theorem positive {n x y k : Int} (digits : Power n x y k) : 1 ≤ k := by
  induction digits <;> omega

-- Match the two machine words in each numerator with the unbounded
-- sum in the mathematical definition, even when the sum exceeds usize.
private theorem result (p : Input) {x y k : Int} (digits : Power p.n x y k)
    (fuel a b u v power : Nat) (remaining : k ≤ fuel) (parts : u ≤ p.n ∧ v ≤ p.n)
    (left : (a : Int) + u = x) (right : (b : Int) + v = y) (inside : x < y ∧ y < 2 * p.n) :
    (Runtime.run 14 (.running (advance scope p fuel a b u v power))).observe =
      .stopped (.returned (.int .usize (power + k - 1))) := by
  have pos := positive digits
  induction digits generalizing fuel a b u v power with
  | split low high =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    rw [advance, ite_eq_right (by omega), ite_eq_left (by omega), last]
    simp
  | zero low tail ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    rw [advance, ite_eq_right (by omega), ite_eq_right (by omega),
      ih fuel _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (positive tail)]
    congr 3
    omega
  | one high tail ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    rw [advance, ite_eq_left (by omega)]
    dsimp only
    rw [ih fuel _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (positive tail)]
    congr 3
    omega

private theorem computed (p : Input) (owner : p.owner = 0) (size : p.n < 2^64)
    (lo : p.lo < p.mid) (mid : p.mid < p.hi) (hi : p.hi ≤ p.n) (k : Int)
    (digits : Power p.n ((p.lo : Int) + p.mid) ((p.mid : Int) + p.hi) k) (bound : k ≤ 64) :
    Returns nodePower [.int .usize p.lo, .int .usize p.mid, .int .usize p.hi, .int .usize p.n]
      (.int .usize k) := by
  have adjust : (↑(1 : Nat) : Int) + k - 1 = k := by omega
  have done := result p digits 64 p.lo p.hi p.mid p.mid 1 bound (by omega) rfl (by omega) (by omega)
  rw [adjust] at done
  have entry := setup p owner size lo mid hi
  unfold Runtime.execute at entry
  have pass := segment scope (by decide +kernel) rfl (by decide +kernel) p lo mid hi size
  obtain ⟨steps, go⟩ := (pass.silent 0 0).exists_run
  refine ⟨70 + steps + 14, ?_⟩
  unfold SomeLang.execute Runtime.execute
  rw [Runtime.run_add, Runtime.run_add 70, entry, go]
  exact done

end RuntimePower

open RuntimePower in
/-- For every pair of adjacent nonempty runs, the compiled node_power
returns the first differing binary digit of the two run midpoints. -/
@[some_contract] theorem nodePower_correct (lo mid hi n : Int) (size : IntTy.usize.inRange n)
    (inside : 0 ≤ lo ∧ lo < mid ∧ mid < hi ∧ hi ≤ n) :
    Returns nodePower [.int .usize lo, .int .usize mid, .int .usize hi, .int .usize n]
      (.int .usize (firstDifference n (lo + mid) (mid + hi))) := by
  have valid : 0 ≤ lo + mid ∧ lo + mid < mid + hi ∧ mid + hi < 2 * n := by omega
  have digits := firstDifference_correct valid
  have bound := digits.bound size inside
  rw [IntTy.inRange_usize] at size
  obtain ⟨lo, rfl⟩ := Int.eq_ofNat_of_zero_le inside.1
  obtain ⟨mid, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ mid by omega)
  obtain ⟨hi, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le size.1
  exact computed ⟨0, lo, mid, hi, n⟩ rfl (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) _ digits bound

end SomeLang.Examples.Contracts.Algorithm.StableSort
