import SomeLang.Runtime.Assertion.Local.Proof

/-!
Skip the scalar loop of algorithm::depth_limit in any matching runtime
frame. Prove the whole segment once. A caller checks the two blocks,
the isolated local cells and the arithmetic bounds.
-/

namespace SomeLang.Std.Algorithm
open SomeLang.Runtime SomeLang.Runtime.Assertion SomeLang.Runtime.Assertion.Local

namespace DepthLimit

private def clear (i : Nat) := Op.drop {base := i} .assignmentOverwrite
private def copyTo (i j : Nat) := Op.copy {base := i} {base := j}
private def number (x : Nat) : Value := .int .usize x
private def load (x i : Nat) := Op.constant (number x) {base := i}
private def applyOp (op : BinaryOp) (i j k : Nat) :=
  Op.binary op (.local i) (.local j) {base := k}

private def testOps :=
  [clear 4, copyTo 0 4, clear 5, load 1 5, clear 6, applyOp .gt 4 5 6]

private def bodyOps :=
  [clear 7, copyTo 0 7, clear 8, load 2 8, clear 9, applyOp .div 7 8 9, .store 0 (.local 9),
   clear 10, copyTo 3 10, clear 11, load 2 11, clear 12, applyOp .add 10 11 12, .store 3 (.local 12),
   .cleanup [7, 8, 9, 10, 11, 12] .scopeExit]

/-- The captured test and body must match both operations and terminators. -/
def matchesLoop (b : Body) : Bool :=
  match b.blocks[1]?, b.blocks[2]? with
  | some (Block.mk test (.branch (.local 6) 2 3)), some (Block.mk body (.goto 1)) =>
      decide (test = testOps ∧ body = bodyOps)
  | _, _ => false

private structure Loop (c : Scope) : Prop where
  safe : c.Safe
  width : c.width = 13
  test : c.code.blocks[1]? = some ⟨testOps, .branch (.local 6) 2 3⟩
  body : c.code.blocks[2]? = some ⟨bodyOps, .goto 1⟩

variable {c : Scope}

private theorem recognize (safe : c.safe) (width : c.width = 13)
    (code : matchesLoop c.code) : Loop c := by
  unfold matchesLoop at code
  split at code
  · obtain ⟨rfl, rfl⟩ := of_decide_eq_true code
    exact ⟨Scope.safe_of_true safe, width, by assumption, by assumption⟩
  · contradiction

private def word (owner i n : Nat) := slot (owner + i) (.int .usize) (some (number n))
private def vacant (owner i : Nat) := slot (owner + i) (.int .usize) none
private def flag (owner : Nat) (b : Bool) := slot (owner + 6) .bool (some (.bool b))

private def header (a n d : Nat) :=
  [word a 0 n, vacant a 1, vacant a 2, word a 3 d, word a 4 n, word a 5 1,
    flag a (decide ((n : Int) > 1)), vacant a 7, vacant a 8, vacant a 9, vacant a 10,
    vacant a 11, vacant a 12]

private theorem half (n : Nat) (valid : n < 2^64) :
    Numeric.binary .div (number n) (number 2) = .ok (number (n / 2)) := by
  simp [Numeric.binary, Numeric.binaryInt, Numeric.divide, Numeric.checked, number, IntTy.signed]
  omega

private theorem add (d : Nat) (valid : d + 2 < 2^64) :
    Numeric.binary .add (number d) (number 2) = .ok (number (d + 2)) := by
  simp [Numeric.binary, Numeric.binaryInt, Numeric.checked, number]
  omega

private theorem advance (loop : Loop c) (a n d : Nat) (gt : 1 < n)
    (valid : n < 2^64) (room : d + 2 < 2^64) :
    Timed (c.state 1 6 (header a n d)) (c.state 1 6 (header a (n / 2) (d + 2))) 23 := by
  have width := loop.width
  have test : termAt c 1 6 = some (.branch (.local 6) 2 3) := by
    rw [termAt, loop.test]
    rfl
  have yes : (header a n d)[6]? = some (flag a true) := by simp [header, show (n : Int) > 1 by omega]
  refine Timed.prepend (Local.branch (a := a + 6) (test := true) loop.safe test (by omega) yes) ?_
  simp only [↓reduceIte, header]
  local_ops loop loop.body [half n valid, add d room]
  local_cleanup loop loop.body
  refine Timed.prepend (Local.go (target := 1) loop.safe (by rw [termAt, loop.body]; rfl)) ?_
  local_ops loop loop.test [rfl]
  exact .refl _

-- The transfer reaches the last loop test with size = 1. It does not
-- enter the return block or execute any caller instruction.
private theorem finish (loop : Loop c) (a n d : Nat) (positive : 0 < n)
    (valid : n < 2^64) (room : d + 2 * n.log2 < 2^64) :
    Timed (c.state 1 6 (header a n d)) (c.state 1 6 (header a 1 (d + 2 * n.log2))) (23 * n.log2) := by
  by_cases gt : 1 < n
  · have eq : n.log2 = (n / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left (show 2 ≤ n from gt)]
    rw [eq, Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm d]
    refine Timed.prepend (advance loop a n d gt valid (by omega)) ?_
    exact finish loop a (n / 2) (d + 2) (by omega) (by omega) (by omega)
  · rw [show n = 1 by omega]
    exact .refl _
termination_by n
decreasing_by omega

/-- The scalar cells just before the loop branch. -/
def atGuard (c : Scope) (owner n d : Nat) := c.state 1 6 (header owner n d)

/-- Complete the loop at its exact runtime cost. Zero never enters the body. -/
theorem segment (c : Scope) (safe : c.safe) (width : c.width = 13) (code : matchesLoop c.code)
    (owner n : Nat) (valid : n < 2^64) :
    Timed (atGuard c owner n 0) (atGuard c owner (min n 1) (2 * n.log2)) (23 * n.log2) := by
  by_cases zero : n = 0
  · subst n
    exact .refl _
  have small : n.log2 < 64 := (Nat.log2_lt zero).mpr valid
  rw [Nat.min_eq_right (by omega)]
  simpa only [atGuard, Nat.zero_add] using
    finish (recognize safe width code) owner n 0 (by omega) valid (by omega)

-- Check just the two complete blocks and the live part of the frame.
-- The caller can place the function at any index in its own program.
private def run (s : State) : Option State :=
  match s.stack.head? with
  | none => none
  | some f =>
    if f.block = 1 ∧ f.operation = 6 ∧ f.work.isEmpty ∧
        matchesLoop (s.program.bodies[f.body]?.getD default) then
      match f.locals[0]? with
      | none => none
      | some base =>
        match s.cells.get? base with
        | some (Cell.mk owner _ _ (some (.scalar (.int .usize (.ofNat n))))) =>
          let c : Scope := ⟨s, f, base, 13⟩
          if decide (1 < n ∧ n < 2^64) && c.safe &&
              matchesCells s.cells base (header owner n 0) then
            some (atGuard c owner 1 (2 * n.log2))
          else none
        | _ => none
    else none

private theorem valid {s t : State} (ok : run s = some t) : Segment s t := by
  unfold run at ok
  split at ok
  · contradiction
  rename_i f frame
  split at ok
  case isFalse => contradiction
  rename_i pc
  split at ok
  · contradiction
  rename_i base address
  split at ok
  all_goals try contradiction
  rename_i owner ty live n src
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨gt, fits⟩, safe⟩, cells⟩ := accepted
  let c : Scope := ⟨s, f, base, 13⟩
  have atStart : c.state f.block f.operation (header owner n 0) = s :=
    Scope.match_start (c := c) frame (List.isEmpty_iff.mp pc.2.2.1) cells
  rw [pc.1, pc.2.1] at atStart
  have step := segment c safe rfl pc.2.2.2 owner n fits
  rw [Nat.min_eq_right (by omega), atGuard, atStart] at step
  cases ok
  exact step.toSegment

end DepthLimit

/-- A successful match consumes every iteration of the ipnsort depth
loop and leaves the final branch to the ordinary runtime. -/
def depthLimitChunk : Chunk where
  run := DepthLimit.run
  valid := by
    intro body site s t ok
    have segment := DepthLimit.valid ok
    exact ⟨segment.silent body site, fun ret {_} h rest => segment.resume ret h rest⟩

end SomeLang.Std.Algorithm
