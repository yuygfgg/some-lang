import SomeLang.Runtime.Assertion.Local.Proof

/-!
Check the scalar loop of `algorithm::node_power` in a caller's own program.
Each common midpoint bit advances a pair of numerators. The first
different bit selects the return block. The runtime performs the return.
-/

namespace SomeLang.Std.Algorithm
open SomeLang.Runtime SomeLang.Runtime.Assertion SomeLang.Runtime.Assertion.Local

namespace NodePower

private def number (x : Nat) := Value.int .usize x
private def clear (i : Nat) := Op.drop {base := i} .assignmentOverwrite
private def read (i j : Nat) := [clear j, Op.copy {base := i} {base := j}]
private def load (x : Value) (i : Nat) := [clear i, Op.constant x {base := i}]
private def binary (op : BinaryOp) (i j k : Nat) :=
  [clear k, Op.binary op (.local i) (.local j) {base := k}]

-- Compare with or subtract the complement n - part.
private def complement (op : BinaryOp) (value part tmp : Nat) :=
  read value tmp ++ read 3 (tmp + 1) ++ read part (tmp + 2) ++
  binary .sub (tmp + 1) (tmp + 2) (tmp + 3) ++ binary op tmp (tmp + 3) (tmp + 4)

private def upper :=
  complement .sub 6 10 22 ++ [.store 6 (.local 26)] ++
  complement .sub 8 12 27 ++ [.store 8 (.local 31)] ++ load .unit 21 ++
  [.cleanup [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] .scopeExit]

private def lower :=
  load .unit 38 ++ read 6 39 ++ read 10 40 ++ binary .add 39 40 41 ++ [.store 6 (.local 41)] ++
  read 8 42 ++ read 12 43 ++ binary .add 42 43 44 ++ [.store 8 (.local 44)] ++ load .unit 21 ++
  [.cleanup [32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44] .scopeExit]

private def carry :=
  read 6 45 ++ [.store 10 (.local 45)] ++ read 8 46 ++ [.store 12 (.local 46)] ++
  read 14 47 ++ load (number 1) 48 ++ binary .add 47 48 49 ++ [.store 14 (.local 49),
    .cleanup [16, 17, 18, 19, 20, 21, 45, 46, 47, 48, 49] .scopeExit]

/-- Slots 16 through 49 hold the loop temporaries. The loop leaves
the final, uninhabited slot untouched. -/
def slotCount := 50

private structure Loop (c : Scope) : Prop where
  safe : c.Safe
  width : c.width = slotCount
  test : c.code.blocks[1]? = some ⟨load (.bool true) 15, .goto 2⟩
  left : c.code.blocks[2]? = some ⟨complement .ge 6 10 16, .branch (.local 20) 4 5⟩
  one : c.code.blocks[4]? = some ⟨upper, .goto 6⟩
  right : c.code.blocks[5]? = some ⟨complement .ge 8 12 32, .branch (.local 36) 7 8⟩
  next : c.code.blocks[6]? = some ⟨carry, .goto 1⟩
  zero : c.code.blocks[8]? = some ⟨lower, .goto 6⟩

/-- Check all blocks that the summary can visit. -/
def matchesLoop (b : Body) : Bool :=
  match b.blocks with
  | _ :: ⟨test, .goto 2⟩ :: ⟨left, .branch (.local 20) 4 5⟩ :: _ :: ⟨one, .goto 6⟩ ::
    ⟨right, .branch (.local 36) 7 8⟩ :: ⟨next, .goto 1⟩ :: _ :: ⟨zero, .goto 6⟩ :: _ =>
      decide (test = load (.bool true) 15 ∧ left = complement .ge 6 10 16 ∧
        one = upper ∧ right = complement .ge 8 12 32 ∧ next = carry ∧ zero = lower)
  | _ => false

variable {c : Scope}

private theorem recognize (safe : c.safe) (width : c.width = slotCount)
    (code : matchesLoop c.code) : Loop c := by
  unfold matchesLoop at code
  split at code
  · rename_i blocks
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true code
    refine ⟨Scope.safe_of_true safe, width, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [blocks] <;> rfl
  · contradiction

/-- Live arguments and the first slot's allocation identifier. -/
structure Input where
  owner : Nat
  lo : Nat
  mid : Nat
  hi : Nat
  n : Nat

private def word (p : Input) (i n : Nat) := slot (p.owner + i) (.int .usize) (some (number n))
private def vacant (p : Input) (i : Nat) :=
  let ty := match i with
    | 20 | 36 => Ty.bool
    | 21 | 38 => Ty.unit
    | _ => Ty.int .usize
  slot (p.owner + i) ty none

private def header (p : Input) (a b u v power : Nat) :=
  [word p 0 p.lo, word p 1 p.mid, word p 2 p.hi, word p 3 p.n, vacant p 4,
    vacant p 5, word p 6 a, vacant p 7, word p 8 b, vacant p 9, word p 10 u,
    vacant p 11, word p 12 v, vacant p 13, word p 14 power,
    slot (p.owner + 15) .bool (some (.bool true))] ++ (List.range' 16 34).map (vacant p)

private def tested (p : Input) (xs : List Cell) (i x y : Nat) (bit : Bool) :=
  let xs := xs.set i (word p i x)
  let xs := xs.set (i + 1) (word p (i + 1) p.n)
  let xs := xs.set (i + 2) (word p (i + 2) y)
  let xs := xs.set (i + 3) (word p (i + 3) (p.n - y))
  xs.set (i + 4) (slot (p.owner + (i + 4)) .bool (some (.bool bit)))

private def left (p : Input) (a b u v power : Nat) (bit : Bool) :=
  tested p (header p a b u v power) 16 a u bit

private def right (p : Input) (a b u v power : Nat) (bit : Bool) :=
  tested p (left p a b u v power false) 32 b v bit

private theorem sub (x y : Nat) (ok : y ≤ x ∧ x < 2^64) :
    Numeric.binary .sub (number x) (number y) = .ok (number (x - y)) := by
  simp [Numeric.binary, Numeric.binaryInt, Numeric.checked, number]
  rw [Int.ofNat_sub ok.1, ite_eq_left (by omega)]

private theorem add (x y : Nat) (ok : x + y < 2^64) :
    Numeric.binary .add (number x) (number y) = .ok (number (x + y)) := by
  simp [Numeric.binary, Numeric.binaryInt, Numeric.checked, number]
  omega

private theorem ge (x y : Nat) (bit : Bool) (ok : y ≤ x ↔ bit = true) :
    Numeric.binary .ge (number x) (number y) = .ok (.bool bit) := by
  simp [Numeric.binary, Numeric.binaryInt, number, ok]

private theorem firstBit (loop : Loop c) (p : Input) (a b u v power : Nat)
    (size : u ≤ p.n ∧ p.n < 2^64) (bit : Bool) (eq : p.n ≤ a + u ↔ bit = true) :
    Segment (c.state 2 0 (header p a b u v power))
      (c.state (if bit then 4 else 5) 0 (left p a b u v power bit)) := by
  simp only [left, tested, header, List.cons_append, List.nil_append, List.range'_succ,
    List.map_cons, List.set]
  local_ops loop loop.left [sub p.n u size, ge a _ bit (by rw [← eq]; omega)]
  exact Timed.toSegment <|
    Local.branch loop.safe (by rw [termAt, loop.left]; rfl) (by rw [loop.width]; decide) (by rfl)

private theorem secondBit (loop : Loop c) (p : Input) (a b u v power : Nat)
    (size : v ≤ p.n ∧ p.n < 2^64) (bit : Bool) (eq : p.n ≤ b + v ↔ bit = true) :
    Segment (c.state 5 0 (left p a b u v power false))
      (c.state (if bit then 7 else 8) 0 (right p a b u v power bit)) := by
  simp only [right, left, tested, header, List.cons_append, List.nil_append, List.range'_succ,
    List.map_cons, List.set]
  local_ops loop loop.right [sub p.n v size, ge b _ bit (by rw [← eq]; omega)]
  exact Timed.toSegment <|
    Local.branch loop.safe (by rw [termAt, loop.right]; rfl) (by rw [loop.width]; decide) (by rfl)

private def joined (p : Input) (a b u v power x y : Nat) (bit : Bool) :=
  let xs := left p a b u v power bit
  let xs := (xs.set 6 (word p 6 x)).set 8 (word p 8 y)
  xs.set 21 (slot (p.owner + 21) .unit (some .unit))

private theorem one (loop : Loop c) (p : Input) (a b u v power : Nat)
    (size : p.n < 2^64) (parts : a ≤ p.n ∧ b ≤ p.n ∧ u ≤ p.n ∧ v ≤ p.n)
    (high : p.n ≤ a + u ∧ p.n ≤ b + v) :
    Segment (c.state 4 0 (left p a b u v power true))
      (c.state 6 0 (joined p a b u v power (a - (p.n - u)) (b - (p.n - v)) true)) := by
  simp only [joined, left, tested, header, List.cons_append, List.nil_append, List.range'_succ,
    List.map_cons, List.set]
  local_ops loop loop.one [sub p.n u (by omega), sub a _ (by omega),
    sub p.n v (by omega), sub b _ (by omega)]
  local_cleanup loop loop.one
  exact Timed.toSegment <| Local.go loop.safe (by rw [termAt, loop.one]; rfl)

private theorem zero (loop : Loop c) (p : Input) (a b u v power : Nat)
    (size : p.n < 2^64) (low : a + u < p.n ∧ b + v < p.n) :
    Segment (c.state 8 0 (right p a b u v power false))
      (c.state 6 0 (joined p a b u v power (a + u) (b + v) false)) := by
  simp only [joined, right, left, tested, header, List.cons_append, List.nil_append, List.range'_succ,
    List.map_cons, List.set]
  local_ops loop loop.zero [add a u (by omega), add b v (by omega)]
  local_cleanup loop loop.zero
  exact Timed.toSegment <| Local.go loop.safe (by rw [termAt, loop.zero]; rfl)

private theorem again (loop : Loop c) (p : Input) (a b u v power x y : Nat) (bit : Bool)
    (room : power + 1 < 2^64) :
    Segment (c.state 6 0 (joined p a b u v power x y bit))
      (c.state 2 0 (header p x y x y (power + 1))) := by
  simp only [joined, left, tested, header, List.cons_append, List.nil_append, List.range'_succ,
    List.map_cons, List.set]
  local_ops loop loop.next [add power 1 room]
  local_cleanup loop loop.next
  refine Segment.prepend (Local.go loop.safe (by rw [termAt, loop.next]; rfl)) ?_
  local_ops loop loop.test []
  exact Timed.toSegment <| Local.go loop.safe (by rw [termAt, loop.test]; rfl)

/-- First loop body, after evaluating the constant condition. -/
def start (c : Scope) (p : Input) :=
  c.state 2 0 (header p p.lo p.hi p.mid p.mid 1)

/-- First instruction of the return block. -/
def stop (c : Scope) (p : Input) (a b u v power : Nat) :=
  c.state 7 0 (right p a b u v power true)

/-- Each common bit doubles the distance between the numerators.
A usize interval needs at most 64 tests. A shorter budget can stop
at a loop header, where the runtime can resume. -/
def advance (c : Scope) (p : Input) : Nat → Nat → Nat → Nat → Nat → Nat → State
  | 0, a, b, u, v, power => c.state 2 0 (header p a b u v power)
  | fuel + 1, a, b, u, v, power =>
    if p.n ≤ a + u then
      let x := a - (p.n - u)
      let y := b - (p.n - v)
      advance c p fuel x y x y (power + 1)
    else if p.n ≤ b + v then stop c p a b u v power
    else advance c p fuel (a + u) (b + v) (a + u) (b + v) (power + 1)

private theorem finish (loop : Loop c) (p : Input) (fuel a b u v power : Nat)
    (size : p.n < 2^64) (parts : a ≤ p.n ∧ b ≤ p.n ∧ u ≤ p.n ∧ v ≤ p.n)
    (inside : a + u < b + v ∧ b + v < 2 * p.n) (room : power + fuel < 2^64) :
    Segment (c.state 2 0 (header p a b u v power)) (advance c p fuel a b u v power) := by
  induction fuel generalizing a b u v power with
  | zero => exact .refl _
  | succ fuel ih =>
    rw [advance]
    split
    · refine (firstBit loop p a b u v power (by omega) true (by simp; omega)).trans ?_
      refine (one loop p a b u v power size parts (by omega)).trans ?_
      refine (again loop p a b u v power _ _ true (by omega)).trans ?_
      exact ih _ _ _ _ _ (by omega) (by omega) (by omega)
    · refine (firstBit loop p a b u v power (by omega) false (by simp; omega)).trans ?_
      by_cases high : p.n ≤ b + v
      · rw [ite_eq_left high]
        exact secondBit loop p a b u v power (by omega) true (by simp [high])
      · rw [ite_eq_right high]
        refine (secondBit loop p a b u v power (by omega) false (by simp [high])).trans ?_
        refine (zero loop p a b u v power size (by omega)).trans ?_
        refine (again loop p a b u v power _ _ false (by omega)).trans ?_
        exact ih _ _ _ _ _ (by omega) (by omega) (by omega)

/-- The same loop segment applies to symbolic entries and to concrete calls. -/
theorem segment (c : Scope) (safe : c.safe) (width : c.width = slotCount) (code : matchesLoop c.code)
    (p : Input) (lo : p.lo < p.mid) (mid : p.mid < p.hi) (hi : p.hi ≤ p.n) (size : p.n < 2^64) :
    Segment (start c p) (advance c p 64 p.lo p.hi p.mid p.mid 1) :=
  finish (recognize safe width code) p 64 p.lo p.hi p.mid p.mid 1 size
    (by omega) (by omega) (by decide)

private def input (s : State) (base : Nat) : Option Input := do
  let wordAt : Nat → Option Nat := fun i => do
    let some (.scalar (.int .usize (.ofNat n))) := (← s.cells.get? (base + i)).value | none
    some n
  let owner := (← s.cells.get? base).allocation
  return ⟨owner, ← wordAt 0, ← wordAt 1, ← wordAt 2, ← wordAt 3⟩

private def run (s : State) : Option State :=
  match s.stack.head? with
  | none => none
  | some f =>
    if f.block = 2 ∧ f.operation = 0 ∧ f.work.isEmpty ∧
        matchesLoop (s.program.bodies[f.body]?.getD default) then
      match f.locals[0]? with
      | none => none
      | some base =>
        match input s base with
        | none => none
        | some p =>
          let c : Scope := ⟨s, f, base, slotCount⟩
          if decide (p.lo < p.mid ∧ p.mid < p.hi ∧ p.hi ≤ p.n ∧ p.n < 2^64) &&
              c.safe && matchesCells s.cells base (header p p.lo p.hi p.mid p.mid 1) then
            some (advance c p 64 p.lo p.hi p.mid p.mid 1)
          else none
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
  · contradiction
  rename_i p found
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨lo, mid, hi, size⟩, safe⟩, cells⟩ := accepted
  let c : Scope := ⟨s, f, base, slotCount⟩
  have atStart : c.state f.block f.operation (header p p.lo p.hi p.mid p.mid 1) = s :=
    Scope.match_start (c := c) frame (List.isEmpty_iff.mp pc.2.2.1) cells
  rw [pc.1, pc.2.1] at atStart
  have step := segment c safe rfl pc.2.2.2 p lo mid hi size
  rw [start, atStart] at step
  cases ok
  exact step

end NodePower

/-- Advance matching midpoint comparisons in any program. Keep the
caller's stack and all unrelated cells, tasks and loans intact. -/
def nodePowerChunk : Chunk where
  run := NodePower.run
  valid := by
    intro body site s t ok
    have segment := NodePower.valid ok
    exact ⟨segment.silent body site, fun ret {_} h rest => segment.resume ret h rest⟩

end SomeLang.Std.Algorithm
