import SomeLang.Compiler
import SomeLang.Proof.Result
import SomeLang.Bytes.Grow

/-! Append a byte slice and account for each buffer growth. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof

private def nextCapacity (capacity : Nat) : Nat := max 1 (2 * capacity)

-- ../../../../std/bytes/bytes.lang:3:8
-- fn append(out: &mut Array<u8>, data: &[u8]) -> void
some_lang appendBytes from "input.lang" function "bytes::append"

/-- Capacity after pushing `count` elements, starting with `base` occupied cells. -/
def capacityAfter (base capacity : Nat) : Nat → Nat
  | 0 => capacity
  | i + 1 =>
    let c := capacityAfter base capacity i
    if base + i < c then c else nextCapacity c

@[simp] theorem capacityAfter_zero (base capacity : Nat) :
    capacityAfter base capacity 0 = capacity := rfl

theorem capacityAfter_succ (base capacity i : Nat) :
    capacityAfter base capacity (i + 1) =
      let c := capacityAfter base capacity i
      if base + i < c then c else nextCapacity c := rfl

theorem capacityAfter_mono (base capacity : Nat) {i j : Nat} (h : i ≤ j) :
    capacityAfter base capacity i ≤ capacityAfter base capacity j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (by rw [capacityAfter_succ]; dsimp [nextCapacity]; split <;> omega)

theorem capacityAfter_fits {base capacity : Nat} (fit : base ≤ capacity) (i : Nat) :
    base + i ≤ capacityAfter base capacity i := by
  induction i with
  | zero => exact fit
  | succ i ih =>
    rw [capacityAfter_succ]
    dsimp [nextCapacity]
    split <;> omega

theorem capacityAfter_reserved {base capacity i : Nat} (fit : base + i ≤ capacity) :
    capacityAfter base capacity i = capacity := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [capacityAfter_succ, ih (by omega)]
    exact ite_eq_left (by omega)

/-- This size bound leaves room for doubling any full buffer. -/
theorem capacityAfter_small {base capacity i : Nat} (cap : capacity < 2^64)
    (small : base + i ≤ 2^63) : capacityAfter base capacity i < 2^64 := by
  induction i with
  | zero => exact cap
  | succ i ih =>
    have := ih (by omega)
    rw [capacityAfter_succ]
    dsimp [nextCapacity]
    split <;> omega

def copied (xs data : List UInt8) (count : Nat) : List UInt8 :=
  xs ++ data.take count

def AppendProgress (xs data : List UInt8) (capacity i : Nat) (ys : List UInt8) (c : Nat) : Prop :=
  ys = copied xs data i ∧ c = capacityAfter xs.length capacity i

theorem copied_succ {xs data : List UInt8} {i : Nat} (bound : i < data.length) :
    copied xs data (i + 1) = pushByte (copied xs data i) data i := by
  unfold copied pushByte
  rw [List.take_succ_eq_append_getElem bound, List.getElem?_eq_getElem bound, List.append_assoc]
  rfl

theorem copied_all (xs data : List UInt8) : copied xs data data.length = xs ++ data := by
  simp [copied]

/-- The final buffer records the exact capacity. Growth beyond usize fails. -/
def appendOutcome (xs data : List UInt8) (capacity : Nat) : Outcome → Prop
  | .returned value updates =>
    let c := capacityAfter xs.length capacity data.length
    c < 2^64 ∧ value = .unit ∧ updates = [.present (Value.byteArray (xs ++ data) c)]
  | .failed _ fault => fault = .capacity ∧ 2^64 ≤ capacityAfter xs.length capacity data.length

/-- The loop model pushes one byte at a time. The capacity computation
uses natural numbers so that the first overflowing growth is visible. -/
def appendSteps (xs data : List UInt8) (capacity : Nat) : Nat → List UInt8 × Nat
  | 0 => (xs, capacity)
  | i + 1 =>
    let (ys, c) := appendSteps xs data capacity i
    (pushByte ys data i, if ys.length < c then c else nextCapacity c)

theorem appendSteps_correct (xs data : List UInt8) (capacity i : Nat) (inside : i ≤ data.length) :
    AppendProgress xs data capacity i
      (appendSteps xs data capacity i).1 (appendSteps xs data capacity i).2 := by
  induction i with
  | zero => simp [AppendProgress, copied, appendSteps]
  | succ i ih =>
    obtain ⟨bytes, cap⟩ := ih (by omega)
    rw [appendSteps]
    simp only [AppendProgress, bytes, cap, copied_succ (by omega : i < data.length),
      capacityAfter_succ]
    simp [copied, Nat.min_eq_left (show i ≤ data.length by omega)]

theorem appendSteps_done (xs data : List UInt8) (capacity : Nat) :
    appendSteps xs data capacity data.length =
      (xs ++ data, capacityAfter xs.length capacity data.length) := by
  obtain ⟨bytes, cap⟩ := appendSteps_correct xs data capacity data.length (Nat.le_refl _)
  rw [copied_all] at bytes
  exact Prod.ext bytes cap

theorem capacityAfter_overflow {base capacity n : Nat}
    (cap : capacity < 2^64) (large : 2^64 ≤ capacityAfter base capacity n) :
    2^63 < base + n ∧ ∃ i, i < n ∧ capacityAfter base capacity i < 2^64 ∧
      2^64 ≤ capacityAfter base capacity (i + 1) := by
  constructor
  · by_cases small : base + n ≤ 2^63
    · have := capacityAfter_small cap small
      omega
    · omega
  induction n with
  | zero => rw [capacityAfter_zero] at large; omega
  | succ n ih =>
    by_cases old : capacityAfter base capacity n < 2^64
    · exact ⟨n, by omega, old, large⟩
    obtain ⟨i, hi, a, b⟩ := ih (by omega)
    exact ⟨i, by omega, a, b⟩

private def checkResult (xs data : List UInt8) (capacity : Nat) : Outcome → Bool
  | .returned value updates =>
    let (ys, c) := appendSteps xs data capacity data.length
    decide (c < 2^64 ∧ value = .unit ∧ updates = [.present (Value.byteArray ys c)])
  | .failed _ fault =>
    decide (fault = .capacity ∧ 2^64 ≤ (appendSteps xs data capacity data.length).2)

private theorem checkResult_correct (xs data : List UInt8) (capacity : Nat) (out : Outcome) :
    checkResult xs data capacity out = true ↔ appendOutcome xs data capacity out := by
  cases out <;> simp only [checkResult, appendSteps_done, appendOutcome, decide_eq_true_eq]

/-- A successful certificate includes argument installation, every byte
of the final array and its exact capacity, or the capacity fault. -/
def checkedAppend (xs data : List UInt8) (capacity fuel : Nat) : Bool :=
  match Runtime.init appendBytes [.unique (.byteArray xs capacity), .bytes data] with
  | .stopped _ => false
  | .running s =>
    match (Runtime.run fuel (.running s)).observe with
    | .stopped out => checkResult xs data capacity out
    | _ => false

theorem appendBytes_total (xs data : List UInt8) (capacity fuel : Nat)
    (ok : checkedAppend xs data capacity fuel = true) :
    Total appendBytes [.unique (.byteArray xs capacity), .bytes data] (appendOutcome xs data capacity) := by
  unfold checkedAppend at ok
  split at ok
  · exact False.elim (Bool.false_ne_true ok)
  rename_i s init
  split at ok
  · rename_i out result
    exact ⟨s, init, fuel, out, result, (checkResult_correct _ _ _ _).mp ok⟩
  · exact False.elim (Bool.false_ne_true ok)

theorem appendBytes_correct (xs data : List UInt8) (capacity fuel : Nat)
    (enough : capacityAfter xs.length capacity data.length < 2^64)
    (ok : checkedAppend xs data capacity fuel = true) :
    Returns appendBytes [.unique (.byteArray xs capacity), .bytes data] .unit
      [.present (.byteArray (xs ++ data) (capacityAfter xs.length capacity data.length))] := by
  obtain ⟨n, out, stop, result⟩ := (appendBytes_total xs data capacity fuel ok).execute
  cases out with
  | returned value updates =>
    obtain ⟨_, rfl, rfl⟩ := result
    exact ⟨n, stop⟩
  | failed pc fault =>
    obtain ⟨_, overflow⟩ := result
    omega

theorem appendBytes_reserved (xs data : List UInt8) (capacity fuel : Nat)
    (reserved : xs.length + data.length ≤ capacity) (cap : capacity < 2^64)
    (ok : checkedAppend xs data capacity fuel = true) :
    Returns appendBytes [.unique (.byteArray xs capacity), .bytes data] .unit
      [.present (.byteArray (xs ++ data) capacity)] := by
  have same := capacityAfter_reserved reserved
  simpa only [same] using appendBytes_correct xs data capacity fuel (by rwa [same]) ok

theorem appendBytes_overflow (xs data : List UInt8) (capacity fuel : Nat)
    (overflow : 2^64 ≤ capacityAfter xs.length capacity data.length)
    (ok : checkedAppend xs data capacity fuel = true) :
    Total appendBytes [.unique (.byteArray xs capacity), .bytes data]
      (fun out => ∃ pc, out = .failed pc .capacity) := by
  refine Total.mono (appendBytes_total xs data capacity fuel ok) ?_
  rintro (⟨value, updates⟩ | ⟨pc, fault⟩)
  · rintro ⟨enough, _⟩
    omega
  · rintro ⟨rfl, _⟩
    exact ⟨pc, rfl⟩

end SomeLang.Examples.Contracts.Bytes
