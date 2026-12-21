import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes.Grow

/-! Append a byte slice and account for each buffer growth. -/

namespace SomeLang.Examples.Contracts.Bytes
open SomeLang.Proof SomeLang.ByteArrays
open Machine (nextCapacity)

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

attribute [local cbv_opaque] copied capacityAfter

def AppendProgress (xs data : List UInt8) (capacity i : Nat) (ys : List UInt8) (c : Nat) : Prop :=
  ys = copied xs data i ∧ c = capacityAfter xs.length capacity i

attribute [local cbv_opaque] AppendProgress

def appending (xs data : List UInt8) (capacity : Nat) : Plan (Int × List UInt8 × Nat) :=
  Plan.forSlice appendBytes appendBytes.loop0
    (fun x => [.unique (Value.byteArray x.2.1 x.2.2), .bytes data])
    (fun _ => .bytes data)
    (fun x => (x.1, data.length))
    (fun x => 0 ≤ x.1 ∧ x.1 ≤ data.length ∧ x.2.1.length = xs.length + x.1.toNat ∧
      x.2.1.length ≤ x.2.2 ∧ x.2.2 < 2^64 ∧ AppendProgress xs data capacity x.1.toNat x.2.1 x.2.2)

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

/-- All calls with well-formed inputs terminate. -/
theorem appendBytes_total (xs data : List UInt8) (capacity : Nat)
    (fit : xs.length ≤ capacity) (cap : capacity < 2^64)
    (size : IntTy.usize.inRange data.length)
    (layouts : List Layout := appendBytes.layouts) :
    Total {appendBytes with layouts} [.unique (Value.byteArray xs capacity), .bytes data]
      (appendOutcome xs data capacity) := by
  unfold Value.byteArray
  mir_vcg (appending xs data capacity) with cursor
  · simp [AppendProgress, copied]
  all_goals
    rcases cursor with ⟨i, ys, c⟩
    simp only at *
    have e : AppendProgress xs data capacity i.toNat ys c := by grind
    obtain ⟨rfl, rfl⟩ := e
  -- An exhausted cursor has copied the entire slice.
  case back.isFalse =>
    rw [show i.toNat = data.length by omega] at *
    refine ⟨by omega, ?_⟩
    rw [copied_all]
    cases xs <;> exact ⟨rfl, rfl⟩
  -- A successful growth leaves room for the new byte.
  all_goals try (unfold nextCapacity at *; omega)
  -- Both growth and reuse follow the same recurrence.
  all_goals
    have more : 0 ≤ i ∧ i < (data.length : Int) := by assumption
    have bound : i.toNat < data.length := by omega
    have next := capacityAfter_mono xs.length capacity (show i.toNat + 1 ≤ data.length by omega)
    rw [capacityAfter_succ] at next
    try simp only [show (i + 1).toNat = i.toNat + 1 by omega, AppendProgress, capacityAfter_succ,
      copied_succ bound]
    grind

/-- A representable final capacity excludes every intermediate overflow. -/
theorem appendBytes_correct (xs data : List UInt8) (capacity : Nat)
    (fit : xs.length ≤ capacity)
    (enough : capacityAfter xs.length capacity data.length < 2^64)
    (layouts : List Layout := appendBytes.layouts) :
    Returns {appendBytes with layouts} [.unique (Value.byteArray xs capacity), .bytes data] .unit
      [.present (Value.byteArray (xs ++ data) (capacityAfter xs.length capacity data.length))] := by
  have cap : capacity < 2^64 :=
    Nat.lt_of_le_of_lt (capacityAfter_mono xs.length capacity (Nat.zero_le data.length)) enough
  have size : IntTy.usize.inRange data.length := by
    have := capacityAfter_fits fit data.length
    rw [IntTy.inRange_usize]
    omega
  refine Total.mono (appendBytes_total xs data capacity fit cap size layouts) ?_
  rintro (⟨value, updates⟩ | ⟨pc, fault⟩)
  · rintro ⟨_, rfl, rfl⟩
    rfl
  · rintro ⟨_, overflow⟩
    omega

/-- A preallocated buffer keeps its original capacity. -/
theorem appendBytes_reserved (xs data : List UInt8) (capacity : Nat)
    (reserved : xs.length + data.length ≤ capacity) (cap : capacity < 2^64)
    (layouts : List Layout := appendBytes.layouts) :
    Returns {appendBytes with layouts} [.unique (Value.byteArray xs capacity), .bytes data] .unit
      [.present (Value.byteArray (xs ++ data) capacity)] := by
  have same := capacityAfter_reserved reserved
  have enough : capacityAfter xs.length capacity data.length < 2^64 := by rwa [same]
  simpa only [same] using appendBytes_correct xs data capacity (by omega) enough layouts

/-- The first unrepresentable growth fails with a capacity fault. -/
theorem appendBytes_overflow (xs data : List UInt8) (capacity : Nat)
    (fit : xs.length ≤ capacity) (cap : capacity < 2^64)
    (size : IntTy.usize.inRange data.length)
    (overflow : 2^64 ≤ capacityAfter xs.length capacity data.length)
    (layouts : List Layout := appendBytes.layouts) :
    Total {appendBytes with layouts} [.unique (Value.byteArray xs capacity), .bytes data]
      (fun out => ∃ pc, out = .failed pc .capacity) := by
  refine Total.mono (appendBytes_total xs data capacity fit cap size layouts) ?_
  rintro (⟨value, updates⟩ | ⟨pc, fault⟩)
  · rintro ⟨enough, _⟩
    omega
  · rintro ⟨rfl, _⟩
    exact ⟨pc, rfl⟩

end SomeLang.Examples.Contracts.Bytes
