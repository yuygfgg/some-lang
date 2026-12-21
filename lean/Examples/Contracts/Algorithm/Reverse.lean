import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes.Mutate

/-!
Prove the standard library's in-place reversal for every byte slice
whose length fits in usize. The wrapper selects the generic instance.
Each contract refers to a body in the same captured program.
-/

namespace SomeLang.Examples.Contracts.Algorithm

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

-- reverse.lang:3:8
-- fn reverse_bytes(data: &mut [u8]) -> void
some_lang reverseBytes from "reverse.lang" function "reverse_bytes"

-- ../../../../std/algorithm/algorithm.lang:27:8
-- fn reverse<T: swap>(data: &mut [T]) -> void
def reverse : Program := {reverseBytes with entry := reverseBytes.functions.reverse}

-- ../../../../std/algorithm/algorithm.lang:4:1
-- impl<T: Copy> swap(data: &mut [T], i: usize, j: usize)
def swap : Program := {reverseBytes with entry := reverseBytes.functions.swap}

def swapAt (xs : List UInt8) (i j : Nat) : List UInt8 :=
  (xs.set i (xs[j]?.getD 0)).set j (xs[i]?.getD 0)

attribute [scoped cbv_opaque] swapAt

@[local cbv_eval] private theorem exchange (xs : List UInt8) (i j : Nat) :
    copyByte (copyByte xs i xs j) j xs i = swapAt xs i j := rfl

@[simp, scoped cbv_eval] theorem swapAt_length (xs : List UInt8) (i j : Nat) :
    (swapAt xs i j).length = xs.length := by
  simp [swapAt]

theorem swap_correct (xs : List UInt8) (i j : Int) (size : IntTy.usize.inRange xs.length)
    (hi : 0 ≤ i ∧ i < xs.length) (hj : 0 ≤ j ∧ j < xs.length)
    (layouts : List Layout := swap.layouts) :
    Returns {swap with layouts} [.uniqueSlice (.int .u8) (.bytes xs), .int .usize i, .int .usize j]
      .unit [.present (.buffer (.int .u8) (.bytes (swapAt xs i.toNat j.toNat)))] := by
  mir_vcg

theorem swap_outside (xs : List UInt8) (i j : Int)
    (hi : IntTy.usize.inRange i) (hj : IntTy.usize.inRange j)
    (outside : xs.length ≤ i ∨ xs.length ≤ j)
    (layouts : List Layout := swap.layouts) :
    Aborts {swap with layouts} [.uniqueSlice (.int .u8) (.bytes xs), .int .usize i, .int .usize j]
      .boundsFailure := by
  mir_vcg

theorem get_swap (xs : List UInt8) (i j k : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    (swapAt xs i j)[k]? = if j = k then xs[i]? else if i = k then xs[j]? else xs[k]? := by
  simp [swapAt, List.getElem?_set, hi, hj]

/-- After n swaps the two outer ranges contain their final values.
The middle range still holds its original bytes. -/
def Mirrored (xs ys : List UInt8) (n : Nat) : Prop :=
  ∀ i, i < xs.length →
    ys[i]? = xs[if i < n ∨ xs.length - 1 - i < n then xs.length - 1 - i else i]?

private theorem Mirrored.step {xs ys : List UInt8} {n : Nat}
    (inv : Mirrored xs ys n) (len : ys.length = xs.length) (more : n < xs.length / 2) :
    Mirrored xs (swapAt ys n (xs.length - 1 - n)) (n + 1) := by
  intro i hi
  rw [get_swap (hi := by omega) (hj := by omega),
      inv i hi, inv n (by omega), inv (xs.length - 1 - n) (by omega)]
  grind

-- At odd lengths the middle byte maps to itself.
private theorem Mirrored.done {xs ys : List UInt8}
    (inv : Mirrored xs ys (xs.length / 2)) (len : ys.length = xs.length) :
    ys = xs.reverse := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < xs.length
  · rw [inv i inside, List.getElem?_reverse inside]
    congr 1
    split <;> omega
  · simp [List.getElem?_eq_none (by omega : ys.length ≤ i),
          List.getElem?_eq_none (by simp; omega : xs.reverse.length ≤ i)]

attribute [local cbv_opaque] Mirrored
attribute [scoped cbv_opaque] List.reverse
attribute [scoped cbv_eval] List.length_reverse List.reverse_nil List.reverse_cons

-- The logical state contains the next index and the bytes after the previous swaps.
abbrev Invariant (xs : List UInt8) (state : Int × List UInt8) : Prop :=
  0 ≤ state.1 ∧ state.1 ≤ (xs.length : Int) / 2 ∧ state.2.length = xs.length ∧
    Mirrored xs state.2 state.1.toNat

attribute [local simp] Invariant

def reversing (xs : List UInt8) : Plan (Int × List UInt8) :=
  Plan.range reverse reverseBytes.functions.reverse.loop0
    (fun x => [.uniqueSlice (.int .u8) (.bytes x.2), .int .usize xs.length])
    (fun x => (x.1, (xs.length : Int).tdiv 2))
    (Invariant xs)

theorem reverse_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length)
    (layouts : List Layout := reverse.layouts) :
    Returns {reverse with layouts} [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))] := by
  mir_vcg (reversing xs) using [swap_correct] with cursor
  · simp [Mirrored]
  · rcases cursor with ⟨i, ys⟩
    obtain ⟨nonneg, _, len, mirrored⟩ : Invariant xs (i, ys) := by assumption
    have inside : i < (xs.length : Int) / 2 := by assumption
    simp only at nonneg len mirrored ⊢
    refine ⟨Int.add_one_le_iff.mpr inside, ?_⟩
    rw [show (xs.length - i : Int).toNat - 1 = xs.length - 1 - i.toNat by omega,
        show (i + 1).toNat = i.toNat + 1 by omega]
    exact mirrored.step len (by omega)
  -- On exit the number of swaps is exactly half the length rounded down.
  · rcases cursor with ⟨i, ys⟩
    obtain ⟨_, early, len, h⟩ : Invariant xs (i, ys) := by assumption
    have done : (xs.length : Int) / 2 ≤ i := by assumption
    simp only at early len h ⊢
    rw [show i.toNat = xs.length / 2 by omega] at h
    exact congrArg Fields.bytes (h.done len)

theorem reverseBytes_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length)
    (layouts : List Layout := reverseBytes.layouts) :
    Returns {reverseBytes with layouts} [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))] := by
  mir_vcg using [reverse_correct]

end SomeLang.Examples.Contracts.Algorithm
