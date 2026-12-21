import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes.Mutate

/-!
Prove the list reversal invariant and bind the in-place runtime wrapper.
The runtime tests compare both even and odd lengths with this specification.
-/

namespace SomeLang.Examples.Contracts.Algorithm

-- reverse.lang:3:8
-- fn reverse_bytes(data: &mut [u8]) -> void
some_lang reverseBytes from "reverse.lang" function "reverse_bytes"

def swapAt (xs : List UInt8) (i j : Nat) : List UInt8 :=
  (xs.set i (xs[j]?.getD 0)).set j (xs[i]?.getD 0)

@[simp] theorem swapAt_length (xs : List UInt8) (i j : Nat) :
    (swapAt xs i j).length = xs.length := by
  simp [swapAt]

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

/-- Exchange pairs from the outside in. -/
def mirror (xs : List UInt8) : Nat → List UInt8
  | 0 => xs
  | n + 1 => swapAt (mirror xs n) n (xs.length - 1 - n)

theorem mirror_correct (xs : List UInt8) :
    mirror xs (xs.length / 2) = xs.reverse := by
  have invariant (n : Nat) (h : n ≤ xs.length / 2) :
      Mirrored xs (mirror xs n) n ∧ (mirror xs n).length = xs.length := by
    induction n with
    | zero => simp [Mirrored, mirror]
    | succ n ih =>
      obtain ⟨before, size⟩ := ih (by omega)
      exact ⟨before.step size h, by rw [mirror, swapAt_length, size]⟩
  obtain ⟨ready, size⟩ := invariant _ (Nat.le_refl _)
  exact ready.done size

end SomeLang.Examples.Contracts.Algorithm
