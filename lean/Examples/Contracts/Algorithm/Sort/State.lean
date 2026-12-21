import Examples.Contracts.Algorithm.Sort.Order
import Examples.Contracts.Algorithm.Sort.Permutation
import SomeLang.Proof.Phase

/-!
The scan either handles one complete run or prepares the insertion pass.
Large inputs first visit the depth loop and the partition routine. Only
that phase needs the partition routine's permutation theorem.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Main

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

abbrev Scan := Int × Bool
abbrev Depth := Int × Bool × Int × Int
abbrev Outer := List UInt8 × Bool × Int × Int
abbrev Inner := List UInt8 × Bool × Int × Int × Int
abbrev Cuts := Scan ⊕ Scan ⊕ Depth ⊕ Outer ⊕ Inner

def input (xs : List UInt8) : List Value :=
  [.uniqueSlice (.int .u8) (.bytes xs), compareBytes]

def output (xs : List UInt8) : List Slot :=
  [.present (.buffer (.int .u8) (.bytes (sorted xs)))]

def post (xs : List UInt8) (out : Outcome) : Prop := out = .returned .unit (output xs)

def scanLocals (xs : List UInt8) (s : Scan) : List Value :=
  input xs ++ [.int .usize xs.length, .bool s.2, .int .usize s.1]

def depthLocals (xs : List UInt8) (s : Depth) : List Value :=
  let (run, desc, size, depth) := s
  scanLocals xs (run, desc) ++ [.int .usize 16, .int .usize size, .int .usize depth]

def outerLocals (xs : List UInt8) (s : Outer) : List Value :=
  let (ys, desc, run, _) := s
  input ys ++ [.int .usize xs.length, .bool desc, .int .usize run, .int .usize 16]

-- The two bindings from the depth loop are vacant here. The indices
-- of the remaining bindings come from the compiler.
def innerLocals (xs : List UInt8) (s : Inner) : List (Nat × Value) :=
  let (ys, desc, run, k, j) := s
  [(order.functions.sort_by.locals.data, .uniqueSlice (.int .u8) (.bytes ys)),
   (order.functions.sort_by.locals.less, compareBytes),
   (order.functions.sort_by.locals.n, .int .usize xs.length),
   (order.functions.sort_by.locals.descending, .bool desc),
   (order.functions.sort_by.locals.run, .int .usize run),
   (order.functions.sort_by.locals.small, .int .usize 16),
   (order.functions.sort_by.locals.k, .int .usize k),
   (order.functions.sort_by.locals.j, .int .usize j)]

def scanning (xs : List UInt8) (s : Scan) : Prop :=
  2 ≤ s.1 ∧ s.1 ≤ xs.length ∧ Run xs s.1.toNat s.2

def scanned (xs : List UInt8) (s : Scan) : Prop :=
  scanning xs s ∧ (s.1 = xs.length ∨ ¬SingleRun xs)

def counting (xs : List UInt8) (s : Depth) : Prop :=
  let (run, _, size, depth) := s
  ¬SingleRun xs ∧ 16 < xs.length ∧ 2 ≤ run ∧ run < xs.length ∧
    1 ≤ size ∧ size ≤ xs.length ∧ 0 ≤ depth ∧ depth ≤ xs.length ∧
    (1 < size → depth + size ≤ xs.length)

def inserting (xs : List UInt8) (s : Outer) : Prop :=
  let (ys, _, run, k) := s
  1 ≤ run ∧ run ≤ k ∧ k ≤ xs.length ∧ ys.length = xs.length ∧ ys.Perm xs ∧ Run ys k.toNat false

def shifting (xs : List UInt8) (s : Inner) : Prop :=
  let (ys, _, run, k, j) := s
  1 ≤ run ∧ run ≤ k ∧ k < xs.length ∧ 0 ≤ j ∧ j ≤ k ∧
    ys.length = xs.length ∧ ys.Perm xs ∧ Inserting ys k.toNat j.toNat

-- Each outer iteration reserves a full usize for the inner index.
-- The depth countdown precedes every insertion rank. The scan comes first.
def scanExit : Nat := (Plan.whileExit? sortBy order.functions.sort_by.loop0).get (by rfl)

def plan (xs : List UInt8) : Plan Cuts :=
  let scan := Plan.loop order.functions.sort_by.loop0 (scanLocals xs) (scanning xs)
    (fun s => 2^129 + ((xs.length : Int) - s.1 + 1).toNat)
  let finish := Plan.loop scanExit (scanLocals xs) (scanned xs) (fun _ => 2^129)
  let depth := Plan.loop order.functions.sort_by.loop1 (depthLocals xs) (counting xs)
    (fun s => 2^128 + s.2.2.1.toNat)
  let outer := Plan.range sortBy order.functions.sort_by.loop2 (outerLocals xs)
    (fun s => (s.2.2.2, xs.length)) (inserting xs)
    (fun s => 2^64 * ((xs.length : Int) - s.2.2.2).toNat)
  let inner := Plan.named order.functions.sort_by.loop3 (innerLocals xs) (shifting xs)
    (fun s => 2^64 * ((xs.length : Int) - s.2.2.2.1 - 1).toNat + (s.2.2.2.2 + 1).toNat)
  let inner := inner.withRange sortBy order.functions.sort_by.loop2
    (fun s => (s.2.2.2.1, xs.length))
  scan.join (finish.join (depth.join (outer.join inner)))

attribute [scoped simp] scanning scanned counting inserting shifting

end SomeLang.Examples.Contracts.Algorithm.Sort.Main
