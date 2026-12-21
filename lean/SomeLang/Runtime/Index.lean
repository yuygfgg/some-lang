import Std.Data.TreeMap.Lemmas

/-!
The runtime addresses cells and allocations by natural numbers. Kernel
reduction benefits from a binary trie with no rebalancing. Compiled code
uses the standard map so long-lived programs pay for the number of live
entries, even when fresh IDs have become large.

The quotient identifies representations with the same size and lookups.
Every operation below must respect this relation. Only the constructor of
the empty index has a compiler simplification rule.
-/

namespace SomeLang.Runtime
namespace NatIndex

private inductive Trie (α : Type) where
  | empty
  | node (value : Option α) (left right : Trie α)

-- Key zero occupies the root. Each child receives one parity class of
-- the remaining keys, numbered from zero again.
private def Trie.get? : Trie α → Nat → Option α
  | .empty, _ => none
  | .node value _ _, 0 => value
  | .node _ l r, k + 1 =>
    if k % 2 == 0 then l.get? (k / 2) else r.get? (k / 2)

-- Erasing the last member of a subtree releases the path to it.
private def Trie.branch : Option α → Trie α → Trie α → Trie α
  | none, .empty, .empty => .empty
  | value, l, r => .node value l r

-- The key decreases on every descent. A structural bound lets the
-- kernel evaluate the path without reducing a well-founded recursion.
private def Trie.put (value : Option α) : Nat → Trie α → Nat → Trie α
  | 0, t, _ => t
  | _ + 1, .empty, 0 => branch value .empty .empty
  | _ + 1, .node _ l r, 0 => branch value l r
  | d + 1, .empty, k + 1 =>
    if k % 2 == 0 then branch none (put value d .empty (k / 2)) .empty
    else branch none .empty (put value d .empty (k / 2))
  | d + 1, .node old l r, k + 1 =>
    if k % 2 == 0 then branch old (put value d l (k / 2)) r
    else branch old l (put value d r (k / 2))

private theorem Trie.read_branch (x : Option α) (l r : Trie α) (j : Nat) :
    (branch x l r).get? j = (node x l r).get? j := by
  cases x <;> cases l <;> cases r <;> first | rfl | cases j <;> simp [branch, get?]

private theorem Trie.read_put (t : Trie α) (x : Option α) (d i j : Nat) (h : i < d) :
    (put x d t i).get? j = if i = j then x else t.get? j := by
  induction d generalizing t i j with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => cases t <;> cases j <;> simp [put, read_branch, get?] <;> split <;> rfl
    | succ i =>
      have bound : i / 2 < d := by omega
      cases t <;> cases j <;> simp only [put] <;> split <;> simp [read_branch, get?, ih _ _ _ bound]
      all_goals
        simp only [beq_iff_eq] at *
        repeat' first | rfl | split | omega

private inductive Store (α : Type) where
  | trie (root : Trie α) (size : Nat)
  | map (table : Std.TreeMap Nat α)

private def Store.size : Store α → Nat
  | .trie _ n => n
  | .map t => t.size

private def Store.get? (m : Store α) (k : Nat) : Option α :=
  match m with
  | .trie root _ => root.get? k
  | .map t => t.get? k

private def Store.insert (m : Store α) (k : Nat) (v : α) : Store α :=
  match m with
  | .trie root n => .trie (Trie.put (some v) (k + 1) root k)
      (if (root.get? k).isSome then n else n + 1)
  | .map t => .map (t.insert k v)

private def Store.erase (m : Store α) (k : Nat) : Store α :=
  match m with
  | .trie root n => .trie (Trie.put none (k + 1) root k)
      (if (root.get? k).isSome then n - 1 else n)
  | .map t => .map (t.erase k)

private theorem Store.size_insert (m : Store α) (k : Nat) (v : α) :
    (m.insert k v).size = if (m.get? k).isSome then m.size else m.size + 1 := by
  cases m with
  | trie => rfl
  | map => simp only [insert, size, get?, Std.TreeMap.size_insert,
      Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.get?_eq_getElem?] <;> rfl

private theorem Store.get?_insert (m : Store α) (k : Nat) (v : α) (j : Nat) :
    (m.insert k v).get? j = if k = j then some v else m.get? j := by
  cases m with
  | trie => exact Trie.read_put _ _ _ _ _ (by omega)
  | map => simp only [insert, get?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]

private theorem Store.size_erase (m : Store α) (k : Nat) :
    (m.erase k).size = if (m.get? k).isSome then m.size - 1 else m.size := by
  cases m with
  | trie => rfl
  | map => simp only [erase, size, get?, Std.TreeMap.size_erase,
      Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.get?_eq_getElem?] <;> rfl

private theorem Store.get?_erase (m : Store α) (k j : Nat) :
    (m.erase k).get? j = if k = j then none else m.get? j := by
  cases m with
  | trie => exact Trie.read_put _ _ _ _ _ (by omega)
  | map => simp only [erase, get?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase, Std.LawfulEqOrd.compare_eq_iff_eq]

private def Same (m n : Store α) : Prop :=
  m.size = n.size ∧ ∀ i, m.get? i = n.get? i

end NatIndex

/-- An extensional map for the runtime's numeric identities. -/
def NatIndex (α : Type) := Quot (@NatIndex.Same α)

namespace NatIndex

private def empty : NatIndex α := Quot.mk Same (.trie .empty 0)
private def compiledEmpty : NatIndex α := Quot.mk Same (.map ∅)

@[csimp] private theorem empty_eq : @empty = @compiledEmpty := by
  funext α
  exact Quot.sound ⟨rfl, fun _ => rfl⟩

instance : EmptyCollection (NatIndex α) := ⟨empty⟩
instance : Inhabited (NatIndex α) := ⟨empty⟩

def size (m : NatIndex α) : Nat :=
  Quot.lift Store.size (fun _ _ h => h.1) m

def get? (m : NatIndex α) (k : Nat) : Option α :=
  Quot.lift (·.get? k) (fun _ _ h => h.2 k) m

@[ext] theorem ext {m n : NatIndex α} (hs : m.size = n.size)
    (h : ∀ i, m.get? i = n.get? i) : m = n := by
  induction m using Quot.ind
  induction n using Quot.ind
  exact Quot.sound ⟨hs, h⟩

def contains (m : NatIndex α) (k : Nat) := (m.get? k).isSome

def insert (m : NatIndex α) (k : Nat) (v : α) : NatIndex α :=
  Quot.lift (fun t => Quot.mk Same (t.insert k v)) (by
    intro a b h
    apply Quot.sound
    constructor
    · rw [Store.size_insert, Store.size_insert, h.1, h.2]
    · intro j
      rw [Store.get?_insert, Store.get?_insert, h.2]) m

def erase (m : NatIndex α) (k : Nat) : NatIndex α :=
  Quot.lift (fun t => Quot.mk Same (t.erase k)) (by
    intro a b h
    apply Quot.sound
    constructor
    · rw [Store.size_erase, Store.size_erase, h.1, h.2]
    · intro j
      rw [Store.get?_erase, Store.get?_erase, h.2]) m

theorem size_insert (m : NatIndex α) (k : Nat) (v : α) :
    (m.insert k v).size = if (m.get? k).isSome then m.size else m.size + 1 := by
  induction m using Quot.ind
  exact Store.size_insert _ k v

theorem get?_insert (m : NatIndex α) (k : Nat) (v : α) (j : Nat) :
    (m.insert k v).get? j = if k = j then some v else m.get? j := by
  induction m using Quot.ind
  exact Store.get?_insert _ k v j

theorem size_erase (m : NatIndex α) (k : Nat) :
    (m.erase k).size = if (m.get? k).isSome then m.size - 1 else m.size := by
  induction m using Quot.ind
  exact Store.size_erase _ k

theorem get?_erase (m : NatIndex α) (k j : Nat) :
    (m.erase k).get? j = if k = j then none else m.get? j := by
  induction m using Quot.ind
  exact Store.get?_erase _ k j

instance : Repr (NatIndex α) := ⟨fun m _ => s!"NatIndex({m.size})"⟩

section
-- A tactic can ask the kernel to expose the nodes and their contents in
-- one reduction. The continuation produces a proposition so Quot.ind
-- does not give runtime code access to the choice of representation.
set_option linter.defProp false
variable {β : Prop}

abbrev Force (α : Type) (β : Prop) := α → (α → β) → β

private def Trie.snapshot (force : Force α β) : Force (Trie α) β
  | .empty, k => k .empty
  | .node value left right, k =>
    let visit := fun value =>
      left.snapshot force fun l => right.snapshot force fun r => k (.node value l r)
    match value with
    | none => visit none
    | some x => force x fun v => visit (.some v)

/-- Produce a candidate for a kernel conversion check. The caller must
check the candidate against the original index before it can use it. -/
def snapshot (force : Force α β) (m : NatIndex α) (k : NatIndex α → β) : β :=
  Quot.ind (r := Same) (β := fun _ => β) (fun
    | .trie root size =>
      root.snapshot force fun t =>
        match size with
        | 0 => k (Quot.mk Same (.trie t 0))
        | n + 1 => k (Quot.mk Same (.trie t (n + 1)))
    | .map table => k (Quot.mk Same (.map table))) m

end
end NatIndex
end SomeLang.Runtime
