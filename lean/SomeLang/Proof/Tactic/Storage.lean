import SomeLang.Proof.Plan
import SomeLang.Machine.Loans.Lemmas
import Lean.Elab.Tactic.Cbv

/-!
A proof can use one lookup or update for a concrete list of slots. The kernel
checks the resulting expression by reflexivity. Symbolic indices and custom
lookup instances retain the standard evaluator.
-/

namespace SomeLang.Proof
open Lean Meta

scoped cbv_simproc cbv_eval getLiteralList (@GetElem?.getElem? (List _) Nat _ _ _ _ _) := fun e => do
  let_expr GetElem?.getElem? _ _ α _ inst xs n := e | return .rfl
  unless inst.isAppOf ``List.instGetElem?NatLtLength do return .rfl
  let some i := Sym.getNatValue? n | return .rfl
  let some items := Tactic.Cbv.getListLitElems xs | return .rfl
  let .succ u ← Sym.getLevel α | return .rfl
  let value ← Sym.share <| if h : i < items.size then
      mkApp2 (mkConst ``Option.some [u]) α items[i]
    else mkApp (mkConst ``Option.none [u]) α
  return .step value (← Sym.mkEqRefl value)

scoped cbv_simproc cbv_eval setLiteralList (@List.set _ _ _ _) := fun e => do
  let_expr List.set α xs n x := e | return .rfl
  let some i := Sym.getNatValue? n | return .rfl
  let some items := Tactic.Cbv.getListLitElems xs | return .rfl
  let .succ u ← Sym.getLevel α | return .rfl
  let nil := mkApp (mkConst ``List.nil [u]) α
  let cons := mkApp (mkConst ``List.cons [u]) α
  let value ← Sym.share <| (items.setIfInBounds i x).foldr (mkApp2 cons) nil
  return .step value (← Sym.mkEqRefl value)

-- An unknown frame can have hundreds of temporary slots. Keep the reads
-- compact until an actual frame reaches the cut.
attribute [scoped cbv_opaque] Plan.previous

@[scoped cbv_eval] private theorem previous_nil (i : Nat) :
    Plan.previous [] i = none := by simp [Plan.previous]

@[scoped cbv_eval] private theorem previous_cons (head : Slot) (old : List Slot) (i : Nat) :
    Plan.previous (head :: old) i =
      match (head :: old)[i]? with
      | some (.live v) => v
      | _ => none := rfl

open Machine

-- These rules skip the intermediate monad operations for a resolved result.
-- Comparing two elements can create sibling loans with symbolic indices.
-- Shared access is legal regardless of equality of those indices.
attribute [scoped cbv_eval] Machine.shared_siblings Machine.shared_child

@[scoped cbv_eval] private theorem bind_ok {α β : Type} (x : α) (k : α → Except Fault β) :
    ((Except.ok x : Except Fault α) >>= k) = k x := rfl

@[scoped cbv_eval] private theorem bind_error {α β : Type} (e : Fault) (k : α → Except Fault β) :
    ((Except.error e : Except Fault α) >>= k) = .error e := rfl

@[scoped cbv_eval] private theorem pure_ok {α : Type} (x : α) :
    (pure x : Except Fault α) = .ok x := rfl

-- Most instructions operate on a whole local. A direct access checks
-- both the declaration and the storage cell before applying the edit.
@[scoped cbv_eval] private theorem activate_slot (b : Body) (xs : Slots) (i : Nat)
    (layouts : List Layout) :
    operation b xs (.storageLive i) layouts =
      match xs[i]? with
      | some slot => .ok (xs.set i slot.activate)
      | none => .error .unknownLocal := by
  simp only [operation, slot]
  cases xs[i]? <;> rfl

@[scoped cbv_eval] private theorem visit_slot {α : Type} (layouts : List Layout) (b : Body)
    (xs : Slots) (i : Nat) (edit : Edit α) (indices : Slots) :
    visit layouts b xs ⟨i, []⟩ edit indices =
      match b.locals[i]?, xs[i]? with
      | some decl, some old =>
        match edit decl.ty old with
        | .ok (a, updated) => .ok (a, xs.set i updated)
        | .error e => .error e
      | _, _ => .error .unknownLocal := by
  simp only [visit, Place.isView, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    declaration, slot, bind, Except.bind, project, walk]
  cases b.locals[i]? with
  | none => rfl
  | some decl =>
    cases xs[i]? with
    | none => rfl
    | some old =>
      simp only
      cases edit decl.ty old <;> rfl

@[scoped cbv_eval] private theorem resolve_slot (layouts : List Layout) (b : Body)
    (xs : Slots) (i : Nat) :
    View.resolve layouts b xs ⟨i, []⟩ =
      match b.locals[i]?, xs[i]? with
      | some decl, some _ => .ok (.cell decl.ty (.frame ⟨i, []⟩ none))
      | _, _ => .error .unknownLocal := by
  simp only [View.resolve, declaration, slot]
  cases b.locals[i]? <;> cases xs[i]? <;> rfl

end SomeLang.Proof
