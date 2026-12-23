import SomeLang.Std.Algorithm.Relation

/-!
The selected partial_eq operation defines the relation used by these
laws. A PartialEq implementation can exist even when reflexivity fails.
-/

namespace Equality
open SomeLang

private def Implements (t : Law.TypeBinding) (property : (Law.Input t → Law.Input t → Prop) → Prop) : Prop :=
  ∃ op, t.operation? "partial_eq" = some op ∧ ∃ r : Law.Relation t op, property r.holds

@[some_law "T: PartialEq"]
def Reflexive (t : Law.TypeBinding) : Prop := Implements t fun eq => ∀ x, eq x x

@[some_law "T: PartialEq"]
def Symmetric (t : Law.TypeBinding) : Prop := Implements t fun eq => ∀ x y, eq x y → eq y x

@[some_law "T: PartialEq"]
def Transitive (t : Law.TypeBinding) : Prop :=
  Implements t fun eq => ∀ x y z, eq x y → eq y z → eq x z

/-- Comparing any decidable key for equality gives an equivalence relation. -/
theorem ofKey {t : Law.TypeBinding} {op : Law.Operation} {α : Type} [DecidableEq α]
    (selected : t.operation? "partial_eq" = some op)
    (input : Law.Input t) (key : Law.Input t → α)
    (run : ∀ x y, op.Returns [.frozen x.val, .frozen y.val] (.bool (decide (key x = key y)))) :
    Reflexive t ∧ Symmetric t ∧ Transitive t := by
  let r : Law.Relation t op := ⟨⟨input⟩, fun x y => decide (key x = key y), run⟩
  refine ⟨⟨op, selected, r, ?_⟩, ⟨op, selected, r, ?_⟩, ⟨op, selected, r, ?_⟩⟩
  · intro x
    simp [Law.Relation.holds, r]
  · intro x y
    simp only [Law.Relation.holds, r, decide_eq_true_eq]
    exact Eq.symm
  · intro x y z
    simp only [Law.Relation.holds, r, decide_eq_true_eq]
    exact Eq.trans

private theorem booleanValue (v : Value) (ty : v.ty = .bool) : ∃ b, v = .bool b := by
  cases v <;> try contradiction
  exact ⟨_, rfl⟩

/-- Check the four Boolean comparisons against the actual partial_eq body. -/
@[some_contract] theorem ofBool {t : Law.TypeBinding} {op : Law.Operation}
    (ty : t.ty = .bool) (selected : t.operation? "partial_eq" = some op)
    (run : ∀ a b, op.Returns [.frozen (.bool a), .frozen (.bool b)] (.bool (a == b))) :
    Reflexive t ∧ Symmetric t ∧ Transitive t := by
  apply ofKey selected ⟨.bool false, ty.symm, trivial, rfl⟩ (fun x => x.val)
  intro x y
  obtain ⟨a, ha⟩ := booleanValue x.val (x.property.1.trans ty)
  obtain ⟨b, hb⟩ := booleanValue y.val (y.property.1.trans ty)
  rw [ha, hb]
  cases a <;> cases b <;> exact run _ _

end Equality
