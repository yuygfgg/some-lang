import SomeLang.Std.Algorithm.Relation

/-!
Integer comparison determines a strict weak order. The two integer laws
specify both outcomes on fresh inputs. The three general laws also apply
to records and to comparisons with ties.
-/

namespace Order
open SomeLang

private def comparison (t : Law.TypeBinding) (less : Law.Operation) (expected : Bool) : Prop :=
  ∃ w, t.ty = .int w ∧ ∀ a b, w.inRange a → w.inRange b → decide (a < b) = expected →
    less.Returns [.frozen (.int w a), .frozen (.int w b)] (.bool expected)

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def AcceptsSmaller (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  comparison t less true

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def RejectsEqualOrLarger (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  comparison t less false

/-- One proof of the exact return value supplies both directions. -/
@[some_contract] theorem ofCompare {w : IntTy} {t : Law.TypeBinding} {less : Law.Operation}
    (width : t.ty = .int w)
    (run : ∀ a b, w.inRange a → w.inRange b →
      less.Returns [.frozen (.int w a), .frozen (.int w b)] (.bool (decide (a < b)))) :
    AcceptsSmaller t less ∧ RejectsEqualOrLarger t less := by
  have both (expected : Bool) : comparison t less expected := by
    refine ⟨w, width, ?_⟩
    intro a b ha hb result
    rw [← result]
    exact run a b ha hb
  exact ⟨both true, both false⟩

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def Irreflexive (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  ∃ r : Law.Relation t less, ∀ x, ¬ r.holds x x

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def Transitive (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  ∃ r : Law.Relation t less, ∀ x y z, r.holds x y → r.holds y z → r.holds x z

def Tied {t : Law.TypeBinding} {less : Law.Operation} (r : Law.Relation t less)
    (x y : Law.Input t) : Prop := ¬ r.holds x y ∧ ¬ r.holds y x

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def TransitiveTies (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  ∃ r : Law.Relation t less, ∀ x y z, Tied r x y → Tied r y z → Tied r x z

/-- A key can identify several distinct inputs. Equal keys are ties. -/
theorem ofKey {t : Law.TypeBinding} {less : Law.Operation}
    (input : Law.Input t) (key : Law.Input t → Int)
    (run : ∀ x y, less.Returns [.frozen x.val, .frozen y.val]
      (.bool (decide (key x < key y)))) :
    Irreflexive t less ∧ Transitive t less ∧ TransitiveTies t less := by
  let r : Law.Relation t less := ⟨⟨input⟩, fun x y => decide (key x < key y), run⟩
  refine ⟨⟨r, ?_⟩, ⟨r, ?_⟩, ⟨r, ?_⟩⟩
  · intro x
    simp [Law.Relation.holds, r]
  · intro x y z
    simp only [Law.Relation.holds, r, decide_eq_true_eq]
    omega
  · intro x y z
    simp only [Tied, Law.Relation.holds, r, decide_eq_true_eq]
    omega

private def integer : Value → Int
  | .int _ n => n
  | _ => 0

private theorem inputInt {t : Law.TypeBinding} {w : IntTy} (ty : t.ty = .int w)
    (x : Law.Input t) : x.val = .int w (integer x.val) ∧ w.inRange (integer x.val) := by
  obtain ⟨v, hv, valid, _⟩ := x
  have eq := hv.trans ty
  cases v <;> try contradiction
  case int =>
    cases Ty.int.inj eq
    exact ⟨rfl, valid⟩

/-- Ascending integer comparison supplies all three ordering laws. -/
@[some_contract] theorem ofAscending {t : Law.TypeBinding} {less : Law.Operation}
    (lt : AcceptsSmaller t less) (ge : RejectsEqualOrLarger t less) :
    Irreflexive t less ∧ Transitive t less ∧ TransitiveTies t less := by
  obtain ⟨w, ty, lt⟩ := lt
  obtain ⟨u, other, ge⟩ := ge
  cases Ty.int.inj (other.symm.trans ty)
  have zero : w.inRange 0 := by cases w <;> decide +kernel
  refine ofKey ⟨.int w 0, ty.symm, zero, rfl⟩ (fun x => integer x.val) ?_
  intro x y
  obtain ⟨a, ha⟩ := inputInt ty x
  obtain ⟨b, hb⟩ := inputInt ty y
  cases h : decide (integer x.val < integer y.val) <;> rw [a, b]
  · exact ge _ _ ha hb h
  · exact lt _ _ ha hb h

end Order
