import SomeLang

/-!
A comparison must implement one Boolean relation on all independent input
pairs. Each invocation gets fresh storage. The relation must account for
every admitted capture, foreign reply and fair schedule.
-/

namespace SomeLang.Law

abbrev Input (t : TypeBinding) :=
  { x : Value // x.ty = t.ty ∧ x.valid ∧ x.matchesLayout t.program.layouts false = true }

structure Relation (t : TypeBinding) (op : Operation) where
  inhabited : Nonempty (Input t)
  test : Input t → Input t → Bool
  returns : ∀ x y, op.Returns [.frozen x.val, .frozen y.val] (.bool (test x y))

def Relation.holds {t : TypeBinding} {op : Operation} (r : Relation t op) (x y : Input t) : Prop :=
  r.test x y = true

end SomeLang.Law
