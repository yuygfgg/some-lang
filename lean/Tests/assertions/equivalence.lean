import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- equivalence.lang:4:7
-- rules::Equivalence(bool)
-- Prove Equality.Reflexive(bool) from SomeLang.Std.Algorithm.Equality
-- Prove Equality.Symmetric(bool) from SomeLang.Std.Algorithm.Equality
-- Prove Equality.Transitive(bool) from SomeLang.Std.Algorithm.Equality
theorem laws.rules_Equivalence_bool.holds_proof : laws.rules_Equivalence_bool.holds := by
  apply Equality.ofBool rfl rfl
  intro a b
  cases a <;> cases b <;>
    apply Law.Operation.Returns.ofCheck 80 <;> intro oracle <;> mir_step
