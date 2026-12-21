import SomeLang.Runtime.Assertion.Local.Ops

/-! Apply segment constructors in block order. Infer slot indices from
the MIR. Check each scalar read and write by definitional equality. -/

namespace SomeLang.Runtime.Assertion.Local

/-- Prove a sequence of scalar operations up to a cleanup or terminator.
The loop witness supplies `safe : c.Safe` and `width : c.width = n`.
The block equality identifies the instructions at the current location.
Supply one proof of the numeric result per binary operation. -/
scoped macro "local_ops " loop:term:arg block:term:arg "[" results:term,* "]" : tactic => do
  let code ← `(term| by rw [opAt, ($block)]; rfl)
  let bound ← `(term| by rw [($loop).width]; decide)
  let safe ← `(term| ($loop).safe)
  -- Keep writes in list form. Nested List.set expressions make subsequent reads expensive.
  let moves ← `(tactic| repeat first
    | simp only [List.set]
    | refine .prepend (Local.drop_empty $safe $code $bound (by rfl)) ?_
    | refine .prepend (Local.copy $safe $code $bound $bound (by rfl) (by rfl) rfl rfl) ?_
    | refine .prepend (Local.constant $safe $code $bound (by rfl) rfl rfl rfl) ?_
    | refine .prepend (Local.store $safe $code $bound $bound (by decide)
        (by rfl) (by rfl) rfl rfl) ?_
    | refine .prepend (Local.drop $safe $code $bound $bound (by rfl)) ?_)
  let mut steps := #[moves]
  for result in results.getElems do
    let next ← `(tactic| refine .prepend (Local.binary $safe $code $bound $bound $bound
      (by rfl) (by rfl) (by rfl) $result rfl rfl) ?_)
    steps := (steps.push next).push moves
  `(tactic| ($[$steps:tactic]*))

/-- Prove the entire cleanup queue of the next instruction. The queue
determines which cells to clear and the number of runtime work items. -/
scoped macro "local_cleanup " loop:term:arg block:term:arg : tactic => do
  let bound ← `(term| by rw [($loop).width]; decide)
  `(tactic| refine .prepend (cleanup_op ($loop).safe (by rw [opAt, ($block)]; rfl)
    (by
      intro i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' first | exact ⟨$bound, _, _, _, rfl⟩
                    | subst i
                    | rcases h with rfl | h)
    $bound $bound (by rfl)
    (by
      repeat apply Drains.clear ($loop).safe <;> first | rfl | simp only [List.set] | skip
      exact .advance _)
    $bound) ?_)

end SomeLang.Runtime.Assertion.Local
