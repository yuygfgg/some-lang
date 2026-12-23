import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof SomeLang.Runtime SomeLang.Runtime.Assertion

open check_next.independent

-- A plain callback has exactly one input environment, with no captures.
-- The comparison code remains arbitrary.
private theorem plainInputs (i : family.Instance check_next.independent)
    (h : Comparison.Plain {
      program := i.program, body := callbacks.less.body, bindings := [],
      environment := some ⟨callbacks.less.layout, callbacks.less.tag⟩ }) :
    i.program = { i.program with
      layouts := check_next.independent.layouts ++ i.subst.layouts
      resources := []
      destructors := [] } := by
  obtain ⟨resources, drops, c, hc, layout⟩ := h
  cases hc
  have layouts : i.program.layouts = check_next.independent.layouts ++ i.subst.layouts := by
    change some (Layout.callable [i.subst.environment callbacks.less.body]) = some (.callable [[]]) at layout
    change Layout.callable [i.subst.environment callbacks.less.body] ::
      (check_next.independent.layouts.tail ++ i.subst.layouts) = _
    rw [Option.some.inj layout]
    rfl
  change i.program.resources = [] at resources
  change i.program.destructors = [] at drops
  rw [← layouts, ← resources, ← drops]

-- earliest.lang:12:5
-- #earliest assert match (alg::min_by(&hours[..], move less)) {
--         Option::Some(hour) => *hour == 9,
--         Option::None => false,
--     }
-- fn earliest::check_next(less: fn(&u8, &u8) -> bool) -> void
-- Start earliest::check_next independently for all compatible instances, fresh inputs and legal schedules.
-- Each input reference has separate backing storage.
-- Given Comparison.Plain(less)
-- Given Comparison.Refines(less, earliest::earlier)
-- The initial activation must reach this point for each admitted input.
-- Prove Runtime.ReachHoldsWith check_next.independent check_next.independent.body 0 (some [])
theorem check_next.independent.reach_earliest_proof : check_next.independent.reach_earliest := by
  intro i closed _
  erw [plainInputs i closed]
  some_auto

set_option maxHeartbeats 1200000 in
-- earliest.lang:12:5
-- #earliest assert match (alg::min_by(&hours[..], move less)) {
--         Option::Some(hour) => *hour == 9,
--         Option::None => false,
--     }
-- fn earliest::check_next(less: fn(&u8, &u8) -> bool) -> void
-- Start earliest::check_next independently for all compatible instances, fresh inputs and legal schedules.
-- Each input reference has separate backing storage.
-- Given Comparison.Plain(less)
-- Given Comparison.Refines(less, earliest::earlier)
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith check_next.independent check_next.independent.body 0
theorem check_next.independent.assertion_earliest_proof : check_next.independent.assertion_earliest := by
  intro i closed refines oracle
  erw [plainInputs i closed] at refines ⊢
  let p := { i.program with
    layouts := check_next.independent.layouts ++ i.subst.layouts
    resources := []
    destructors := [] }
  let env : Law.Closure := ⟨callbacks.less.layout, callbacks.less.tag⟩
  let less : Law.Operation := ⟨p, callbacks.less.body, [], some env⟩
  let earlier : Law.Operation := ⟨p, functions.earlier, [], none⟩
  change Comparison.Refines less earlier at refines
  obtain ⟨c, hc, _, transfer⟩ := refines
  change some env = some c at hc
  cases hc
  refine ofInputs ?_ rfl
  change ∃ s, init p [env.value .nil] {oracle} = .running s ∧ Visits body sites.earliest s

  -- Run up to the comparison of 9 with 14 inside min_by.
  let cut := fromEntry p body sites.earliest {oracle} 98 [env.value .nil]
  have arrived : cut.isSome = true := by dsimp +zetaDelta only; mir_step
  let start := (cut.get arrived).2
  apply Visits.fromEntry (Option.some_get arrived).symm

  -- Evaluate earlier in the same caller state. The premise transfers the
  -- result and all effects to the supplied callback.
  let baseline := Comparison.baseline less earlier env
  let call := Call.check body sites.earliest callbacks.less.body 48 {start with program := baseline}
  have returned : call.isSome = true := by dsimp +zetaDelta only; mir_step
  have actual := transfer body sites.earliest start (call.get returned)
    (by dsimp +zetaDelta only; mir_step)
    (by dsimp +zetaDelta only; mir_step)
    (Call.ofCheckSome returned)
  apply actual.resume
  apply Continuation.ofScan (fuel := 240)
  dsimp +zetaDelta only
  mir_step

-- Exhibit a family member that calls the actual earlier body. This rules
-- out a vacuous conditional proof, even when the executable has no calls.
private def env : Law.Closure := ⟨callbacks.less.layout, callbacks.less.tag⟩

private noncomputable def useEarlier : family.Instance check_next.independent where
  subst := { typeAt := fun _ => .unit, method := fun _ => Comparison.adapter env.layout functions.earlier }
  compatible := by
    intro k hk
    obtain rfl : k = callbacks.less.body := List.mem_singleton.mp hk
    exact ⟨_, rfl, rfl⟩
  independent := by
    intro t ht
    obtain rfl : t = .aggregate env.layout := List.mem_singleton.mp ht
    apply Independent.aggregate rfl (show _ = some (.callable [[]]) from rfl)
    simp [Layout.fieldTypes]
  inhabited := by
    refine ⟨[env.value .nil], rfl, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by simp [Law.Closure.value, Value.valid, Fields.valid], rfl⟩

example : AssertionHoldsWith useEarlier.program body sites.earliest [] := by
  apply assertion_earliest_proof useEarlier
  · exact ⟨rfl, rfl, _, rfl, rfl⟩
  · refine ⟨env, rfl, rfl, ?_⟩
    intro caller site s t hs ht run
    change s.program = useEarlier.program at hs
    change t.program = useEarlier.program at ht
    change Call caller site callbacks.less.body {s with program := useEarlier.program} t at run
    change Call caller site callbacks.less.body s {t with program := useEarlier.program}
    rw [← hs] at run
    rw [← ht]
    exact run

-- earliest.lang:12:5
-- #earliest assert match (alg::min_by(&hours[..], move less)) {
--         Option::Some(hour) => *hour == 9,
--         Option::None => false,
--     }
-- fn earliest::check_next(less: fn(&u8, &u8) -> bool) -> void
-- Cover all legal schedules from earliest::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt check_next.program check_next.program.body 0
theorem check_next.program.assertion_earliest_proof : check_next.program.assertion_earliest := by
  some_auto fuel 256
