import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof SomeLang.Runtime SomeLang.Runtime.Assertion

private abbrev Instance := check.independent.family.Instance check.independent
private abbrev caller := check.independent.body
private abbrev site := check.independent.sites.before
private abbrev callback := check.independent.callbacks.less.body
private abbrev referenceBody := check.independent.functions.asc
private abbrev environment : Law.Closure :=
  ⟨check.independent.callbacks.less.layout, check.independent.callbacks.less.tag⟩

private def less (p : Program) : Law.Operation :=
  {program := p, body := callback, bindings := [], environment := some environment}
private def asc (p : Program) : Law.Operation :=
  {program := p, body := referenceBody, bindings := []}

private def plain (i : Instance) : Program :=
  { i.program with
    layouts := (.callable [[]]) :: i.subst.layouts
    resources := []
    destructors := [] }

private theorem shape (i : Instance) (h : Comparison.Plain (less i.program)) :
    i.program = plain i := by
  obtain ⟨resources, drops, c, hc, layouts⟩ := h
  change some environment = some c at hc
  cases hc
  have eq : i.program.layouts = .callable [[]] :: i.subst.layouts := by
    change some (Layout.callable [i.subst.environment callback]) = some (.callable [[]]) at layouts
    change Layout.callable [i.subst.environment callback] :: i.subst.layouts = _
    rw [Option.some.inj layouts]
  change i.program.resources = [] at resources
  change i.program.destructors = [] at drops
  unfold plain
  rw [← eq, ← resources, ← drops]

-- dispatch_law.lang:11:5
-- #before assert less(&a, &b)
-- fn check(less: fn(&u8, &u8) -> bool) -> void
-- Start check independently for all compatible instances, fresh inputs and legal schedules.
-- Each input reference has separate backing storage.
-- Given Comparison.Plain(less)
-- Given Comparison.Refines(less, asc)
-- The initial activation must reach this point for each admitted input.
-- Prove Runtime.ReachHoldsWith check.independent check.independent.body 0 (some [])
theorem check.independent.reach_before_proof : check.independent.reach_before := by
  intro i env _
  erw [shape i env]
  some_auto

-- Execute the prefix up to the real call. The assertion is pending here.
private def arrived (i : Instance) (oracle : FFI.Oracle) :=
  fromEntry (plain i) caller site {oracle} 25 [environment.value .nil]

private theorem atCall (i : Instance) (oracle : FFI.Oracle) :
    (arrived i oracle).isSome = true := by mir_step

private def start (i : Instance) (oracle : FFI.Oracle) :=
  ((arrived i oracle).get (atCall i oracle)).2

-- Use the reference operation only inside the compared call.
private noncomputable def reference (i : Instance) :=
  Comparison.baseline (less (plain i)) (asc (plain i)) environment

private noncomputable def call (i : Instance) (oracle : FFI.Oracle) :=
  Call.check caller site callback 48 {start i oracle with program := reference i}

private theorem returned (i : Instance) (oracle : FFI.Oracle) :
    (call i oracle).isSome = true := by mir_step

private noncomputable def result (i : Instance) (oracle : FFI.Oracle) :=
  (call i oracle).get (returned i oracle)

-- dispatch_law.lang:11:5
-- #before assert less(&a, &b)
-- fn check(less: fn(&u8, &u8) -> bool) -> void
-- Start check independently for all compatible instances, fresh inputs and legal schedules.
-- Each input reference has separate backing storage.
-- Given Comparison.Plain(less)
-- Given Comparison.Refines(less, asc)
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith check.independent check.independent.body 0
theorem check.independent.assertion_before_proof : check.independent.assertion_before := by
  intro i env law oracle
  erw [shape i env] at law ⊢
  refine ofInputs ?_ rfl
  change ∃ s, init (plain i) [environment.value .nil] {oracle} = .running s ∧ Visits caller site s
  obtain ⟨c, h, _, refineCall⟩ := law
  change some environment = some c at h
  cases h
  -- Transfer the full response to this instance before resuming the caller.
  have checked : Call caller site callback (start i oracle) {result i oracle with program := plain i} :=
    refineCall caller site (start i oracle) (result i oracle) (by mir_step) (by mir_step)
      (Call.ofCheckSome (returned i oracle))
  apply Visits.fromEntry (Option.some_get (atCall i oracle)).symm
  apply checked.resume
  exact Continuation.ofScan (fuel := 24) (by mir_step)

-- The public signature and both assumptions admit a real implementation.
private noncomputable def useAsc : Instance where
  subst := { typeAt := fun _ => .unit, method := fun _ => Comparison.adapter environment.layout referenceBody }
  compatible := by
    intro k hk
    obtain rfl : k = callback := List.mem_singleton.mp hk
    exact ⟨_, rfl, rfl⟩
  independent := by
    intro t ht
    obtain rfl : t = .aggregate environment.layout := List.mem_singleton.mp ht
    apply Independent.aggregate rfl (show _ = some (.callable [[]]) from rfl)
    simp [Layout.fieldTypes]
  inhabited := by
    refine ⟨[environment.value .nil], rfl, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by simp [Law.Closure.value, Value.valid, Fields.valid], rfl⟩

private theorem realized : Comparison.Plain (less useAsc.program) ∧
    Comparison.Refines (less useAsc.program) (asc useAsc.program) := by
  refine ⟨⟨rfl, rfl, _, rfl, rfl⟩, environment, rfl, rfl, ?_⟩
  intro body site s t hs ht run
  have eq : Comparison.baseline (less useAsc.program) (asc useAsc.program) environment =
      useAsc.program := rfl
  change s.program = useAsc.program at hs
  change Call body site callback s {t with program := useAsc.program}
  rw [eq, ← hs] at run
  rw [← eq, ← ht]
  exact run

example : Runtime.AssertionHoldsWith useAsc.program caller site [] :=
  check.independent.assertion_before_proof useAsc realized.1 realized.2

attribute [local some_contract] check.independent.assertion_before_proof

-- A registered conditional theorem works even with no simulation budget.
example : check.independent.assertion_before := by some_auto fuel 0
