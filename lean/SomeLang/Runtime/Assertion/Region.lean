import SomeLang.Runtime.Assertion.Segment

/-!
A region covers a part of an execution that cannot visit the selected
assertion. It can loop, stop, or leave through any state that satisfies
its exit condition. The caller must handle every such exit. A region
does not establish progress for a pending assertion.
-/

namespace SomeLang.Runtime.Assertion

variable {body site callee fuel : Nat} {pending : List Nat} {s t : State}
  {exit next : State → Prop}

/-- Every dispatch is silent. Every running successor satisfies the
successor predicate. -/
def RegionStep (body site : Nat) (s : State) (next : State → Prop) : Prop :=
  ∀ c, LegalChoice s c → event body site s c = .other ∧
    ∀ t, step s c = .running t → next t

theorem RegionStep.sole (alone : s.extra.ready.toList.isEmpty = true)
    (silent : event body site s none = .other)
    (go : ∀ t, step s = .running t → next t) : RegionStep body site s next := by
  intro c legal
  obtain ⟨move, seen⟩ := soleChoice (body := body) (site := site) alone legal
  rw [move, seen]
  exact ⟨silent, go⟩

theorem RegionStep.mono (h : RegionStep body site s exit) (f : ∀ t, exit t → next t) :
    RegionStep body site s next := by
  intro c legal
  obtain ⟨seen, go⟩ := h c legal
  exact ⟨seen, fun t moved => f t (go t moved)⟩

/-- An invariant covers the internal states. A running successor outside
that invariant must satisfy the exit condition. -/
def Region (body site : Nat) (s : State) (exit : State → Prop) : Prop :=
  ∃ inv : State → Prop, inv s ∧
    ∀ u, inv u → RegionStep body site u (fun v => inv v ∨ exit v)

theorem Region.ofInvariant (inv : State → Prop) (start : inv s)
    (keep : ∀ u, inv u → RegionStep body site u (fun v => inv v ∨ exit v)) :
    Region body site s exit := ⟨inv, start, keep⟩

theorem Region.ofStep (h : RegionStep body site s exit) : Region body site s exit := by
  apply ofInvariant (· = s) rfl
  rintro _ rfl
  exact h.mono fun _ out => .inr out

theorem Region.step (h : Region body site s exit) :
    RegionStep body site s (fun t => Region body site t exit ∨ exit t) := by
  obtain ⟨inv, start, keep⟩ := h
  exact (keep _ start).mono fun _ => Or.imp_left fun stay => ⟨inv, stay, keep⟩

/-- Each exit may select a different continuation region. -/
theorem Region.bind (h : Region body site s exit)
    (rest : ∀ t, exit t → Region body site t next) : Region body site s next := by
  apply ofInvariant (fun u => Region body site u exit ∨ Region body site u next) (.inl h)
  rintro u (first | last)
  · exact first.step.mono fun t out => .inl (out.imp_right (rest t))
  · exact last.step.mono fun _ => Or.imp_left Or.inr

/-- Each iteration can stop, leave the loop, or reestablish the header
condition. A retry can take several steps and consume new external replies. -/
theorem Region.iterate (header : State → Prop) (start : header s)
    (loop : ∀ t, header t → Region body site t (fun u => header u ∨ exit u)) :
    Region body site s exit := by
  apply ofInvariant (fun t => Region body site t (fun u => header u ∨ exit u)) (loop s start)
  intro t part
  apply part.step.mono
  rintro u (inside | retry | done)
  · exact .inl inside
  · exact .inl (loop u retry)
  · exact .inr done

theorem Region.resume (h : Region body site s exit)
    (rest : ∀ t, exit t → Visits body site t) : Visits body site s := by
  apply Visits.ofInvariant (fun u => Region body site u exit ∨ Visits body site u) (.inl h)
  · rintro u c v (inside | visits) legal move
    · exact ((inside.step c legal).2 v move).imp_right (rest v)
    · exact .inr fun w path => visits w (Reachable.trans (.next .refl legal move) path)
  · rintro u c (inside | visits) legal
    · simp [Accepted, (inside.step c legal).1]
    · exact visits u .refl c legal

theorem Region.close (h : Region body site s (fun _ => False)) : Visits body site s :=
  h.resume fun _ impossible => impossible.elim

/-- The checker establishes the precondition on the actual program,
storage and world. The summary theorem supplies all internal steps. -/
abbrev CheckRegion := Nat → Nat → Nat → State → Bool

structure RegionSummary (check : CheckRegion) (post : State → State → Prop) : Prop where
  valid : ∀ {body site callee s}, check body site callee s = true →
    Region body site s (post s)

variable {check : CheckRegion} {post : State → State → Prop}

theorem RegionSummary.resume (h : RegionSummary check post)
    (accepted : check body site callee s = true) (clear : pending = [])
    (rest : ∀ t, post s t → Visits body site t) :
    Continuation body site pending s :=
  ⟨(h.valid accepted).resume rest, by simp [clear]⟩

abbrev TerminalSummary (check : CheckRegion) := RegionSummary check (fun _ _ => False)

end SomeLang.Runtime.Assertion
