import SomeLang.Machine.Loans
import SomeLang.Aggregate.Lemmas

/-! Permission laws for shared and exclusive loans, reborrows and cleanup. -/

namespace SomeLang.Machine

theorem blocked_iff {xs : List Slot} {target : Address} {excluding : List Nat} :
    blocked xs target excluding = true ↔
      ∃ i s, xs[i]? = some s ∧ protects s target = true ∧ i ∉ excluding := by
  simp [blocked, List.any_eq_true, List.mem_zipIdx_iff_getElem?, Prod.exists]
  grind

theorem blockedBy_iff {layouts : List Layout} {b : Body} {xs : List Slot} {target : Region} {mode : RefMode}
    {via : Option Loan} {excluding : List Nat} {borrowing : Bool} :
    blockedBy b xs target mode via excluding borrowing layouts = true ↔
      (mode = .exclusive ∧ ∃ p, via = some p ∧ p.mode = .shared) ∨
      ∃ i s d, b.locals[i]? = some d ∧ d.ty.mayHoldLoan layouts = true ∧
        xs[i]? = some s ∧ (slotConflict target mode via borrowing s).isSome ∧ i ∉ excluding := by
  unfold blockedBy conflict
  split <;>
    simp [referenceSlots, List.mem_zipIdx_iff_getElem?, Prod.exists, Option.any_eq_true] at * <;> grind

theorem sliceOverlaps_element (array : Address) (start length i : Nat) (rest : List Nat) :
    sliceOverlaps array start length ⟨array.base, array.path ++ (i :: rest)⟩ = true ↔
      start ≤ i ∧ i < start + length := by
  have h : ¬ array.path ++ (i :: rest) <+: array.path := by
    intro pre
    have := pre.length_le
    simp at this
    omega
  simp [sliceOverlaps, List.isPrefixOf_iff_prefix, h]

private theorem member_type {layout : Layout} {tag : Option Nat} {tys : List Ty} {ty : Ty}
    (members : layout.members tag = some tys) (member : ty ∈ tys) :
    ty ∈ layout.fieldTypes := by
  cases layout <;> cases tag <;> simp only [Layout.members, Layout.fieldTypes] at * <;>
    try contradiction
  · cases members; exact member
  · cases members; simp [(List.mem_replicate.mp member).2]
  · cases members; exact member
  · rename_i id variants tag
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp members
    exact List.mem_flatMap.mpr ⟨(tag, tys), by simp [eq], member⟩
  · exact List.mem_flatten.mpr ⟨tys, List.mem_of_getElem? members, member⟩

private theorem fieldLoans_types {layouts : List Layout} {tys : List Ty} {fields : Fields}
    (shape : fields.matchesLayout tys layouts true = true)
    (active : fieldLoans fields ≠ []) : ∃ ty ∈ tys, ty.isRef := by
  induction tys generalizing fields with
  | nil => cases fields <;> first | contradiction | exact False.elim (active rfl)
  | cons ty tys ih =>
    cases fields with
    | nil => contradiction
    | vacant rest =>
      obtain ⟨t, mem, isRef⟩ := ih (fields := rest) shape active
      exact ⟨t, .tail _ mem, isRef⟩
    | present v rest =>
      simp only [Fields.matchesLayout, Bool.and_eq_true, decide_eq_true_eq] at shape
      obtain ⟨⟨rfl, _⟩, valid⟩ := shape
      cases v with
      | borrowed target loan =>
        refine ⟨_, .head _, ?_⟩
        rw [Value.ty]
        cases loan.mode <;> cases loan.region <;> rfl
      | _ =>
        obtain ⟨t, mem, isRef⟩ := ih valid active
        exact ⟨t, .tail _ mem, isRef⟩

/-- A value whose declaration rules out loans contains no active descriptor. -/
theorem heldLoans_empty {v : Value} {layouts : List Layout}
    (shape : v.matchesLayout layouts true = true)
    (closed : v.ty.mayHoldLoan layouts = false) : heldLoans (.present v) = [] := by
  cases v with
  | borrowed target loan =>
    apply False.elim
    apply Bool.false_ne_true
    rw [← closed, Value.ty]
    cases loan.mode <;> cases loan.region <;> rfl
  | aggregate id tag fields =>
    apply Classical.byContradiction
    intro active
    apply Bool.false_ne_true
    rw [← closed, Value.ty, Ty.mayHoldLoan, Option.all_eq_true]
    intro layout atLayout
    simp only [Value.matchesLayout, atLayout, Option.bind_some] at shape
    split at shape <;> try contradiction
    rename_i checked
    obtain ⟨ty, mem, isRef⟩ := fieldLoans_types shape active
    exact List.any_eq_true.mpr ⟨ty, member_type (Layout.members_of_checked checked) mem, isRef⟩
  | _ => rfl

/-- In a typed frame the declaration filter skips no active holder. -/
theorem blockedBy_iff_holder {b : Body} {xs : List Slot} {layouts : List Layout}
    {target : Region} {mode : RefMode} {via : Option Loan} {excluding : List Nat} {borrowing : Bool}
    (fits : ∀ (i : Nat) (s : Slot), xs[i]? = some s →
      ∃ d : Local, b.locals[i]? = some d ∧ s.fits layouts d.ty) :
    blockedBy b xs target mode via excluding borrowing layouts = true ↔
      (mode = .exclusive ∧ ∃ p, via = some p ∧ p.mode = .shared) ∨
      ∃ i s, xs[i]? = some s ∧ (slotConflict target mode via borrowing s).isSome ∧
        i ∉ excluding := by
  rw [blockedBy_iff]
  apply or_congr_right
  constructor
  · rintro ⟨i, s, _, _, _, get, guard, kept⟩
    exact ⟨i, s, get, guard, kept⟩
  · rintro ⟨i, s, get, guard, kept⟩
    obtain ⟨d, decl, wellTyped⟩ := fits i s get
    refine ⟨i, s, d, decl, ?_, get, guard, kept⟩
    rcases s with _ | (_ | v)
    · contradiction
    · contradiction
    obtain ⟨same, _, shape⟩ := wellTyped v rfl
    rw [← same, ← Bool.not_eq_false]
    intro closed
    simp [slotConflict, heldLoans_empty shape closed] at guard

theorem blockedBy_eq_blocked {b : Body} {xs : List Slot} {layouts : List Layout}
    (fits : ∀ (i : Nat) (s : Slot), xs[i]? = some s →
      ∃ d : Local, b.locals[i]? = some d ∧ s.fits layouts d.ty)
    (target : Address) (excluding : List Nat := []) :
    blockedBy b xs (.cell target) .exclusive none excluding (layouts := layouts) =
      blocked xs target excluding := by
  rw [Bool.eq_iff_iff, blockedBy_iff_holder fits, blocked_iff]
  simp [protects]

theorem blocked_after_release (xs : List Slot) (target : Address) (i : Nat)
    (excluding : List Nat := []) :
    blocked (xs.set i .vacant) target excluding = blocked xs target (i :: excluding) := by
  rw [Bool.eq_iff_iff, blocked_iff, blocked_iff]
  simp only [List.getElem?_set, List.mem_cons]
  have unset : protects .vacant target = false := rfl
  grind

theorem blocked_after_copy {xs : List Slot} {target : Address} {s : Slot} {i j : Nat}
    (source : xs[i]? = some s) (blocks : protects s target = true)
    (free : xs[j]? = some .vacant) :
    blocked ((xs.set j s).set i .vacant) target = true := by
  rw [blocked_after_release, blocked_iff]
  refine ⟨j, s, ?_, blocks, ?_⟩
  · have := (List.getElem?_eq_some_iff.mp free).choose
    simp [this]
  · intro h
    simp at h
    subst j
    rw [source] at free
    cases free
    contradiction

theorem unblocked_after_last_release {xs : List Slot} {target : Address} {i : Nat}
    (last : ∀ j s, xs[j]? = some s → protects s target = true → j = i) :
    blocked (xs.set i .vacant) target = false := by
  rw [blocked_after_release, ← Bool.not_eq_true, blocked_iff]
  rintro ⟨j, s, get, guard, kept⟩
  exact kept (by simp [last j s get guard])

@[simp] theorem sliceOverlaps_owner (array : Address) (start length : Nat) :
    sliceOverlaps array start length array = true := by
  simp [sliceOverlaps, List.isPrefixOf_iff_prefix]

@[simp] theorem emptySlice_element (array : Address) (start i : Nat) (rest : List Nat) :
    sliceOverlaps array start 0 ⟨array.base, array.path ++ (i :: rest)⟩ = false := by
  rw [← Bool.not_eq_true, sliceOverlaps_element]
  omega

@[simp] theorem loanConflict_own (held : Loan) (target : Region)
    (mode : RefMode) (borrowing : Bool) :
    loanConflict held target mode (some held) borrowing = none := by
  simp [loanConflict, List.isSuffixOf_iff_suffix]

theorem loanConflict_ancestor {held via : Loan} (h : held.chain <:+ via.chain)
    (target : Region) (mode : RefMode) (borrowing : Bool) :
    loanConflict held target mode (some via) borrowing = none := by
  simp [loanConflict, List.isSuffixOf_iff_suffix, h]

private theorem outsideExclusive_of_suffix {parents authority : List (Region × RefMode)}
    (held : parents <:+ authority) :
    outsideExclusive authority parents = false := by
  cases parents with
  | nil => rfl
  | cons l ls =>
    rcases l with ⟨r, m⟩
    have active : ((r, m) :: ls).isSuffixOf authority = true :=
      List.isSuffixOf_iff_suffix.mpr held
    simp only [outsideExclusive, active, Bool.not_true, Bool.false_and]

/-- Two shared loans from the same authority can read even when their regions overlap. -/
theorem shared_siblings (a b target : Region) (parents : List (Region × RefMode))
    (borrowing : Bool) :
    loanConflict ⟨a, .shared, parents⟩ target .shared (some ⟨b, .shared, parents⟩)
      borrowing = none := by
  have ok := outsideExclusive_of_suffix (List.suffix_cons (b, RefMode.shared) parents)
  simp [loanConflict, Loan.chain, suspends, outsideExclusive, ok]

/-- A shared child does not prevent its parent from reading. -/
theorem shared_child (a b target : Region) (m : RefMode)
    (parents : List (Region × RefMode)) (borrowing : Bool) :
    loanConflict ⟨a, .shared, (b, m) :: parents⟩ target .shared (some ⟨b, m, parents⟩)
      borrowing = none := by
  have ok : ((b, m) :: parents).isSuffixOf ((b, m) :: parents) = true :=
    List.isSuffixOf_iff_suffix.mpr (List.suffix_refl _)
  simp [loanConflict, Loan.chain, suspends, childMode, outsideExclusive, ok]

private theorem sliceOverlaps_eq {a b : Address} (i n : Nat)
    (depth : a.path.length = b.path.length) :
    sliceOverlaps a i n b = true ↔ a = b := by
  cases a
  cases b
  simp only [sliceOverlaps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix, Address.mk.injEq]
  constructor
  · rintro ⟨same, pre | ⟨pre, _⟩⟩
    · exact ⟨same, (pre.eq_of_length depth.symm).symm⟩
    · exact ⟨same, pre.eq_of_length depth⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, .inl (List.prefix_refl _)⟩

theorem overlaps_symm (a b : Address) : overlaps a b = overlaps b a := by
  rw [Bool.eq_iff_iff]
  simp [overlaps]
  grind

theorem regionsOverlap_symm (x y : Region) : regionsOverlap x y = regionsOverlap y x := by
  cases x <;> cases y <;> first | rfl | exact overlaps_symm _ _ | skip
  rename_i a i n b j m
  by_cases eq : a = b
  · subst b
    simp [regionsOverlap, Bool.and_comm, Bool.and_assoc]
  rw [Bool.eq_iff_iff]
  by_cases less : a.path.length < b.path.length
  · have greater : ¬ b.path.length < a.path.length := by omega
    simp [regionsOverlap, eq, Ne.symm eq, less, greater, and_comm]
  by_cases greater : b.path.length < a.path.length
  · simp [regionsOverlap, eq, Ne.symm eq, less, greater, and_comm]
  have depth : a.path.length = b.path.length := by omega
  simp [regionsOverlap, eq, Ne.symm eq, less, greater, sliceOverlaps_eq _ _ depth,
    sliceOverlaps_eq _ _ depth.symm]

theorem regionsOverlap_slices (a : Address) (i n j m : Nat) :
    regionsOverlap (.slice a i n) (.slice a j m) = true ↔
      0 < n ∧ 0 < m ∧ i < j + m ∧ j < i + n := by
  simp [regionsOverlap]
  omega

theorem adjacent_slices (a : Address) (i n m : Nat) :
    regionsOverlap (.slice a i n) (.slice a (i + n) m) = false := by
  rw [← Bool.not_eq_true, regionsOverlap_slices]
  omega

theorem loanConflict_disjoint (held : Loan) (target : Region) (mode : RefMode)
    (separate : regionsOverlap held.region target = false)
    (stable : pinsOwner held.region target = false) :
    loanConflict held target mode none false = none := by
  simp [loanConflict, separate, stable]

theorem borrow_disjoint (held : Loan) (target : Region) (mode : RefMode) (via : Option Loan)
    (separate : regionsOverlap held.region target = false) :
    loanConflict held target mode via true = none := by
  simp [loanConflict, separate]

theorem owner_write_overlap (held : Loan) (target : Region) :
    (loanConflict held target .exclusive none false).isSome =
      (regionsOverlap held.region target || pinsOwner held.region target) := by
  simp [loanConflict, Loan.chain]
  split <;> grind

theorem owner_write_slice (a : Address) (start length i : Nat) (rest : List Nat)
    (mode : RefMode) (parents : List (Region × RefMode)) :
    (loanConflict ⟨.slice a start length, mode, parents⟩
      (.cell ⟨a.base, a.path ++ (i :: rest)⟩) .exclusive none false).isSome = true ↔
      start ≤ i ∧ i < start + length := by
  have h : ¬ a.path ++ (i :: rest) <+: a.path := by
    intro pre
    have := pre.length_le
    simp at this
    omega
  rw [owner_write_overlap]
  simp [regionsOverlap, pinsOwner, List.isPrefixOf_iff_prefix, h, sliceOverlaps_element]
  omega

/-- A sequence parent can still write outside its delegated range. -/
theorem sequence_write_disjoint (held parent : Loan) (target : Region)
    (seq : ∀ a, parent.region ≠ .cell a)
    (separate : regionsOverlap held.region target = false)
    (stable : pinsOwner held.region target = false) :
    loanConflict held target .exclusive (some parent) false = none := by
  cases h : parent.region with
  | cell a => exact False.elim (seq a h)
  | array | slice => simp [loanConflict, suspends, separate, stable, h]

/-- A child can suspend an overlapping write even if the child is shared. -/
theorem child_suspends_write (parent : Loan) (region target : Region) (mode : RefMode)
    (auth : parent.mode = .exclusive) (overlap : regionsOverlap region target = true) :
    loanConflict ⟨region, mode, parent.chain⟩ target .exclusive (some parent) false =
      some .suspendedAuthority := by
  have h : ¬ ((region, mode) :: parent.chain) <:+ parent.chain := by
    intro incl
    have := incl.length_le
    simp at this
    omega
  simp [loanConflict, Loan.chain, List.isSuffixOf_iff_suffix, auth] at h ⊢
  simp [h, overlap, suspends, auth, Loan.chain, childMode]
  cases parent.region <;> simp

/-- An exclusive parent still excludes an owner read through a
different path after the intermediate holder has been released. -/
theorem shared_child_excludes_owner (region parent target : Region)
    (ancestors : List (Region × RefMode)) (overlap : regionsOverlap region target = true) :
    loanConflict ⟨region, .shared, (parent, .exclusive) :: ancestors⟩
      target .shared none false = some .exclusiveConflict := by
  simp [loanConflict, Loan.chain, overlap, outsideExclusive]

end SomeLang.Machine
