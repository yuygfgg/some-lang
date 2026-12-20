import SomeLang.Machine.Intrinsic
import SomeLang.Machine.Storage.Lemmas
import SomeLang.Machine.Loans.Lemmas
import SomeLang.Machine.ParseI64.Lemmas

/-! Collection operations preserve the frame invariant across resizing,
boxing, unboxing and moves out of array storage. -/

namespace SomeLang.Machine

variable {layouts : List Layout} {b : Body} {xs ys : Slots}

private theorem openArray_valid {access : ArrayAccess} {ref : Value}
    (typed : TypedSlots layouts b.locals xs) (h : openArray xs ref = .ok access) :
    access.fields.valid := by
  simp only [openArray] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, read, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases pure_ok.mp h
  have hv := readAt_valid typed read
  exact hv

private theorem resize_typed {access : ArrayAccess} {capacity : Nat} {fields : Fields}
    (typed : TypedSlots layouts b.locals xs) (valid : fields.valid)
    (h : resize layouts b xs access capacity fields = .ok ys) :
    TypedSlots layouts b.locals ys := by
  simp only [resize, bind_ok, pure_ok] at h
  obtain ⟨_, hd, _, hs, ⟨_, _⟩, hp, he⟩ := h
  cases he
  have decl := declaration_ok hd
  apply typed.update decl
  refine (projectAt_typed (post := fun _ => True) (typed.fits decl (slot_ok hs)) ?_ hp).1
  intro _ _ _ _ _ edit
  exact ⟨put_typed (v := .array access.element capacity fields) valid edit, trivial⟩

private theorem relocated_write_typed {dst : Nat} {v : Value} {mode : WriteMode}
    {moves : Relocations} (typed : TypedSlots layouts b.locals xs) (valid : v.valid)
    (h : (do return relocate (← write layouts b xs dst v mode) moves) = .ok ys) :
    TypedSlots layouts b.locals ys := by
  obtain ⟨_, written, done⟩ := bind_ok.mp h
  cases pure_ok.mp done
  exact relocate_typed (write_typed typed valid written) moves

theorem intrinsic_typed {op : Intrinsic} {dst : Nat} (typed : TypedSlots layouts b.locals xs)
    (h : intrinsic layouts b xs op dst = .ok ys) : TypedSlots layouts b.locals ys := by
  cases op <;> simp only [intrinsic] at h
  case array =>
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    refine write_typed typed ?_ h
    exact True.intro
  case boxed =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨valid, rest⟩ := take_typed typed ht
    refine relocated_write_typed rest ?_ h
    exact ⟨valid, True.intro⟩
  case unbox =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨valid, rest⟩ := take_typed typed ht
    refine relocated_write_typed rest ?_ h
    exact valid.1
  case push =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨⟨_, _⟩, hi, h⟩ := bind_ok.mp h
    obtain ⟨_, hr, h⟩ := bind_ok.mp h
    have rest := (take_typed typed ht).2
    obtain ⟨valid, next⟩ := take_typed rest hi
    have fields := Fields.append_valid (openArray_valid rest ha) valid
    exact relocated_write_typed (resize_typed next fields hr) (v := .unit) True.intro h
  case remove =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    have rest := (take_typed typed ht).2
    have valid := openArray_valid rest ha
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i get
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    obtain ⟨_, hr, h⟩ := bind_ok.mp h
    exact relocated_write_typed (resize_typed rest (Fields.removeAt_valid valid _) hr)
      (Fields.get?_valid valid get) h
  case clear =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, hr, h⟩ := bind_ok.mp h
    have final := resize_typed (take_typed typed ht).2 (fields := .nil) True.intro hr
    exact write_typed final (v := .unit) True.intro h
  case splitAt =>
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    refine write_typed (take_typed typed ht).2 ?_ h
    exact ⟨True.intro, True.intro, True.intro⟩
  case parseI64 =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact write_typed (take_typed typed ht).2 (ParseI64.Shape.encode_valid _ _) h

variable {dst elem : Ty} {parent : Loan}
  {t : IntTy} {i : Int} {s : Split}

/-- A successful split partitions the original region at a relative offset.
Each half keeps the entire parent authority chain. -/
theorem splitSlice_parts
    (h : splitSlice layouts xs dst (.borrowed elem parent) (.int t i) = .ok s) :
    ∃ a start length, parent.region = .slice a start length ∧ parent.mode = .exclusive ∧
      0 ≤ i ∧ i ≤ (length : Int) ∧ s.element = elem ∧
      s.left = ⟨.slice a start i.toNat, .exclusive, parent.chain⟩ ∧
      s.right = ⟨.slice a (start + i.toNat) (length - i.toNat), .exclusive, parent.chain⟩ ∧
      ∃ value fields selected, readAt xs a = .ok value ∧ elements value = .ok fields ∧
        fields.extract start length = some selected ∧
        selected.matchesLayout (List.replicate length elem) layouts false = true := by
  simp only [splitSlice] at h
  split at h <;> try contradiction
  rename_i mode
  split at h <;> try contradiction
  rename_i addr start length region
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, read, h⟩ := bind_ok.mp h
  obtain ⟨_, elems, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i selected extract initialized
  cases pure_ok.mp h
  exact ⟨addr, start, length, region, beq_iff_eq.mp mode, by omega, by omega, rfl, rfl, rfl,
    _, _, selected, read, elems, extract, initialized⟩

theorem splitSlice_disjoint
    (h : splitSlice layouts xs dst (.borrowed elem parent) (.int t i) = .ok s) :
    regionsOverlap s.left.region s.right.region = false := by
  obtain ⟨_, _, _, _, _, _, _, _, left, right, _⟩ := splitSlice_parts h
  rw [left, right]
  exact adjacent_slices _ _ _ _

theorem Split.protects_iff (split : Split) (addr : Address) :
    protects (.present split.pair) addr = true ↔
      (loanConflict split.left (.cell addr) .exclusive none false).isSome ∨
      (loanConflict split.right (.cell addr) .exclusive none false).isSome := by
  change ([split.left, split.right].findSome?
    (fun loan => loanConflict loan (.cell addr) .exclusive none false)).isSome = true ↔ _
  simp

/-- A pair protects exactly the elements of the original view, even when
one or both halves are empty. -/
theorem splitSlice_protects {addr : Address} {start length : Nat}
    (h : splitSlice layouts xs dst (.borrowed elem parent) (.int t i) = .ok s)
    (source : parent.region = .slice addr start length) (j : Nat) (path : List Nat) :
    protects (.present s.pair) ⟨addr.base, addr.path ++ j :: path⟩ = true ↔
      start ≤ j ∧ j < start + length := by
  obtain ⟨_, _, _, region, _, lo, hi, _, left, right, _⟩ := splitSlice_parts h
  rw [source] at region
  cases region
  rw [Split.protects_iff, left, right, owner_write_slice, owner_write_slice]
  omega

private theorem unique_index {array address : Address} {i j : Nat}
    (first : (memberAddress array i).path <+: address.path)
    (second : (memberAddress array j).path <+: address.path) : i = j := by
  obtain ⟨s, hs⟩ := first
  obtain ⟨t, ht⟩ := second
  have eq := hs.trans ht.symm
  simp [memberAddress, List.append_assoc] at eq
  exact eq.1

/-- A live descriptor follows exactly its own old array element, including
when an earlier element has already moved to the same index. -/
theorem memberPlan_find {array dst : Address} {destination : Nat → Option Address}
    {start i : Nat} {fields : Fields} {value : Value} {loan : Loan} {move : Relocation}
    (read : fields.get? i = some (some value))
    (target : destination (start + i) = some dst)
    (plan : moveValue (memberAddress array (start + i)) dst value = some move)
    (follows : move.follows loan = true) :
    (memberPlan array destination start fields).find? (·.follows loan) = some move := by
  induction i generalizing fields start with
  | zero =>
    cases fields with
    | present x rest =>
      cases read
      simp only [Nat.add_zero] at target plan
      simp [memberPlan, target, plan, follows]
    | _ => simp [Fields.get?] at read
  | succ i ih =>
    have shift : start + (i + 1) = start + 1 + i := by omega
    rw [shift] at target plan
    cases fields with
    | nil => contradiction
    | vacant rest => exact ih (fields := rest) read target plan
    | present head rest =>
      have tail := ih (fields := rest) read target plan
      rw [memberPlan]
      cases hdst : destination start with
      | none => exact tail
      | some addr =>
        simp only [Option.bind_some]
        cases hhead : moveValue (memberAddress array start) addr head with
        | none => exact tail
        | some earlier =>
          have misses : earlier.follows loan = false := by
            rw [← Bool.not_eq_true]
            intro hit
            have same := unique_index (moveValue_follows hhead hit).2 (moveValue_follows plan follows).2
            omega
          simp [misses, tail]

/-- During growth, a descriptor in a separately allocated payload
retains its index and does not pin the inline storage of the array. -/
theorem growthPlan_find {a : ArrayAccess} {i : Nat} {value : Value}
    {move : Relocation} {loan : Loan}
    (read : a.fields.get? i = some (some value))
    (plan : moveValue (memberAddress a.loan.region.address i)
      (memberAddress a.loan.region.address i) value = some move)
    (follows : move.follows loan = true) :
    (growthPlan a).find? (·.follows loan) = some move := by
  apply memberPlan_find (dst := memberAddress a.loan.region.address i) read _ _ follows
  · simp
  · simpa using plan

/-- The removed allocation follows the result slot. A later allocation
moves left once, without following a second entry in the same plan. -/
theorem removalPlan_relocated {a : ArrayAccess} {index dst i : Nat}
    {value : Value} {move : Relocation} {loan : Loan}
    (read : a.fields.get? i = some (some value)) (affected : index ≤ i)
    (plan : moveValue (memberAddress a.loan.region.address i)
      (if i == index then ⟨dst, []⟩ else memberAddress a.loan.region.address (i - 1))
      value = some move)
    (follows : move.follows loan = true) :
    relocated (removalPlan a index dst) loan = move.loan loan := by
  unfold relocated removalPlan
  rw [memberPlan_find (i := i) (dst := if i == index then ⟨dst, []⟩
      else memberAddress a.loan.region.address (i - 1)) read _ _ follows]
  · simp [Nat.not_lt.mpr affected]
    split <;> rfl
  · simpa using plan

@[simp] theorem pinsResize_owner (array : Address) (start length offset : Nat)
    (mode : RefMode) (parents : List (Region × RefMode)) :
    pinsResize array start length ⟨.slice array offset 0, mode, parents⟩ = true := by
  simp [pinsResize]

theorem pinsResize_member (array : Address) (start length offset i : Nat) (path : List Nat)
    (mode : RefMode) (parents : List (Region × RefMode)) :
    pinsResize array start length
      ⟨.slice ⟨array.base, array.path ++ i :: path⟩ offset 0, mode, parents⟩ = true ↔
      start ≤ i ∧ i < start + length := by
  simp [pinsResize, sliceOverlaps_element]

/-- A successful clear leaves no external holder of an element's nested
allocation. This also covers empty views and individual members of a pair. -/
theorem checkClear_no_survivor {access : ArrayAccess} {i : Nat} {slot : Slot}
    {loan : Loan} {move : Relocation}
    (ok : checkClear layouts b xs access = .ok ())
    (tracked : i ∈ referenceSlots b layouts) (atSlot : xs[i]? = some slot)
    (held : loan ∈ heldLoans slot) (member : move ∈ growthPlan access) :
    move.follows loan = false := by
  simp only [checkClear] at ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  split at ok <;> try contradiction
  rename_i safe
  rw [← Bool.not_eq_true]
  intro follows
  apply safe
  rw [Bool.and_eq_true]
  constructor
  · cases plan : growthPlan access with
    | nil => simp [plan] at member
    | cons => rfl
  · apply List.any_eq_true.mpr
    refine ⟨i, tracked, ?_⟩
    rw [atSlot, Option.any_some]
    exact List.any_eq_true.mpr ⟨loan, held, List.any_eq_true.mpr ⟨move, member, follows⟩⟩

end SomeLang.Machine
