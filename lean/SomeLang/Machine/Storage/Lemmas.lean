import SomeLang.Machine.Storage
import SomeLang.Machine.Address.Lemmas
import SomeLang.Machine.Relocation.Lemmas
import SomeLang.Numeric.Lemmas

/-!
Storage updates preserve the types and numeric ranges of all occupied slots.
-/

namespace SomeLang.Machine

variable {layouts : List Layout} {b : Body} {xs ys indices : Slots}
  {i : Nat} {v : Value} {p : Place}

private theorem constant_valid {c : Value} (h : constant c = .ok v) : v.valid := by
  unfold constant at h
  split at h <;> try contradiction
  rename_i literal
  cases h
  exact literal.2

private theorem operand_valid {decls : List Local} {arg : Operand}
    (typed : TypedSlots layouts decls xs) (h : operand b xs arg layouts = .ok v) : v.valid := by
  cases arg with
  | «local» => exact readDirect_valid typed h
  | constant => exact constant_valid h

theorem take_typed {holders : Slots} {arg : Operand}
    (typed : TypedSlots layouts b.locals xs)
    (h : take b xs arg holders layouts = .ok (v, ys)) : v.valid ∧ TypedSlots layouts b.locals ys := by
  cases arg with
  | constant =>
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact ⟨constant_valid ha, typed⟩
  | «local» i =>
    simp only [take] at h
    split at h <;> try contradiction
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    split at h
    · cases pure_ok.mp h
      exact ⟨(typed.value (slot_ok hs)).1, typed.vacate i⟩
    · obtain ⟨d, _, h⟩ := bind_ok.mp h
      split at h <;> try contradiction
      cases pure_ok.mp h
      exact ⟨True.intro, typed⟩
    · contradiction

theorem takeArgs_typed {holders : Slots} {args : List Operand}
    {values : List Value} (typed : TypedSlots layouts b.locals xs)
    (h : takeArgs b xs args holders layouts = .ok (values, ys)) :
    (∀ v ∈ values, v.valid) ∧ TypedSlots layouts b.locals ys := by
  induction args generalizing xs values with
  | nil => cases h; exact ⟨by simp, typed⟩
  | cons arg args ih =>
    rw [takeArgs] at h
    obtain ⟨⟨v, rest⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨⟨vs, final⟩, hs, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    obtain ⟨hv, restTyped⟩ := take_typed typed ht
    obtain ⟨valid, finalTyped⟩ := ih restTyped hs
    exact ⟨by simp [hv]; exact valid, finalTyped⟩

/-- Lift an edit at any depth to the local slot table. -/
theorem visit_typed {α : Type} {a : α} {edit : Edit α} {post : α → Prop}
    (typed : TypedSlots layouts b.locals xs)
    (preserve : ∀ {ty s s' x}, Slot.fits layouts ty s → edit ty s = .ok (x, s') →
      Slot.fits layouts ty s' ∧ post x)
    (h : visit layouts b xs p edit indices = .ok (a, ys)) :
    TypedSlots layouts b.locals ys ∧ post a := by
  unfold visit at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    simp only [bind_ok, pure_ok] at h
    obtain ⟨_, hd, _, hs, ⟨_, _⟩, hp, he⟩ := h
    cases he
    have decl := declaration_ok hd
    obtain ⟨fits, result⟩ := projectAt_typed (typed.fits decl (slot_ok hs)) preserve hp
    exact ⟨typed.update decl fits, result⟩
  simp only [bind_ok, pure_ok] at h
  obtain ⟨_, hd, _, hs, ⟨_, _⟩, hp, he⟩ := h
  cases he
  have decl := declaration_ok hd
  obtain ⟨fits, result⟩ := project_typed (typed.fits decl (slot_ok hs)) preserve hp
  exact ⟨typed.update decl fits, result⟩

theorem put_typed {ty : Ty} {s s' : Slot} {x : Unit} {mode : WriteMode}
    (valid : v.valid) (edit : put layouts b p mode v ty s = .ok (x, s')) :
    s'.fits layouts ty := by
  obtain ⟨_, _, edit⟩ := bind_ok.mp edit
  dsimp only at edit
  split at edit <;> try contradiction
  rename_i notDifferent
  split at edit <;> try contradiction
  rename_i matchesLayout
  cases pure_ok.mp edit
  intro _ eq
  cases eq
  exact ⟨by simpa using notDifferent, Numeric.adapt_valid valid, matchesLayout⟩

theorem write_typed {mode : WriteMode} (typed : TypedSlots layouts b.locals xs)
    (valid : v.valid) (h : write layouts b xs p v mode indices = .ok ys) :
    TypedSlots layouts b.locals ys := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨_, _⟩, hw, h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  refine (visit_typed (post := fun _ => True) typed ?_ hw).1
  exact fun _ edit => ⟨put_typed valid edit, trivial⟩

private theorem reserve_typed {ty : Ty} (typed : TypedSlots layouts b.locals xs)
    (h : visit layouts b xs p (reserve b p) indices = .ok (ty, ys)) :
    TypedSlots layouts b.locals ys := by
  refine (visit_typed (post := fun _ => True) typed ?_ h).1
  intro _ _ _ _ _ edit
  obtain ⟨_, _, done⟩ := bind_ok.mp edit
  cases pure_ok.mp done
  refine ⟨?_, trivial⟩
  intro _ hv
  cases hv

theorem load_typed {consume : Bool} (typed : TypedSlots layouts b.locals xs)
    (h : visit layouts b xs p (load consume) indices = .ok (v, ys)) :
    TypedSlots layouts b.locals ys ∧ v.valid := by
  refine visit_typed (post := Value.valid) typed ?_ h
  intro _ s _ _ valid edit
  unfold load at edit
  split at edit <;> try contradiction
  cases edit
  refine ⟨?_, (valid _ rfl).2.1⟩
  split
  · intro _ hv; cases hv
  · exact valid

theorem loadPlace_typed {consume : Bool} {holders : Slots} (typed : TypedSlots layouts b.locals xs)
    (snapshot : TypedSlots layouts b.locals indices)
    (h : loadPlace layouts b xs p consume indices holders = .ok (v, ys)) :
    TypedSlots layouts b.locals ys ∧ v.valid := by
  simp only [loadPlace] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact load_typed typed h
  split at h
  · obtain ⟨_, read, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact ⟨typed, readView_valid snapshot read⟩
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact load_typed typed h

private theorem checkPlace_typed (typed : TypedSlots layouts b.locals xs)
    (h : checkPlace layouts b xs p = .ok ys) : TypedSlots layouts b.locals ys := by
  unfold checkPlace at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact typed
  obtain ⟨⟨_, _⟩, hc, h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  refine (visit_typed (post := fun _ => True) typed ?_ hc).1
  intro _ _ _ _ valid edit
  cases edit
  exact ⟨valid, trivial⟩

private theorem vacateTuple_typed (typed : TypedSlots layouts b.locals xs) :
    TypedSlots layouts b.locals (vacateTuple layouts xs i) := by
  unfold vacateTuple
  split <;> try assumption
  split <;> try assumption
  split <;> first | assumption | exact typed.vacate i

private theorem transfer_typed {src dst : Place} {consume : Bool}
    (typed : TypedSlots layouts b.locals xs)
    (h : transfer layouts b xs src dst consume = .ok ys) :
    TypedSlots layouts b.locals ys := by
  obtain ⟨_, checked, h⟩ := bind_ok.mp h
  have ready := checkPlace_typed typed checked
  split at h
  · cases pure_ok.mp h
    exact ready
  obtain ⟨⟨_, _⟩, reserve, h⟩ := bind_ok.mp h
  obtain ⟨⟨_, _⟩, load, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨_, write, h⟩ := bind_ok.mp h
  obtain ⟨rest, valid⟩ := loadPlace_typed (reserve_typed ready reserve) typed load
  have written := write_typed rest valid write
  split at h <;> cases pure_ok.mp h
  · exact vacateTuple_typed (relocate_typed written _)
  · exact relocate_typed written _

private theorem assemble_valid {values : List Value} {tag : Option Nat} {ty : Ty}
    (valid : ∀ v ∈ values, v.valid) (h : assemble tag values ty = .ok v) : v.valid := by
  have fields := Fields.ofList_valid valid
  cases ty with
  | aggregate => cases h; exact fields
  | array | boxed =>
    simp only [assemble] at h
    split at h <;> first | contradiction | cases h; exact fields
  | _ => contradiction

private theorem construct_typed {args : List Operand} {tag : Option Nat}
    (typed : TypedSlots layouts b.locals xs)
    (h : construct layouts b xs tag args p = .ok ys) :
    TypedSlots layouts b.locals ys := by
  obtain ⟨⟨_, _⟩, prep, h⟩ := bind_ok.mp h
  obtain ⟨⟨_, _⟩, args, h⟩ := bind_ok.mp h
  obtain ⟨_, assembled, h⟩ := bind_ok.mp h
  obtain ⟨_, written, h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  obtain ⟨valid, rest⟩ := takeArgs_typed (reserve_typed typed prep) args
  exact relocate_typed (write_typed rest (assemble_valid valid assembled) written) _

private theorem clear_typed {excluding : List Nat} (typed : TypedSlots layouts b.locals xs)
    (h : clear layouts b xs p excluding = .ok ys) : TypedSlots layouts b.locals ys := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨_, _⟩, hc, h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  refine (visit_typed (post := fun _ => True) typed ?_ hc).1
  intro _ s _ _ valid edit
  cases edit
  refine ⟨?_, trivial⟩
  intro _ hv
  cases s <;> cases hv

private theorem cleanup_typed {roots excluding : List Nat} (typed : TypedSlots layouts b.locals xs)
    (h : roots.foldlM (fun ys (i : Nat) => clear layouts b ys i excluding) xs = .ok ys) :
    TypedSlots layouts b.locals ys := by
  induction roots generalizing xs with
  | nil => cases pure_ok.mp h; exact typed
  | cons i rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, hc, h⟩ := bind_ok.mp h
    exact ih (clear_typed typed hc) h

/-- A successful operation leaves all slot values well typed and in range. -/
theorem operation_typed {op : Op} (typed : TypedSlots layouts b.locals xs)
    (h : operation b xs op layouts = .ok ys) : TypedSlots layouts b.locals ys := by
  cases op <;> simp only [operation, bind_ok, pure_ok] at h
  case storageLive i =>
    obtain ⟨s, hs, rfl⟩ := h
    apply typed.set
    intro v hv
    cases s <;> cases hv
    exact typed.value (slot_ok hs)
  case storageDead =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact typed.set (by intro _ hv; cases hv)
  case checkPlace => exact checkPlace_typed typed h
  case constant =>
    obtain ⟨_, hc, hw⟩ := h
    exact write_typed typed (constant_valid hc) hw
  case copy => exact transfer_typed typed h
  case move => exact transfer_typed typed h
  case borrow =>
    obtain ⟨_, resolved, _, _, _, borrowed, written⟩ := h
    exact write_typed typed (borrow_valid typed resolved borrowed) written
  case construct => exact construct_typed typed h
  case unary =>
    obtain ⟨_, ha, _, hu, hw⟩ := h
    exact write_typed typed (Numeric.unary_valid (operand_valid typed ha) hu) hw
  case binary =>
    obtain ⟨_, _, _, _, _, hb, hw⟩ := h
    exact write_typed typed (Numeric.binary_valid hb) hw
  case convert =>
    obtain ⟨_, _, _, hc, hw⟩ := h
    exact write_typed typed (Numeric.convert_valid hc) hw
  case store =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, hw, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    obtain ⟨valid, restTyped⟩ := take_typed typed ht
    exact relocate_typed (write_typed restTyped valid hw) _
  case drop => exact clear_typed typed h
  case cleanup => exact cleanup_typed typed h
  case proofStart => cases h; exact typed
  case proofAssert =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact typed

end SomeLang.Machine
