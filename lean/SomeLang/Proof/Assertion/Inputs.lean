import SomeLang.Proof.Assertion.Segment
import SomeLang.Bytes

/-!
Quantify over the declared inputs of a MIR body. The proof connects these
quantifiers to successful argument installation, including the private slots
that back exclusive references. A source parameter is never silently omitted.
-/

namespace SomeLang.Proof.Assertion

def parameters (decls : List Local) : List Ty :=
  decls.filterMap fun d => if d.role.isParameter then some d.ty else none

private def backing : Ty → Option Ty
  | .exclusive t => some t
  | .exclusiveSlice t => some (.buffer t)
  | _ => none

private theorem signature (b : Body) : parameters b.executionLocals =
    parameters b.locals ++ (parameters b.locals).filterMap backing := by
  unfold Body.executionLocals Body.backingLocals
  simp only [parameters, List.filterMap_append, List.append_cancel_left_eq]
  induction b.locals with
  | nil => rfl
  | cons d ds ih =>
    cases role : d.role.isParameter <;> cases ty : d.ty <;> simp [role, ty, ih, backing, List.filterMap_cons]

private theorem installed {args : List Value} {decls : List Local} {xs : List Slot}
    (h : Machine.bindArgs decls args = .ok xs) :
    args.map Value.ty = parameters decls := by
  induction decls generalizing args xs with
  | nil => cases args <;> first | rfl | contradiction
  | cons d ds ih =>
    rw [Machine.bindArgs.eq_def] at h
    cases role : d.role.isParameter with
    | false =>
      simp only [role, bind, Except.bind] at h
      cases rest : Machine.bindArgs ds args <;> rw [rest] at h
      · contradiction
      simpa [parameters, role] using ih rest
    | true =>
      cases args with
      | nil => simp [role] at h
      | cons v vs =>
        simp only [role, bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i same
        cases rest : Machine.bindArgs ds vs <;> rw [rest] at h
        · contradiction
        simp [parameters, role, same, show vs.map Value.ty = _ from ih rest]

private theorem region (layouts : List Layout) (addr : Address) (ty : Ty) :
    (Region.ofTy layouts addr ty).isSlice = false := by
  cases ty <;> try rfl
  simp only [Region.ofTy]
  split <;> rfl

private theorem staged (layouts : List Layout) (base : Nat) (args : List Value)
    (closed : ∀ v ∈ args, v.isLocalRef = false) :
    (Machine.stageArgs layouts base args).1.map Value.ty = args.map Value.ty ∧
    (Machine.stageArgs layouts base args).2.map Value.ty =
      (args.map Value.ty).filterMap backing := by
  induction args generalizing base with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    have rest := fun i => ih i (fun w hw => closed w (List.mem_cons_of_mem _ hw))
    have ok := closed v (by simp)
    cases v <;> try contradiction
    all_goals simp [Machine.stageArgs, Value.ty, backing, region, RefMode.ty, rest, List.filterMap_cons] <;> rfl

private theorem unstage {xs ys : List Ty}
    (eq : xs ++ xs.filterMap backing = ys ++ ys.filterMap backing) : xs = ys := by
  apply List.append_inj_left eq
  rcases List.append_eq_append_iff.mp eq with ⟨extra, rfl, size⟩ | ⟨extra, rfl, size⟩ <;>
    have := congrArg List.length size <;> simp only [List.filterMap_append, List.length_append] at * <;>
    omega

private theorem inputTypes {p : Program} {args : List Value} {s : State}
    (start : init p p.entry args = .running s) :
    args.map Value.ty = parameters ((p.bodies[p.entry]?.map Body.locals).getD []) ∧
    ∀ v ∈ args, v.valid ∧ v.matchesLayout p.layouts false = true := by
  unfold init at start
  cases found : p.bodies[p.entry]? <;> rw [found] at start
  · contradiction
  rename_i body
  simp only [Option.map_some, Option.getD_some]
  dsimp only at start
  split at start <;> try contradiction
  rename_i valid
  cases entered : Machine.enter p.entry body args p.layouts <;> rw [entered] at start
  · contradiction
  simp only [Machine.enter] at entered
  split at entered <;> try contradiction
  rename_i closed
  split at entered <;> try contradiction
  rename_i shapes
  cases bound : Machine.bindArgs body.executionLocals (Machine.prepareArgs p.layouts body args) with
  | error e => rw [bound] at entered; contradiction
  | ok slots =>
    have declared := installed bound
    have input : ∀ v ∈ args, v.isLocalRef = false := by simpa using closed
    obtain ⟨active, roots⟩ := staged p.layouts body.locals.length args input
    rw [signature, Machine.prepareArgs, List.map_append, active, roots] at declared
    exact ⟨unstage declared, fun v hv =>
      ⟨of_decide_eq_true (List.all_eq_true.mp valid v hv), List.all_eq_true.mp shapes v hv⟩⟩

-- Byte lists expose the symbolic read and length rules from SomeLang.Bytes.
private def forSlice (layouts : List Layout) (t : Ty) (wrap : Fields → Value)
    (post : Value → Prop) : Prop :=
  if t = .int .u8 then ∀ xs, post (wrap (.bytes xs))
  else ∀ fs : Fields, fs.valid → (wrap fs).matchesLayout layouts false = true → post (wrap fs)

-- Expose the constructors determined by the source type.
private def forPlain (layouts : List Layout) (ty : Ty) (post : Value → Prop) : Prop :=
  match ty with
  | .int t => ∀ n : Int, t.inRange n → post (.int t n)
  | .float t => ∀ bits : Nat, bits < 2 ^ t.width → post (.float t bits)
  | .bool => ∀ flag : Bool, post (.bool flag)
  | .unit => post .unit
  | .sharedSlice t => forSlice layouts t (.frozenSlice t) post
  | .exclusiveSlice t => forSlice layouts t (.uniqueSlice t) post
  | t => ∀ v, v.ty = t → v.valid → v.matchesLayout layouts false = true → post v

private def forValue (layouts : List Layout) (ty : Ty) (post : Value → Prop) : Prop :=
  match ty with
  | .shared target => forPlain layouts target (fun v => post (.frozen v))
  | .exclusive target => forPlain layouts target (fun v => post (.unique v))
  | t => forPlain layouts t post

/-- Introduce source parameters from left to right. Integer inputs carry
their machine range and floating inputs carry their representation bound. -/
def forInputs (layouts : List Layout) : List Ty → (List Value → Prop) → Prop
  | [], post => post []
  | t :: ts, post => forValue layouts t fun v => forInputs layouts ts fun vs => post (v :: vs)

private theorem plain {layouts : List Layout} {post : Value → Prop} {v : Value}
    (h : forPlain layouts v.ty post) (valid : v.valid)
    (shape : v.matchesLayout layouts false = true) : post v := by
  cases v with
  | int t i => exact h i valid
  | float t n => exact h n valid
  | bool b => exact h b
  | unit => exact h
  | frozenSlice t fs | uniqueSlice t fs =>
    by_cases byte : t = .int .u8
    · subst t
      obtain ⟨xs, rfl⟩ := Fields.exists_bytes (fs := fs) (layouts := layouts) valid
        (Bool.and_eq_true_iff.mp shape).2
      exact h xs
    · simp only [Value.ty, forPlain, forSlice, ite_eq_right byte] at h
      exact h fs valid shape
  | borrowed => contradiction
  | _ => exact h _ rfl valid shape

private theorem parameter {layouts : List Layout} {post : Value → Prop} {v : Value}
    (h : forValue layouts v.ty post) (valid : v.valid)
    (shape : v.matchesLayout layouts false = true) : post v := by
  cases v with
  | frozen v =>
    exact plain (post := fun x => post (.frozen x)) (v := v) h valid
      (Bool.and_eq_true_iff.mp shape).2
  | unique v =>
    exact plain (post := fun x => post (.unique x)) (v := v) h valid
      (Bool.and_eq_true_iff.mp shape).2
  | borrowed => contradiction
  | _ => exact plain h valid shape

private theorem applyInputs {layouts : List Layout} {args : List Value} {post : List Value → Prop}
    (h : forInputs layouts (args.map Value.ty) post)
    (valid : ∀ v ∈ args, v.valid ∧ v.matchesLayout layouts false = true) : post args := by
  induction args generalizing post with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨ok, shape⟩ := valid x (by simp)
    apply ih (post := fun ys => post (x :: ys))
    · exact parameter (v := x) (post := fun v => forInputs layouts (xs.map Value.ty)
        (fun vs => post (v :: vs))) h ok shape
    · exact fun v hv => valid v (List.mem_cons_of_mem _ hv)

end SomeLang.Proof.Assertion

namespace SomeLang.Proof
open Assertion

/-- Introduce each source argument and its validity hypotheses. Use this
before `mir_assert` when a loop invariant mentions an input parameter. -/
theorem AssertionHolds.ofInputs {p : Program} {site : Nat}
    (checked : forInputs p.layouts (parameters ((p.bodies[p.entry]?.map Body.locals).getD []))
      (AssertionAt p site))
    (present : existsStart p site = true := by rfl) : AssertionHolds p site := by
  refine ⟨present, ?_⟩
  intro args initial start
  obtain ⟨types, valid⟩ := inputTypes start
  rw [← types] at checked
  have visits := (applyInputs checked valid).check
  unfold Start at visits
  rw [start] at visits
  exact visits

end SomeLang.Proof
