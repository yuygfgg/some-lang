import SomeLang.Numeric.Lemmas

/-!
An external specification has access to ABI values, past replies and a
fresh sample. Only the runtime can apply its effects to the program store.
The sample stream is universally quantified in each assertion theorem.
-/

namespace SomeLang.FFI

/-- A C value type. Record and field names keep structurally equal declarations
distinct. Arrays occur inside records and behind borrows. -/
inductive Scalar where
  | unit
  | bool
  | int (ty : IntTy)
  | float (ty : FloatTy)
  | handle
  | record (name : String) (fields : List (String × Scalar))
  | array (element : Scalar) (length : Nat)
  deriving Repr, BEq, Inhabited

-- Lean cannot derive decidable equality through the nested field list.
mutual
  private def eqScalar (a b : Scalar) : Decidable (a = b) := by
    cases a <;> cases b <;> try (apply isFalse; intro h; solve | cases h)
    all_goals try exact isTrue rfl
    case int.int t u | float.float t u => exact decidable_of_iff (t = u) (by simp)
    case array.array t n u m =>
      letI := eqScalar t u
      exact decidable_of_iff (t = u ∧ n = m) (by simp)
    case record.record x fs y gs =>
      letI := eqFields fs gs
      exact decidable_of_iff (x = y ∧ fs = gs) (by simp)

  private def eqFields : (xs ys : List (String × Scalar)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | (x, t)::fs, (y, u)::gs =>
      letI := eqScalar t u
      letI := eqFields fs gs
      decidable_of_iff (x = y ∧ t = u ∧ fs = gs) (by simp [and_assoc])
    | [], _::_ | _::_, [] => isFalse (by intro h; cases h)
end
instance : DecidableEq Scalar := eqScalar

inductive Param where
  | scalar (ty : Scalar)
  | bytes (writable : Bool)
  | ref (writable : Bool) (target : Scalar)
  | slice (writable : Bool) (element : Scalar)
  | callback (params : List Scalar) (result : Scalar)
  deriving Repr, BEq, DecidableEq, Inhabited

def Param.writable : Param → Bool
  | .bytes w | .ref w _ | .slice w _ => w
  | _ => false

def Scalar.aggregate : Scalar → Bool
  | .record .. | .array .. => true
  | _ => false

structure Signature where
  params : List Param
  result : Scalar
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A callback parameter retains its position in the argument list. The
runtime keeps its code, borrowed environment and storage private. -/
inductive Data where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | float (bits : Nat)
  | handle (id : Nat)
  | bytes (data : List UInt8)
  | record (fields : List Data)
  | array (elements : List Data)
  | slice (elements : List Data)
  | callback
  deriving Repr, BEq, Inhabited

structure Record where
  symbol : String
  args : List Data
  result : Data
  deriving Repr, Inhabited

structure Input where
  args : List Data
  /-- Callback results for this invocation, most recent first. -/
  results : List Data := []
  /-- Completed external calls in reverse completion order. -/
  history : List Record := []
  deriving Repr, Inhabited

/-- The two byte indices select an argument and a position within it.
Independent fields allow a single call to choose both a count and data. -/
structure Sample where
  nat : Nat
  flag : Bool
  byte : Nat → Nat → UInt8
  argument : Nat → Nat
  /-- Each field path has an independent choice. The first index selects
  the result, a borrowed argument, or a callback argument. -/
  field : List Nat → Nat := fun _ => 0
  deriving Inhabited

def Sample.signed (s : Sample) : Int :=
  if s.flag then -(s.nat : Int) - 1 else s.nat

/-- Select any integer in an inclusive interval. An empty interval returns
the lower endpoint. Keep the bounds visible to arithmetic proof search. -/
@[simp] def Sample.between (s : Sample) (lo hi : Int) : Int :=
  max lo (min hi s.signed)

abbrev Writes := List (Nat × List UInt8)
abbrev Updates := List (Nat × Data)

/-- Byte writes run first. Typed updates replace one borrowed object or a
prefix of a slice. Both lists use zero-based argument indices. After a
callback the shadow runs again with its result and the new snapshots. -/
inductive Action where
  | ret (result : Data) (writes : Writes := []) (updates : Updates := [])
  | call (index : Nat) (arguments : List Data) (writes : Writes := []) (updates : Updates := [])
  | stop
  | invalid
  deriving Repr, Inhabited

mutual
  def Scalar.accepts : Scalar → Data → Prop
    | .int t, .int n => t.inRange n
    | .float t, .float b => b < 2 ^ t.width
    | .handle, .handle _ | .bool, .bool _ | .unit, .unit => True
    | .record _ fs, .record vs => acceptsFields fs vs
    | .array t n, .array vs => vs.length = n ∧ ∀ v ∈ vs, t.accepts v
    | _, _ => False

  def acceptsFields : List (String × Scalar) → List Data → Prop
    | [], [] => True
    | (_, t) :: fs, v :: vs => t.accepts v ∧ acceptsFields fs vs
    | _, _ => False
end

/-- The snapshots a well-typed external frame can supply. -/
inductive Arguments : List Param → List Data → Prop where
  | nil : Arguments [] []
  | int : Arguments ps xs → Arguments (.scalar (.int t) :: ps) (.int n :: xs)
  | float : Arguments ps xs → Arguments (.scalar (.float t) :: ps) (.float n :: xs)
  | bool : Arguments ps xs → Arguments (.scalar .bool :: ps) (.bool b :: xs)
  | handle : Arguments ps xs → Arguments (.scalar .handle :: ps) (.handle n :: xs)
  | record : acceptsFields fs vs → Arguments ps xs →
      Arguments (.scalar (.record name fs) :: ps) (.record vs :: xs)
  | ref : Scalar.accepts t v → Arguments ps xs → Arguments (.ref w t :: ps) (v :: xs)
  | slice : (∀ v ∈ vs, Scalar.accepts t v) → Arguments ps xs →
      Arguments (.slice w t :: ps) (.slice vs :: xs)
  | bytes : Arguments ps xs → Arguments (.bytes w :: ps) (.bytes data :: xs)
  | callback : Arguments ps xs → Arguments (.callback args ret :: ps) (.callback :: xs)

/-- Evidence that every well-typed request returns a legal value
without a write or callback. The runtime still checks each reply. -/
def ScalarReplies (ps : List Param) (r : Scalar) (run : Input → Sample → Action) : Prop :=
  ∀ input sample, Arguments ps input.args →
    ∃ v, run input sample = .ret v ∧ r.accepts v

/-- The compiler checks both indices against the selected C declaration.
A partial call can also stop or wait for the environment. -/
structure Shadow (params : List Param) (result : Scalar) where
  run : Input → Sample → Action
  total : Bool := true
  replies : Option (PLift (ScalarReplies params result run)) := none

structure Implementation where
  run : Input → Sample → Action
  total : Bool

def Shadow.erase {ps r} (s : Shadow ps r) : Implementation := ⟨s.run, s.total⟩

abbrev Bindings := List (String × Implementation)

inductive Progress where
  | respond
  | stop
  | wait
  deriving Inhabited

structure Oracle where
  sample : Nat → Sample
  progress : Nat → Progress
  deriving Inhabited

/-- Every interaction consumes a separate choice, even for two calls
with identical arguments. A shadow may relate them through the history. -/
structure World where
  bindings : Bindings := []
  oracle : Oracle := default
  cursor : Nat := 0
  history : List Record := []
  deriving Inhabited

def World.empty : World := {}

instance : Repr World where
  reprPrec w _ := f!"external calls: {w.cursor}, bindings: {repr (w.bindings.map Prod.fst)}"

abbrev Choices := List Nat → Nat

mutual
  def Scalar.draw : Scalar → Choices → Data
    | .unit, _ => .unit
    | .bool, pick => .bool (pick [] % 2 == 1)
    | .int k, pick => .int (k.fromBits (pick []))
    | .float k, pick => .float (k.toBits (pick []))
    | .handle, pick => .handle (pick [])
    | .record _ fs, pick => .record (drawFields fs pick)
    | .array t n, pick => .array ((List.range n).map fun i => t.draw (fun p => pick (i :: p)))

  def drawFields : List (String × Scalar) → Choices → List Data
    | [], _ => []
    | (_, t) :: fs, pick =>
      t.draw (fun p => pick (0 :: p)) :: drawFields fs (fun
        | i :: p => pick ((i + 1) :: p)
        | [] => pick [])
end

/-- The first field and the remaining fields can be sampled independently. -/
private def prepend (x xs : Choices) : Choices
  | 0 :: p => x p
  | (i + 1) :: p => xs (i :: p)
  | [] => xs []

private theorem array_coverage (t : Scalar) (vs : List Data)
    (h : ∀ v ∈ vs, ∃ pick, t.draw pick = v) :
    ∃ pick : Choices, (List.range vs.length).map
      (fun i => t.draw (fun p => pick (i :: p))) = vs := by
  induction vs with
  | nil => exact ⟨fun _ => 0, rfl⟩
  | cons v vs ih =>
    obtain ⟨x, rfl⟩ := h v (by simp)
    obtain ⟨xs, eq⟩ := ih (fun w hw => h w (by simp [hw]))
    refine ⟨prepend x xs, ?_⟩
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, prepend, eq]

mutual
  /-- Every field has a distinct choice path, including nested array elements.
  The default reply covers exactly the values of the declared type. -/
  theorem Scalar.draw_iff {t : Scalar} {v : Data} :
      (∃ pick, t.draw pick = v) ↔ t.accepts v := by
    cases t with
    | record name fs =>
      cases v <;> simp only [Scalar.draw, Scalar.accepts, Data.record.injEq] <;>
        try simp
      exact fields_iff
    | array t n =>
      cases v <;> simp only [Scalar.draw, Scalar.accepts, Data.array.injEq] <;>
        try simp
      rename_i vs
      constructor
      · rintro ⟨pick, rfl⟩
        refine ⟨by simp, ?_⟩
        intro v h
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact (Scalar.draw_iff (t := t)).mp ⟨_, rfl⟩
      · rintro ⟨rfl, ok⟩
        exact array_coverage t vs fun v hv => (Scalar.draw_iff (t := t)).mpr (ok v hv)
    | unit => cases v <;> simp [Scalar.draw, Scalar.accepts]
    | bool =>
      cases v <;> simp [Scalar.draw, Scalar.accepts]
      rename_i b
      cases b
      · exact ⟨fun _ => 0, rfl⟩
      · exact ⟨fun _ => 1, rfl⟩
    | int ty =>
      cases v <;> simp [Scalar.draw, Scalar.accepts]
      rename_i x
      exact ⟨by rintro ⟨pick, rfl⟩; exact ty.fromBits_inRange _,
        fun h => ⟨fun _ => ty.toBits x, ty.fromBits_toBits h⟩⟩
    | float ty =>
      cases v <;> simp [Scalar.draw, Scalar.accepts]
      rename_i x
      exact ⟨by rintro ⟨pick, rfl⟩; exact ty.toBits_lt _,
        fun h => ⟨fun _ => x, ty.toBits_of_lt h⟩⟩
    | handle =>
      cases v <;> simp [Scalar.draw, Scalar.accepts]
      rename_i n
      exact ⟨fun _ => n, rfl⟩

  private theorem fields_iff {fs : List (String × Scalar)} {vs : List Data} :
      (∃ pick, drawFields fs pick = vs) ↔ acceptsFields fs vs := by
    cases fs with
    | nil => cases vs <;> simp [drawFields, acceptsFields]
    | cons f fs =>
      obtain ⟨name, t⟩ := f
      cases vs with
      | nil => simp [drawFields, acceptsFields]
      | cons v vs =>
        simp only [drawFields, List.cons.injEq, acceptsFields, ← Scalar.draw_iff (t := t),
          ← fields_iff (fs := fs)]
        constructor
        · rintro ⟨p, a, b⟩
          exact ⟨⟨_, a⟩, ⟨_, b⟩⟩
        · rintro ⟨⟨x, rfl⟩, ⟨xs, rfl⟩⟩
          refine ⟨prepend x xs, rfl, ?_⟩
          apply congrArg (drawFields fs)
          funext p
          cases p <;> rfl
end

private def resultChoices (s : Sample) : Choices
  | [] => s.nat
  | path => s.field (0 :: path)

private def callbackChoices (s : Sample) (i : Nat) : Choices
  | [] => s.argument i
  | path => s.field (2 :: i :: path)

/-- Choose any legal result and any contents of each writable buffer.
An unrefined callback may run any number of times in any order. -/
def unknown (sig : Signature) (input : Input) (sample : Sample) : Action := Id.run do
  let mut writes := []
  let mut updates := []
  let mut callbacks := []
  for t in sig.params, arg in input.args, i in [:sig.params.length] do
    match t, arg with
    | .bytes true, .bytes xs =>
      writes := (i, (List.range xs.length).map (sample.byte i)) :: writes
    | .ref true t, _ =>
      updates := (i, t.draw (fun p => sample.field (1 :: i :: p))) :: updates
    | .slice true t, .slice xs =>
      let vs := (List.range xs.length).map fun j => t.draw (fun p => sample.field (1 :: i :: j :: p))
      updates := (i, .slice vs) :: updates
    | .callback ps _, .callback => callbacks := (i, ps) :: callbacks
    | _, _ => pure ()
  if !callbacks.isEmpty && sample.flag then
    -- Test the actual argument positions. Each possible callback then
    -- corresponds to a finite Boolean branch in a symbolic scan.
    if let some (i, params) := callbacks.find? (fun c => c.1 == sample.nat) then
      let args := params.zipIdx.map fun (t, j) => t.draw (callbackChoices sample j)
      return .call i args writes updates
  return .ret (sig.result.draw (resultChoices sample)) writes updates

/-- The generated placeholder permits all ABI behaviors. -/
def Shadow.unknown {ps r} : Shadow ps r where
  run := FFI.unknown ⟨ps, r⟩
  total := false

end SomeLang.FFI
