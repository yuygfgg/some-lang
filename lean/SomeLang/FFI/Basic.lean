import SomeLang.Numeric.Lemmas

/-!
An external specification has access to ABI values, past replies and a
fresh sample. Only the runtime can apply its effects to the program store.
The sample stream is universally quantified in each assertion theorem.
-/

namespace SomeLang.FFI

inductive Scalar where
  | unit
  | bool
  | int (ty : IntTy)
  | float (ty : FloatTy)
  | handle
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Param where
  | scalar (ty : Scalar)
  | bytes (writable : Bool)
  | callback (params : List Scalar) (result : Scalar)
  deriving Repr, BEq, DecidableEq, Inhabited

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
  deriving Inhabited

def Sample.signed (s : Sample) : Int :=
  if s.flag then -(s.nat : Int) - 1 else s.nat

/-- Select any integer in an inclusive interval. An empty interval returns
the lower endpoint. Keep the bounds visible to arithmetic proof search. -/
@[simp] def Sample.between (s : Sample) (lo hi : Int) : Int :=
  max lo (min hi s.signed)

abbrev Writes := List (Nat × List UInt8)

/-- Each write replaces a prefix of the mutable slice at the given
argument index. After a callback the shadow runs again with its result. -/
inductive Action where
  | ret (result : Data) (writes : Writes := [])
  | call (index : Nat) (arguments : List Data) (writes : Writes := [])
  | stop
  | invalid
  deriving Repr, Inhabited

/-- The snapshots a well-typed external frame can supply. -/
inductive Arguments : List Param → List Data → Prop where
  | nil : Arguments [] []
  | int : Arguments ps xs → Arguments (.scalar (.int t) :: ps) (.int n :: xs)
  | float : Arguments ps xs → Arguments (.scalar (.float t) :: ps) (.float n :: xs)
  | bool : Arguments ps xs → Arguments (.scalar .bool :: ps) (.bool b :: xs)
  | handle : Arguments ps xs → Arguments (.scalar .handle :: ps) (.handle n :: xs)
  | bytes : Arguments ps xs → Arguments (.bytes w :: ps) (.bytes data :: xs)
  | callback : Arguments ps xs → Arguments (.callback args ret :: ps) (.callback :: xs)

def Scalar.accepts : Scalar → Data → Prop
  | .int t, .int n => t.inRange n
  | .float t, .float b => b < 2 ^ t.width
  | .handle, .handle _ | .bool, .bool _ | .unit, .unit => True
  | _, _ => False

/-- Evidence that every well-typed request returns a legal scalar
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

def Scalar.draw (t : Scalar) (n : Nat) : Data :=
  match t with
  | .unit => .unit
  | .bool => .bool (n % 2 == 1)
  | .int k => .int (k.fromBits n)
  | .float k => .float (k.toBits n)
  | .handle => .handle n

/-- The default scalar reply covers exactly the declared ABI values. -/
theorem Scalar.draw_iff {t : Scalar} {v : Data} :
    (∃ n, t.draw n = v) ↔ t.accepts v := by
  constructor
  · rintro ⟨n, rfl⟩
    cases t with
    | int ty => exact IntTy.fromBits_inRange ty n
    | float ty => exact FloatTy.toBits_lt ty n
    | _ => trivial
  · cases t <;> cases v <;> intro h <;> try contradiction
    · exact ⟨0, rfl⟩
    · rename_i b
      cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rename_i ty x
      exact ⟨ty.toBits x, congrArg Data.int (IntTy.fromBits_toBits h)⟩
    · rename_i ty bits
      exact ⟨bits, congrArg Data.float (FloatTy.toBits_of_lt h)⟩
    · exact ⟨_, rfl⟩

/-- Choose any legal result and any contents of each writable buffer.
An unrefined callback may run any number of times in any order. -/
def unknown (sig : Signature) (input : Input) (sample : Sample) : Action := Id.run do
  let mut writes := []
  let mut callbacks := []
  for t in sig.params, arg in input.args, i in [:sig.params.length] do
    match t, arg with
    | .bytes true, .bytes xs =>
      writes := (i, (List.range xs.length).map (sample.byte i)) :: writes
    | .callback ps _, .callback => callbacks := (i, ps) :: callbacks
    | _, _ => pure ()
  if !callbacks.isEmpty && sample.flag then
    -- Test the actual argument positions. Each possible callback then
    -- corresponds to a finite Boolean branch in a symbolic scan.
    if let some (i, params) := callbacks.find? (fun c => c.1 == sample.nat) then
      let args := params.zipIdx.map fun (t, j) => t.draw (sample.argument j)
      return .call i args writes
  return .ret (sig.result.draw sample.nat) writes

/-- The generated placeholder permits all ABI behaviors. -/
def Shadow.unknown {ps r} : Shadow ps r where
  run := FFI.unknown ⟨ps, r⟩
  total := false

end SomeLang.FFI
