import SomeLang.Compiler
import Examples.Checkpoint

/-!
The two sorting examples share one proof pattern. Compile the call for
arbitrary byte keys and any continuation of the wrapper. A client checks
the complete graph, then proves its own assertion on each return path.

A checkpoint records all cells, including the tags in the stable example.
The two sample runs propose the heap layout on each path. They do not
establish reachability. The proofs check the complete states for every
input by reduction of the actual runtime.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Pair
open SomeLang.Runtime SomeLang.Runtime.Assertion

structure Fixture where
  source : Program
  data : Nat
  callee : Nat

def suffix (p : Program) := p.bodies.head!.blocks.tail

-- The first block constructs the pair and calls the sort. The remaining
-- blocks belong to the caller, including all its assertion markers.
def Fixture.link (f : Fixture) (rest : List Block) : Program :=
  let caller := f.source.bodies.head!
  let caller := { caller with blocks := caller.blocks.take 1 ++ rest }
  { f.source with bodies := caller :: f.source.bodies.tail }

def Fixture.steps (f : Fixture) := f.source.bodies.head!.blocks.head!.ops.length

def args (a b : Int) : List Value := [.int .u8 a, .int .u8 b]

def Fixture.sample (f : Fixture) (a b : Int) :=
  ((fromEntry f.source 0 0 {} f.steps (args a b)).getD ([], default)).2

def Fixture.returned (f : Fixture) (a b : Int) :=
  (Call.check 0 0 f.callee 4096 (f.sample a b)).getD default

-- A plain byte is its own key. In an Item the first field is the key.
private def setKey (s : State) (element : Nat) (v : Int) : State := Id.run do
  let key := match (s.cells.get? element).bind Cell.value with
    | some (.aggregate _ (i :: _)) => i
    | _ => element
  let some c := s.cells.get? key | return s
  return { s with cells := s.cells.insert key {c with value := some (.scalar (.int .u8 v))} }

def Fixture.instantiate (f : Fixture) (s : State) (rest : List Block) (w : FFI.World)
    (a b x y : Int) : State := Id.run do
  let s := Checkpoint.setInt (Checkpoint.setInt s 0 .u8 a) 1 .u8 b
  let s := {s with program := f.link rest, world := w}
  let some frame := s.stack.head? | return s
  let some id := frame.locals[f.data]? | return s
  let some (.aggregate _ [i, j]) := (s.cells.get? id).bind Cell.value | return s
  return setKey (setKey s i x) j y

structure Frames extends Fixture where
  start : State
  increasing : State
  decreasing : State

structure Context where
  rest : List Block
  world : FFI.World
  a : Int
  b : Int
  site : Nat
  deriving Inhabited

namespace Frames

def before (f : Frames) (r : List Block) (w : FFI.World) (a b : Int) :=
  f.instantiate f.start r w a b a b

def stay (f : Frames) (r : List Block) (w : FFI.World) (a b : Int) :=
  f.instantiate f.increasing r w a b a b

def swap (f : Frames) (r : List Block) (w : FFI.World) (a b : Int) :=
  f.instantiate f.decreasing r w a b b a

def Runs (f : Frames) (x : Context) : Prop :=
  Call 0 x.site f.callee (f.before x.rest x.world x.a x.b)
    (if x.b < x.a then f.swap x.rest x.world x.a x.b else f.stay x.rest x.world x.a x.b)

structure Valid (f : Frames) : Prop where
  params : ∀ r, parameterTypes (f.link r) = [.int .u8, .int .u8]
  prepare : ∀ r w a b site, IntTy.u8.inRange a → IntTy.u8.inRange b →
    fromEntry (f.link r) 0 site w f.steps (args a b) = some ([], f.before r w a b)
  run : ∀ x, f.Runs x

-- A closed choice term keeps the machine's shared heap expressions
-- intact when the proof splits at the comparator.
noncomputable def witness (f : Frames) := Classical.epsilon fun x => ¬ f.Runs x

theorem allContexts {f : Frames} (proof : f.Runs f.witness) : ∀ x, f.Runs x := by
  intro x
  apply Classical.byContradiction
  intro bad
  exact Classical.epsilon_spec (show ∃ x, ¬ f.Runs x from ⟨x, bad⟩) proof

theorem Valid.resume {f : Frames} (certificate : f.Valid) (p : Program) (site : Nat) (w : FFI.World)
    (linked : p = f.link (suffix p)) (present : existsStart p 0 site = true)
    (reverse : ∀ a b : Int, IntTy.u8.inRange a → IntTy.u8.inRange b → b < a →
      Continuation 0 site [] (f.swap (suffix p) w a b))
    (forward : ∀ a b : Int, IntTy.u8.inRange a → IntTy.u8.inRange b → ¬ b < a →
      Continuation 0 site [] (f.stay (suffix p) w a b)) :
    AssertionHoldsAt p 0 site w := by
  refine ofInputs ?_ present
  conv => lhs; rw [linked, certificate.params]
  change ∀ a : Int, IntTy.u8.inRange a → ∀ b : Int, IntTy.u8.inRange b → _
  intro a ha b hb
  rw [linked]
  have call := certificate.run ⟨suffix p, w, a, b, site⟩
  simp only [Runs] at call
  refine Visits.fromEntry (certificate.prepare _ w a b site ha hb) (call.resume ?_)
  split
  · exact reverse a b ha hb (by assumption)
  · exact forward a b ha hb (by assumption)

end Frames
end SomeLang.Examples.Contracts.Algorithm.Pair
