import SomeLang.Runtime.IR

/-! Source information stays separate from executable instructions. -/

namespace SomeLang.Compiler

structure Location where
  file : String
  line : Nat
  column : Nat
  deriving Repr, BEq, Inhabited

instance : ToString Location where
  toString loc := s!"{loc.file}:{loc.line}:{loc.column}"

structure BodyInfo where
  name : String
  locals : List Location
  bindings : List (String × Nat)
  points : List (List Location)
  loopHeaders : List Nat
  deriving Repr, BEq, Inhabited

/-- Source labels for enum tags. Each tag belongs to one nominal definition. -/
structure VariantName where
  owner : String
  member : String
  tag : Nat
  deriving Repr, BEq, Inhabited

/-- Nominal names and field labels in layout order. -/
structure LayoutInfo where
  name : String
  description : String
  fields : List String
  deriving Repr, BEq, Inhabited

structure Capture where
  program : Program
  sources : List BodyInfo
  layoutInfo : List LayoutInfo
  variants : List VariantName
  deriving Repr, BEq, Inhabited

def Capture.loopHeaders (c : Capture) : List Nat :=
  (c.sources[c.program.entry]?.map BodyInfo.loopHeaders).getD []

/-- The environment layout and its tag at every call to this closure body. -/
def Capture.environment? (c : Capture) (body : Nat) : Option (Nat × Nat) :=
  c.program.bodies.findSome? fun caller =>
    caller.blocks.findSome? fun block => do
      let .call (.callable callee targets) .. := block.term | none
      let tag ← targets.idxOf? body
      let .aggregate layout := (← caller.locals[callee.base]?).ty | none
      return (layout, tag)

def lookup (sources : List BodyInfo) (point : Point) : Option Location := do
  let info ← sources[point.body]?
  let block ← info.points[point.block]?
  block[point.operation]?

end SomeLang.Compiler
