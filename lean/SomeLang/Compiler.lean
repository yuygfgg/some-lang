import Lean
import SomeLang.Compiler.API
import SomeLang.Compiler.Editor
import SomeLang.Compiler.Compare
import SomeLang.Compiler.Display

/-!
Bind a program that the driver has already compiled. The resulting
definitions contain only constructors and literals. Proofs reduce these
definitions without calling Rust or trusting an external evaluation result.
-/

namespace SomeLang.Compiler
open Lean Elab Command

deriving instance ToExpr for IntTy
deriving instance ToExpr for FloatTy
deriving instance ToExpr for NumTy
deriving instance ToExpr for Ty
deriving instance ToExpr for Layout
deriving instance ToExpr for Address
deriving instance ToExpr for RefMode
deriving instance ToExpr for Region
deriving instance ToExpr for Loan
deriving instance ToExpr for Value, Fields
deriving instance ToExpr for Projection
deriving instance ToExpr for Place
deriving instance ToExpr for UnaryOp
deriving instance ToExpr for BinaryOp
deriving instance ToExpr for LocalRole
deriving instance ToExpr for Local
deriving instance ToExpr for Operand
deriving instance ToExpr for CleanupReason
deriving instance ToExpr for Op
deriving instance ToExpr for Intrinsic
deriving instance ToExpr for Term
deriving instance ToExpr for Block
deriving instance ToExpr for Body
deriving instance ToExpr for Program
deriving instance ToExpr for Location
deriving instance ToExpr for BodyInfo
deriving instance ToExpr for Runtime.Resource
deriving instance ToExpr for Runtime.Tags
deriving instance ToExpr for Runtime.Intrinsic
deriving instance ToExpr for FFI.Scalar
deriving instance ToExpr for FFI.Param
deriving instance ToExpr for FFI.Signature
deriving instance ToExpr for Runtime.Foreign
deriving instance ToExpr for Runtime.Target
deriving instance ToExpr for Runtime.Term
deriving instance ToExpr for Runtime.Block
deriving instance ToExpr for Runtime.Body
deriving instance ToExpr for Runtime.Program

def defineData {α : Type} [ToExpr α] (name : Name) (value : α) : CommandElabM Unit := do
  let decl := Declaration.defnDecl {
    name
    levelParams := []
    type := toTypeExpr α
    value := toExpr value
    hints := .regular 1
    safety := .safe
  }
  liftCoreM do
    -- Lean reserves executable code named `main` for its IO entry point.
    -- A source entry is a reducible data definition.
    if name == `main then addDecl decl else addAndCompile decl
    enableRealizationsForConst name

private def localLayout : Ty → Option Nat
  | .aggregate id | .shared (.aggregate id) | .exclusive (.aggregate id) => some id
  | _ => none

private def defineBodyNames (name : Name) (data : Capture) (index : Nat) : CommandElabM Unit := do
  let some info := data.sources[index]? | return
  let some body := data.program.bodies[index]? | return
  if let some (layout, tag) := data.environment? index then
    defineData (name ++ `layout) layout
    defineData (name ++ `tag) tag
  for (header, i) in info.loopHeaders.zipIdx do
    defineData (name ++ Name.mkSimple s!"loop{i}") header
  if let some ⟨.aggregate layout, _⟩ := body.locals[body.returnLocal]? then
    defineData (name ++ `resultLayout) layout
  let mut bindings : NameMap (Option Nat) := {}
  for (spelling, slot) in info.bindings do
    let key := Name.str (name ++ `locals) spelling
    bindings := bindings.insert key (if bindings.contains key then none else some slot)
  for (key, slot) in bindings do
    let some i := slot | continue
    let some decl := body.locals[i]? | continue
    defineData key i
    if let some layout := localLayout decl.ty then defineData (key ++ `layout) layout

def registerProgram (name : Name) (data : Capture) : CommandElabM Unit := do
  defineData name data.program
  defineData (name ++ `sources) data.sources
  defineBodyNames name data data.program.entry
  -- A short name can denote several imports or generic instances. Only
  -- introduce a name when it uniquely selects one entry in the tables.
  let mut aliases : NameMap (Option Nat) := {}
  for (info, i) in data.sources.zipIdx do
    let short := (info.name.splitOn "::").getLast?.getD info.name
    let key := Name.str (name ++ `functions) short
    aliases := aliases.insert key (if aliases.contains key then none else some i)
  for (info, i) in data.layoutInfo.zipIdx do
    if !info.name.isEmpty then
      let key := Name.str (name ++ `layouts) info.name
      aliases := aliases.insert key (if aliases.contains key then none else some i)
  for variant in data.variants do
    let key := Name.str (Name.str (name ++ `tags) variant.owner) variant.member
    aliases := aliases.insert key (if aliases.contains key then none else some variant.tag)
  for (key, index) in aliases do
    if let some n := index then
      defineData key n
      if key.getPrefix == name ++ `functions && n != data.program.entry then
        defineBodyNames key data n

end SomeLang.Compiler
