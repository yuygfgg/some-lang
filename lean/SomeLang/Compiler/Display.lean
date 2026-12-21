import SomeLang.Source
import SomeLang.Numeric

/-! Display an entry's source bindings, loop headers and concrete results. -/

namespace SomeLang.Compiler

def BodyInfo.localName? (b : BodyInfo) (slot : Nat) : Option String :=
  (b.bindings.find? (·.2 == slot)).map Prod.fst

def typeLabel (layouts : List LayoutInfo) : Ty → String
  | .int .usize => "usize"
  | .int t => (if t.signed then "i" else "u") ++ toString t.width
  | .float t => s!"f{t.width}"
  | .bool => "bool"
  | .unit => "void"
  | .never => "never"
  | .aggregate i => (layouts[i]?.map (·.description)).getD s!"layout {i}"
  | .buffer t => s!"[{typeLabel layouts t}]"
  | .array t => s!"Array<{typeLabel layouts t}>"
  | .boxed t => s!"Box<{typeLabel layouts t}>"
  | .shared t => s!"&{typeLabel layouts t}"
  | .exclusive t => s!"&mut {typeLabel layouts t}"
  | .sharedSlice t => s!"&[{typeLabel layouts t}]"
  | .exclusiveSlice t => s!"&mut [{typeLabel layouts t}]"

namespace Capture

def typeName (c : Capture) : Ty → String := typeLabel c.layoutInfo

private def floatText (ty : FloatTy) (x : Nat) : String :=
  let text := match ty with
    | .f32 => toString (Float32.ofBits x.toUInt32)
    | .f64 => toString (Float.ofBits x.toUInt64)
  let bits := Nat.toDigits 16 x
  let pad := List.replicate (ty.width / 4 - bits.length) '0'
  text ++ " (0x" ++ String.ofList (pad ++ bits) ++ ")"

private def showMembers (items : List String) (left right : String) : String :=
  left ++ String.intercalate ", " items ++ right

private def aggregate (c : Capture) (i : Nat) (tag : Option Nat) (items : List String) : String :=
  match c.program.layouts[i]?, c.layoutInfo[i]? with
  | some (.inlineArray ..), _ => showMembers items "[" "]"
  | some (.tuple ..), _ => showMembers items "(" (if items.length == 1 then ",)" else ")")
  | some (.record ..), some info =>
    let fields := (info.fields.zip items).map fun (name, value) => s!"{name}: {value}"
    info.name ++ showMembers fields " { " " }"
  | some (.enumTy ..), _ =>
    let name := match c.variants.find? (fun v => some v.tag == tag) with
      | some v => v.owner ++ "::" ++ v.member
      | none => s!"variant {repr tag}"
    if items.isEmpty then name else name ++ showMembers items "(" ")"
  | some (.callable ..), some info =>
    info.description ++ s!" [environment {tag.getD 0}]" ++ showMembers items "(" ")"
  | _, _ => showMembers items s!"layout {i}(" ")"

mutual
  def display (c : Capture) : Value → String
    | .int _ n => toString n
    | .float t x => floatText t x
    | .bool b => toString b
    | .unit => "()"
    | .buffer _ fs | .array _ _ fs => showMembers (c.members fs) "[" "]"
    | .aggregate i tag fs => c.aggregate i tag (c.members fs)
    | .boxed _ fs => showMembers (c.members fs) "boxed(" ")"
    | v => toString (repr v)

  private def members (c : Capture) : Fields → List String
    | .nil => []
    | .present v rest => c.display v :: c.members rest
    | .vacant rest => "_" :: c.members rest
end

def signature (layouts : List LayoutInfo) (locals : List Local) (resultSlot : Nat)
    (info : BodyInfo) : String :=
  let args := locals.zipIdx.filterMap fun (d, i) => do
    guard d.role.isParameter
    let marker := match d.role with
      | .vacantParameter _ => "vacant "
      | _ => ""
    let name := (info.localName? i).getD s!"slot{i}"
    return s!"{marker}{name}: {typeLabel layouts d.ty}"
  let result := (locals[resultSlot]?.map (fun d => typeLabel layouts d.ty)).getD "?"
  s!"fn {info.name}{showMembers args "(" ")"} -> {result}"

def inspect (c : Capture) : String := Id.run do
  let mut lines := #[]
  for ((b, info), i) in (c.program.bodies.zip c.sources).zipIdx do
    lines := lines.push s!"body {i}  {signature c.layoutInfo b.locals b.returnLocal info}"
    if let some (layout, tag) := c.environment? i then
      let loc := (info.locals.head?.map toString).getD ""
      lines := lines.push s!"  environment  layout {layout}  tag {tag}  {loc}"
    for (name, slot) in info.bindings do
      let some loc := info.locals[slot]? | continue
      let some d := b.locals[slot]? | continue
      lines := lines.push s!"  slot {slot}  {name}: {c.typeName d.ty}  {loc}"
    for (block, j) in info.loopHeaders.zipIdx do
      let some loc := lookup c.sources ⟨i, block, 0⟩ | continue
      lines := lines.push s!"  loop{j}  block {block}  {loc}"
  for (info, i) in c.layoutInfo.zipIdx do
    lines := lines.push s!"layout {i}  {info.description}"
  for v in c.variants do
    lines := lines.push s!"tag {v.tag}  {v.owner}::{v.member}"
  return String.intercalate "\n" lines.toList

end Capture
end SomeLang.Compiler
