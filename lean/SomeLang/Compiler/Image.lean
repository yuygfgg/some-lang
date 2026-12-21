import SomeLang.Runtime.IR
import SomeLang.Source
import SomeLang.Validate

/-! All consumers start with one concrete instance graph. The sequential
cutpoint rules use a smaller representation of graphs that meet their
preconditions. Conversion never drops a reachable operation or callee. -/

namespace SomeLang.Compiler

structure Image where
  program : Runtime.Program
  sources : List BodyInfo
  layoutInfo : List LayoutInfo
  variants : List VariantName
  deriving Repr, Inhabited

namespace Image

private def call (tags : Runtime.Tags) (locals : List Local) (target : Runtime.Target)
    (args : List Operand) (dst next : Nat) : Except String Term := do
  match target with
  | .direct id => return .call id args dst next
  | .callable place targets => return .invoke place targets args dst next
  | .intrinsic op =>
    let intrinsic := fun op => Term.intrinsic op dst next
    match op, args with
    | .array, [] => return intrinsic .array
    | .len, [v] => return .len v dst next
    | .push, [a, v] => return intrinsic (.push a v)
    | .remove, [a, i] => return intrinsic (.remove a i)
    | .clear, [a] => return intrinsic (.clear a)
    | .boxed, [v] => return intrinsic (.boxed v)
    | .unbox, [v] => return intrinsic (.unbox v)
    | .splitAt, [s, i] => return intrinsic (.splitAt s i)
    | .parseI64, [s] =>
      return intrinsic (.parseI64 s tags.resultOk tags.resultErr tags.parseInvalid)
    | .abort, [] => return .abort
    | .bitCast, [v] =>
      let some t := locals[dst]?.bind (·.ty.num?) | throw "invalid bit_cast destination"
      return .bitCast v t dst next
    | _, _ => throw s!"{repr op} requires the full runtime"
  | _ => throw "generator and task calls require the full runtime"

private def project (tags : Runtime.Tags) (b : Runtime.Body) : Except String Body := do
  let blocks ← b.blocks.mapM fun block => do
    let term : Term ← match block.term with
      | .goto t => pure (.goto t)
      | .branch c l r => pure (.branch c l r)
      | .switchTag v ts => pure (.switchTag v ts)
      | .call target args dst next => call tags b.locals target args dst next
      | .ret => pure .ret
      | .abort => pure .abort
      | .unreachable => pure .unreachable
      | .external .. => throw "a foreign call needs an external world"
      | .suspend .. | .completeGenerator => throw "generator control flow requires the full runtime"
    return Block.mk block.ops term
  return ⟨b.locals, b.entry, b.returnLocal, blocks⟩

def sequential (c : Image) : Except String Capture := do
  let p := c.program
  unless p.destructors.isEmpty do throw "user destructors require the full runtime"
  unless p.resources.isEmpty do throw "resource handles require the full runtime"
  let bodies ← p.bodies.mapM (project p.tags)
  let program : Program := ⟨bodies, p.entry, p.layouts⟩
  program.validate
  return ⟨program, c.sources, c.layoutInfo, c.variants⟩

end Image

end SomeLang.Compiler
