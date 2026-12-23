import SomeLang.Compiler
import SomeLang.Proof.Family
import SomeLang.Proof.Law

/-!
Resolve the public law declarations of a module. References are anchored to
the actual defining module, including when two modules use the same short
name. A law always receives the selected code and foreign bindings.
-/

namespace SomeLang.Host
open Lean

abbrev NamedOp := String × Nat

inductive LawArg where
  | type (ty : Ty) (ops : List NamedOp)
  | operation (body : Nat)
  | callback (body : Nat) (env : Law.Closure) (name : String)
  deriving BEq

instance : Hashable LawArg where
  hash
    | .type ty ops => hash ((toExpr ty).hash, ops)
    | .operation body => hash body
    | .callback body env name => hash (body, env, name)

structure LawApp where
  source : Name
  decl : Name
  args : List LawArg
  deriving Hashable, BEq

@[export sl_named_op] def namedOp (name : String) (body : Nat) : NamedOp := (name, body)
@[export sl_law_type] def lawType (t : Ty) (ops : List NamedOp) := LawArg.type t ops
@[export sl_law_operation] def lawOperation (body : Nat) := LawArg.operation body
@[export sl_law_callback] def lawCallback (layout tag body : Nat) (name : String) :=
  LawArg.callback body ⟨layout, tag⟩ name
@[export sl_law_app] def lawApp (source decl : String) (args : List LawArg) : LawApp :=
  ⟨source.toName, decl.toName, args⟩

private def exportsFor (env : Environment) (source : Name) : Except String (Array Law.Export) := do
  let some idx := env.getModuleIdx? source | throw s!"missing law module '{source}'"
  return PersistentEnvExtension.getModuleEntries Law.exports env idx

private def kindsFor (env : Environment) (source decl : Name) : Except String (Array String) := do
  let some idx := env.getModuleIdxFor? decl | throw s!"missing law '{decl}'"
  unless env.getModuleIdx? source == some idx do throw s!"law '{decl}' must be defined in '{source}'"
  let some info := env.find? decl | throw s!"missing law '{decl}'"
  Law.argumentKinds info

def lawMetadata (env : Environment) (modules : List String) : Except String String := do
  let mut items := #[]
  for name in modules do
    let source := name.toName
    for e in ← exportsFor env source do
      let kinds ← kindsFor env source e.decl
      -- A definition can include a namespace qualifier. The editor selects
      -- the final identifier ending at Lean's recorded position.
      let ranges := declRangeExt.find? (level := .exported) env e.decl <|>
        declRangeExt.find? (level := .server) env e.decl
      let selection := ranges.map fun r =>
        (r.selectionRange.endPos.line, r.selectionRange.endPos.column)
      items := items.push <| Json.mkObj [
        ("module", toJson name), ("name", toJson e.decl.getString!),
        ("fullName", toJson e.decl.toString), ("params", toJson e.params),
        ("kinds", toJson kinds), ("selection", toJson selection)]
  return (Json.arr items).compress

structure LawContext where
  program : Expr
  bindings : Expr
  ty : Ty → Expr
  bodies : Nat

private def LawContext.operation (ctx : LawContext) (body : Nat)
    (env : Option Law.Closure := none) : MetaM Expr := do
  unless body < ctx.bodies do throwError "unknown operation at body {body}"
  return mkApp4 (mkConst ``Law.Operation.mk) ctx.program (toExpr body) ctx.bindings (toExpr env)

private def LawArg.bind (arg : LawArg) (ctx : LawContext) : MetaM Expr := do
  match arg with
  | .operation body => ctx.operation body
  | .callback body env _ => ctx.operation body (some env)
  | .type t ops =>
    let ty := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``String) (mkConst ``Law.Operation)
    let items ← ops.mapM fun (name, body) => do
      Meta.mkAppM ``Prod.mk #[toExpr name, ← ctx.operation body]
    return mkApp3 (mkConst ``Law.TypeBinding.mk) ctx.program (ctx.ty t) (← Meta.mkListLit ty items)

def LawApp.proposition (app : LawApp) (ctx : LawContext) : MetaM Expr := do
  let env ← getEnv
  let entries ← ofExcept <| exportsFor env app.source
  unless entries.any (·.decl == app.decl) do
    throwError "'{app.source}' does not export law '{app.decl}'"
  let kinds ← ofExcept <| kindsFor env app.source app.decl
  let actual := app.args.toArray.map fun arg =>
    match arg with | .type .. => "type" | .operation .. | .callback .. => "operation"
  unless kinds == actual do
    throwError "invalid arguments for law '{app.decl}', expected {kinds}, got {actual}"
  return mkAppN (mkConst app.decl) (← app.args.toArray.mapM (·.bind ctx))

/-- A formula on the right of `prove` asserts every member of the source
combination. None of the members can become an extra hypothesis. -/
def lawConclusion (atoms : List LawApp) (ctx : LawContext) : MetaM Expr := do
  let first :: rest := (← atoms.mapM (·.proposition ctx)).reverse
    | throwError "missing law predicate"
  return rest.foldl (fun tail atom => mkApp2 (mkConst ``And) atom tail) first

/-- Quantify over one instantiation of the whole graph. The statement and
each assumption must refer to the same instantiation. -/
def lawStatement (template bindings : Expr) (bodies : Nat) (family : Option Proof.Family)
    (givens : List LawApp) (claim : LawContext → MetaM Expr) : MetaM Expr := do
  let bind (ctx : LawContext) := do
    let atoms ← givens.mapM (·.proposition ctx)
    return atoms.foldr (fun p q => mkForall `given .default p q) (← claim ctx)
  match family with
  | none => bind ⟨template, bindings, toExpr, bodies⟩
  | some generic =>
    let f := toExpr generic
    let t := mkApp2 (mkConst ``Proof.Family.Instance) f template
    Meta.withLocalDeclD `instance_ t fun i => do
      let program := mkApp3 (mkConst ``Proof.Family.Instance.program) f template i
      let ty := mkApp3 (mkConst ``Proof.Family.Instance.ty) f template i
      let result ← bind ⟨program, bindings, fun x => mkApp ty (toExpr x), bodies⟩
      Meta.mkForallFVars #[i] result

end SomeLang.Host
