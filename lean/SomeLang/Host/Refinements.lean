import SomeLang.Compiler
import SomeLang.FFI.Refine

/-! Resolve a Lean refinement against the actual C declaration. Keep the
shadow as a reference in the proposition. The compiler never evaluates a
user definition to construct the trusted portion of the environment. -/

namespace SomeLang.Host
open Lean Elab Command

structure External where
  name : String
  decl : Runtime.Foreign
  declared : Bool

@[export sl_ffi_decl] def ffiDecl (symbol name : String) (sig : FFI.Signature)
    (declared : Bool) : External :=
  ⟨name, ⟨symbol, sig, []⟩, declared⟩

def externals (image : Compiler.Image) : List External := Id.run do
  let mut entries := []
  for body in image.program.bodies, source in image.sources do
    for block in body.blocks do
      if let .external decl := block.term then
        entries := ⟨source.name, decl, true⟩ :: entries
  return entries.reverse

structure Assumptions where
  bindings : Expr
  registered : List String
  protectedCalls : List String
  descriptions : List String

private def External.matchesName (e : External) (selector : String) : Bool :=
  selector == e.decl.symbol || selector == e.name

private def implementation (e : External) (name : Name) : CommandElabM (Option (Expr × Bool)) := do
  let info ← getConstInfo name
  let params := toExpr e.decl.signature.params
  let result := toExpr e.decl.signature.result
  let expected := mkApp2 (mkConst ``FFI.Shadow) params result
  unless info.levelParams.isEmpty do throwError "expected a concrete refinement for {e.decl.symbol}"
  let shadow ← liftTermElabM do
    if (← Meta.whnf info.type).isAppOf ``FFI.Shadow then return mkConst name
    let some adapter ← observing? (Meta.mkAppM ``FFI.pureShadow #[mkConst name])
      | throwError "expected a pure Lean function or {expected} for '{e.decl.symbol}'"
    return adapter
  let .ok actual := Kernel.check (← getEnv) {} shadow | throwError "invalid refinement {name}"
  let .ok true := Kernel.isDefEq (← getEnv) {} actual expected
    | throwError "refinement {name} for '{e.decl.symbol}' has type\n  {info.type}\nexpected\n  {expected}"
  let unknown := mkApp2 (mkConst ``FFI.Shadow.unknown) params result
  if let .ok true := Kernel.isDefEq (← getEnv) {} shadow unknown then return none
  let cert := mkApp3 (mkConst ``FFI.Shadow.replies) params result shadow
  let safe := match Kernel.whnf (← getEnv) {} cert with
    | .ok proof => proof.isAppOf ``Option.some
    | .error _ => false
  return some (mkApp3 (mkConst ``FFI.Shadow.erase) params result shadow, safe)

def resolveRefinements (entries : List External) (ownerFile := false) : CommandElabM Assumptions := do
  let env ← getEnv
  let localSpecs := FFI.refinements.getEntries env
  let allSpecs := FFI.refinements.getState env
  -- Validate transitive registrations as well as the file's own selectors.
  -- Only the executable's companion can also specify imported functions.
  let required := if ownerFile then allSpecs else localSpecs
  for spec in required do
    let selector := spec.selector
    unless entries.any (·.matchesName selector) do
      if ownerFile then
        throwError "unknown foreign function '{selector}' in the adjacent source module"
      throwError "unknown foreign function '{selector}' in this program"
  let mut definitions := #[]
  let mut symbols := []
  let mut protectedCalls := []
  let mut descriptions := []
  for e in entries do
    let available := allSpecs.filter fun r => e.matchesName r.selector
    let overrides := available.filter (·.source.getPrefix == `SomeLang.Foreign.Entry)
    let selected := localSpecs.filter fun r => e.matchesName r.selector
    let candidates := if !selected.isEmpty then selected else
      if !overrides.isEmpty then overrides else available
    match candidates with
    | [] => descriptions := s!"{e.decl.symbol} (unconstrained)" :: descriptions
    | [spec] =>
      let name := spec.implementation
      let origin := if ownerFile then "" else
        if !selected.isEmpty then " [proof file]" else
        if !overrides.isEmpty then " [entry]" else
        if spec.source.getPrefix == `SomeLang.Foreign.Library then " [declaration]" else
        s!" [import {spec.source}]"
      symbols := e.decl.symbol :: symbols
      let some (handler, safe) ← implementation e name | do
        descriptions := s!"{e.decl.symbol} (unconstrained){origin}" :: descriptions
        continue
      unless safe do protectedCalls := e.decl.symbol :: protectedCalls
      let pair ← liftTermElabM <| Meta.mkAppM ``Prod.mk #[toExpr e.decl.symbol, handler]
      definitions := definitions.push pair
      descriptions := s!"{e.decl.symbol} (trusted: {name}){origin}" :: descriptions
    | _ => throwError "conflicting refinements for foreign function '{e.decl.symbol}'"
  let pairType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``FFI.Implementation)
  let pairs ← liftTermElabM <| Meta.mkListLit pairType definitions.toList
  return ⟨pairs, symbols.reverse, protectedCalls.reverse, descriptions.reverse⟩

end SomeLang.Host
