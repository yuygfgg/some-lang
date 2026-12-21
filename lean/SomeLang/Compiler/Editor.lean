import SomeLang.Audit
import SomeLang.Compiler.API
import SomeLang.Compiler.Image
import SomeLang.Compiler.Prefix

/-!
Lean's language server runs independently of the some-lang compiler. It
can reuse the data definitions in a checked module. The compiler intercepts
each MIR request before command elaboration and supplies the current graph.
An editor command cannot import a theorem from the file under edit.
-/

namespace SomeLang.Compiler.Editor
open Lean Elab Command

private def moduleFor : List String → Option Name
  | "std" :: packageName :: "Proof" :: parts =>
    let base := Name.str `SomeLang.Std packageName.capitalize
    some (parts.foldl Name.str base)
  | "Examples" :: parts => some (parts.foldl Name.str `Examples)
  | _ :: rest => moduleFor rest
  | [] => none

def objectPath (file : System.FilePath) : System.FilePath :=
  let dir := file.parent.getD "." / ".some-build" / "lean"
  dir / ((file.withExtension "olean").fileName.getD "Proof.olean")

private def isProgram (d : DefinitionVal) : Bool :=
  d.type.isConstOf ``Program || d.type.isConstOf ``Runtime.Program

private def isBinding (name : Name) (d : DefinitionVal) : Bool :=
  name.isPrefixOf d.name &&
    (d.name == name || d.name == name ++ `sources || d.type.isConstOf ``Nat)

private def isAssertion (prop : Expr) : Bool :=
  prop.isAppOf `SomeLang.Proof.AssertionHolds ||
    prop.isAppOf `SomeLang.Runtime.AssertionHoldsAt ||
    prop.isAppOf `SomeLang.Runtime.AssertionHoldsWith

private def isShadowModule : Name → Bool
  | .str parent name => parent.getPrefix == `SomeLang.Foreign && name.startsWith "F"
  | _ => false

-- The last argument of AssertionHoldsWith contains the selected implementations.
-- Include only the selected definitions and the helpers their terms use.
private partial def visit (lookup : Name → Option ConstantInfo) (name : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  if (← get).1.contains name then return
  let some info := lookup name | return
  modify fun (seen, defs) => (seen.insert name, defs)
  for dep in info.getUsedConstantsAsSet do
    visit lookup dep
  modify fun (seen, defs) => (seen, defs.push info)

private def shadowDefs (decls : Array ConstantInfo) (lookup : Name → Option ConstantInfo) :
    Array ConstantInfo := Id.run do
  let mut roots : NameSet := {}
  for decl in decls do
    let .defnInfo d := decl | continue
    if d.value.isAppOfArity `SomeLang.Runtime.AssertionHoldsWith 4 then
      roots := roots ++ d.value.appArg!.getUsedConstantsAsSet
  let walk := do for name in roots do visit lookup name
  return (walk.run ({}, #[])).2.2

-- The editor has no SDK search path. Store the selected shadow definitions
-- with the MIR. Omit local proof declarations and module initializers.
private def shadowCache? (env : Environment) : Option ModuleData := do
  let imports := env.imports.filter (isShadowModule ·.module)
  guard (!imports.isEmpty)
  let decls := env.toKernelEnv.constants.foldStage2 (fun cs _ c => cs.push c) #[]
  let defs := shadowDefs decls fun name => do
    let idx ← env.getModuleIdxFor? name
    guard <| isShadowModule env.header.moduleNames[idx]!
    env.find? name
  let programs := decls.filterMap fun
    | .defnInfo d => if isProgram d then some d.name else none
    | _ => none
  let bindings := decls.filter fun
    | .defnInfo d => isAssertion d.value || programs.any (isBinding · d)
    | _ => false
  let constants := bindings ++ defs
  return { (default : ModuleData) with
    imports, constants, constNames := constants.map (·.name) }

-- Publish a Lean object outside the import path. The next compiler check
-- always creates its own program definitions, even when this file exists.
def cache (file : System.FilePath) (env : Environment) : IO Unit := do
  let obj := objectPath file
  let pending := obj.withExtension s!"{← IO.Process.getPID}.olean"
  IO.FS.createDirAll (obj.parent.getD ".")
  match shadowCache? env with
  | some snapshot => saveModuleData pending env.mainModule snapshot
  | none => writeModule env pending
  IO.FS.rename pending obj

-- The compiler installs the current bindings itself. Only the editor
-- may read an old module, even if a macro emits a binding command.
initialize hosted : EnvExtension Bool ← registerEnvExtension (pure false)

-- Keep the mapped module for this document's environment only.
initialize data : EnvExtension (Option ModuleData) ← registerEnvExtension (pure none)

private def current : CommandElabM ModuleData := do
  let env ← getEnv
  if hosted.getState env then throwError "use a top-level MIR binding"
  if let some module := data.getState env then return module
  let path := System.FilePath.mk (← getFileName)
  let obj ← match moduleFor (path.withExtension "").components with
    | some name => findOLean name
    | none => pure (objectPath path)
  unless ← obj.pathExists do
    throwError "no checked MIR bindings. Run `some-lang check {path}` in the project"
  let (module, _) ← readModuleData obj
  modifyEnv fun env => data.setState env (some module)
  return module

-- A document option must not disable kernel checks on imported data.
private def checked (d : ConstantInfo) (compile := false) : CoreM Unit := do
  if d.isUnsafe || d.isPartial || d.type.hasSorry || (d.value? true).any Expr.hasSorry then
    throwError "invalid cached declaration {d.name}"
  withOptions (debug.skipKernelTC.set · false) do
    match d with
    | .defnInfo val =>
      if compile then addAndCompile (.defnDecl val) else addDecl (.defnDecl val)
    | .thmInfo val =>
      addDecl (.thmDecl val)
      Audit.checkTheorem val.name
    | _ => throwError "unsupported cached declaration {d.name}"

private def install (name : Name) : CommandElabM Unit := do
  let module ← current
  let some (.defnInfo root) := module.constants.find? (·.name == name)
    | throwError "no MIR binding for {name} in the last checked module"
  unless isProgram root do
    throwError "{name} is not a compiled MIR program"
  for info in module.constants do
    let .defnInfo d := info | continue
    -- A binding contains only the program, the source map and numeric
    -- aliases. Kernel checking runs again in the editor's environment.
    unless isBinding name d do continue
    liftCoreM do
      checked info (compile := d.name != `main)
      enableRealizationsForConst d.name

-- Do not import any module named by a cache. A shadow may contain a
-- certificate. Recheck that proof and its axioms in the editor environment.
private def installShadows (snapshot : ModuleData) : CoreM Unit := do
  if snapshot.imports.isEmpty || !snapshot.imports.all (isShadowModule ·.module) then return
  let env ← getEnv
  let mut required : NameSet := {}
  for info in snapshot.constants do
    let .defnInfo goal := info | continue
    if isAssertion goal.value then required := required.insert (goal.name.appendAfter "_proof")
  let defs := shadowDefs snapshot.constants fun name =>
    if env.contains name then none else snapshot.constants.find? (·.name == name)
  for d in defs do
    if required.contains d.name then throwError "cannot restore a proof of {d.name} from the cache"
    checked d

/-- Expose the generated propositions to a standalone Lean language server.
The driver has already installed these definitions during a normal check. -/
elab "some_lang " &"assertions" : command => do
  if hosted.getState (← getEnv) then
    -- Save the inputs before the first theorem. An incomplete proof can
    -- still use the Lean infoview while the compiler rejects the program.
    try cache (← getFileName) (← getEnv)
    catch e => logWarning m!"could not cache MIR bindings for the editor: {e.toMessageData}"
    return
  let module ← current
  liftCoreM <| installShadows module
  let mut programs : NameSet := {}
  for info in module.constants do
    let .defnInfo goal := info | continue
    let prop := goal.value
    unless isAssertion prop do continue
    let some graph := prop.getAppArgs[0]? | continue
    let root := if graph.isAppOf ``Prefix.project then graph.getAppArgs[0]! else graph
    let some program := root.constName? | continue
    unless programs.contains program do
      install program
      programs := programs.insert program
    liftCoreM <| checked info
  if programs.isEmpty then throwError "no assertion goals in the last checked module"

elab_rules : command
  | `(command| some_lang $id:ident function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str entry $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)

end SomeLang.Compiler.Editor
