import SomeLang.Compiler.API
import SomeLang.Compiler.Image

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

-- Publish a Lean object outside the import path. The next compiler check
-- always creates its own program definitions, even when this file exists.
def cache (file : System.FilePath) (env : Environment) : IO Unit := do
  let obj := objectPath file
  let pending := obj.withExtension s!"{← IO.Process.getPID}.olean"
  IO.FS.createDirAll (obj.parent.getD ".")
  writeModule env pending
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

private def install (name : Name) : CommandElabM Unit := do
  let module ← current
  let some (.defnInfo root) := module.constants.find? (·.name == name)
    | throwError "no MIR binding for {name} in the last checked module"
  unless root.type.isConstOf ``Program || root.type.isConstOf ``Runtime.Program do
    throwError "{name} is not a compiled MIR program"
  for info in module.constants do
    let .defnInfo d := info | continue
    unless name.isPrefixOf d.name do continue
    -- A binding contains only the program, the source map and numeric
    -- aliases. Kernel checking runs again in the editor's environment.
    unless d.name == name || d.name == name ++ `sources || d.type.isConstOf ``Nat do continue
    liftCoreM do
      if d.name == `main then addDecl (.defnDecl d) else addAndCompile (.defnDecl d)
      enableRealizationsForConst d.name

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
  let mut programs : NameSet := {}
  for info in module.constants do
    let .defnInfo goal := info | continue
    let prop := goal.value
    unless prop.isAppOf `SomeLang.Proof.AssertionHolds ||
        prop.isAppOf `SomeLang.Runtime.AssertionHoldsAt do continue
    let some program := prop.getAppArgs[0]?.bind (·.constName?) | continue
    unless programs.contains program do
      install program
      programs := programs.insert program
    liftCoreM <| addDecl (.defnDecl goal)
  if programs.isEmpty then throwError "no assertion goals in the last checked module"

elab_rules : command
  | `(command| some_lang $id:ident function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str entry $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)

end SomeLang.Compiler.Editor
