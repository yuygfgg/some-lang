import Lean.Replay
import SomeLang
import SomeLang.Runtime
import SomeLang.Host.Certificate
import SomeLang.Host.Refinements

/-!
The host owns one Lean frontend state per source file. A top-level
`some_lang` command pauses the frontend. The compiler supplies that binding
and resumes the same parser. No command executes a compiler callback.
-/

namespace SomeLang.Host
open Lean Elab Frontend

structure Binding where
  name : String
  image : Compiler.Capture
  sites : List Nat
  target : Nat

@[export sl_runtime_binding] def runtimeBinding (name : String) (image : Compiler.Capture)
    (sites : List Nat) (body : Nat) : Binding := ⟨name, image, sites, body⟩

-- This key selects a candidate. Only the current goal can accept it.
@[export sl_certificate_key] def certificateKey (bindings : List Binding) : String :=
  toString <| hash <| bindings.map fun b =>
    (b.name, (toExpr b.image.program).hash, b.image.sources.map (·.name), b.sites, b.target)

@[export sl_imports] def imports (source : String) : IO String := do
  let (modules, _, _) ← Elab.parseImports source
  return String.intercalate "\n" (modules.toList.map (·.module.toString))

structure Goal where
  name : Name
  proposition : Expr
  label : Name
  program : Name
  binding : Binding
  site : Nat

private def Goal.target (g : Goal) : Certificate.Target := ⟨g.name, g.label, g.proposition⟩

structure Session where
  input : Parser.InputContext
  initial : Kernel.Environment
  state : Frontend.State
  pending : Option Compiler.Request
  goals : List Goal
  assumptions : List String
  requested : Bool
  inspecting : Bool
  certificate : Option Name

def checkMessages (log : MessageLog) : IO Unit := do
  if log.hasErrors then
    let errors ← log.toList.filterMapM fun m => do
      if m.severity != .error then return none
      return some (← m.toString)
    throw <| IO.userError (String.join errors)

/-- Keep theorem names stable when a source identifier such as `id` is
already a Lean declaration. The MIR and its metadata share one prefix. -/
def assertionProgramName (env : Environment) (symbol : Name) : Name :=
  if env.contains symbol then symbol ++ `program else symbol

-- Every assertion in the file sees one executable image. Preserve each
-- target's conventional name, even when it is a concrete generic instance.
private def bindPrograms (bindings : List Binding) : Command.CommandElabM (List (Name × Binding)) := do
  let mut programs := []
  for b in bindings do
    let name := assertionProgramName (← getEnv) b.name.toName
    Compiler.defineData name b.image.program
    Compiler.defineData (name ++ `sources) b.image.sources
    Compiler.defineData (name ++ `body) b.target
    programs := (name, b) :: programs
  return programs.reverse

private def bindAssertions (programs : List (Name × Binding)) (specs : Assumptions) :
    Command.CommandElabM (List Goal) := do
  let mut goals := []
  for (name, b) in programs do
    let symbol := b.name.toName
    for site in b.sites do
      let (predicate, world) := if specs.descriptions.isEmpty then
          (``Runtime.AssertionHoldsAt, mkConst ``FFI.World.empty)
        else (``Runtime.AssertionHoldsWith, specs.bindings)
      let proposition := mkApp4 (mkConst predicate) (mkConst name) (toExpr b.target) (toExpr site) world
      let goal := Name.str symbol s!"assertion{site}"
      Command.liftCoreM do
        addDecl <| .defnDecl {
          name := goal, levelParams := [], type := mkSort .zero
          value := proposition, hints := .abbrev, safety := .safe
        }
      goals := ⟨Name.str symbol s!"assertion{site}_proof", proposition, goal, name, b, site⟩ :: goals
  if !programs.isEmpty then modifyEnv fun e => FFI.sealedBindings.setState e true
  return goals.reverse

-- Local shadows can use helper theorems. In an older proof without the
-- assertion command, the first assertion theorem closes the preamble.
private def endPreamble (cmd : Syntax) : Bool := Id.run do
  if let `(command| some_lang assertions) := cmd then return true
  if Parser.isTerminalCommand cmd then return true
  unless cmd.isOfKind ``Parser.Command.declaration &&
      cmd[1].isOfKind ``Parser.Command.«theorem» do return false
  let .str _ name := cmd[1][1][0].getId | return false
  return name.startsWith "assertion" && name.endsWith "_proof"

private partial def advance (inspecting : Bool) (preamble := false) : FrontendM (Option Compiler.Request) := do
  updateCmdPos
  let cs ← getCommandState
  let scope := cs.scopes.head!
  let ctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand (← getInputContext) ctx
    (← getParserState) cs.messages
  checkMessages messages
  let request := Compiler.request? scope.currNamespace cmd
  if preamble && (request.isSome || endPreamble cmd) then return none
  setParserState ps
  setMessages messages
  if let some req := request then
    return some req
  if inspecting then
    if cmd.isOfKind ``Parser.Command.exit then
      throw <| IO.userError "cannot inspect declarations beyond #exit"
    if let `(command| some_lang assertions) := cmd then
      -- Remember the editor command without writing a cache during proof list.
      modify fun state => { state with commands := state.commands.push cmd }
      return ← advance inspecting preamble
    -- An arbitrary later command may inspect this proof term. Only
    -- independent template commands and the last command can defer work.
    if !Proof.Inspection.active cs.env && !Parser.isTerminalCommand cmd &&
        (← getInputContext).atEnd ps.pos then
      let env := Proof.Inspection.deferred.setState cs.env (some {})
      setCommandState { cs with env }
  elabCommandAtFrontend cmd
  -- Lean resets the log for each top-level command. Join the command's
  -- subtasks before accepting its result, including discarded examples.
  let done ← getCommandState
  let tree := Language.SnapshotTree.mk { diagnostics := .empty } done.snapshotTasks
  let current := tree.getAll.foldl (fun log s => log ++ s.diagnostics.msgLog) done.messages
  -- Keep an unfinished theorem visible to proof add. A syntax error or
  -- failure to install the declaration still stops inspection.
  if inspecting && current.hasErrors && done.env.constants.map₂.toList.any
      (fun (n, d) => d.isTheorem && !cs.env.contains n) then
    let env := Proof.Inspection.record cs.env done.env current
    setCommandState { done with env, messages, snapshotTasks := #[], codeQualityEntryTasks := #[] }
    return ← advance inspecting preamble
  checkMessages current
  let log := current.toArray.foldl
    (fun log m => if m.isSilent then log else log.add m) messages
  setCommandState { done with messages := log, snapshotTasks := #[], codeQualityEntryTasks := #[] }
  if Parser.isTerminalCommand cmd then return none
  advance inspecting preamble

-- An import that executes initializers must keep its compacted regions
-- alive. Share the toolchain import graph between files. Add each file's
-- dependencies to a fresh branch so it cannot see a sibling's declarations.
private builtin_initialize toolchain : IO.Ref (Option ImportState) ← IO.mkRef none

structure ImportArtifact where
  moduleName : Name
  path : System.FilePath
  automatic : Bool

@[export sl_import_artifact] def importArtifact (moduleName path : String) (automatic : Bool) :
    ImportArtifact :=
  ⟨moduleName.toName, System.FilePath.mk path, automatic⟩

private def importHeader (header : HeaderSyntax) (options : Options) (messages : MessageLog)
    (input : Parser.InputContext) (moduleName : Name) (artifacts : List ImportArtifact)
    (certificate : String) :
    IO (Environment × MessageLog) := do
  unsafe enableInitializersExecution
  -- SDK modules share their root name with the compiler. Select their
  -- checked files explicitly and leave the toolchain search path unchanged.
  let mut arts : NameMap ImportArtifacts := {}
  let mut imports := header.imports
  let base := #[{ module := `Lean : Import }]
  for art in artifacts do
    if !certificate.isEmpty && art.moduleName == certificate.toName then
      if !art.automatic || header.isModule ||
          !(← Certificate.compatible art.path art.moduleName (base ++ imports)) then continue
    arts := arts.insert art.moduleName (.ofArrays #[#[art.path]])
    if art.automatic && !imports.any (·.module == art.moduleName) then
      imports := imports.push { module := art.moduleName }
  if header.isModule then
    return ← processHeaderCore header.startPos imports header.isModule options messages input
      (mainModule := moduleName) (arts := arts) (headerStx? := header)
  let allImports := base ++ imports
  let env ← withImporting do
    let initial ← match ← toolchain.get with
      | some state => pure state
      | none => do
        let (_, state) ← (importModulesCore base).run
        toolchain.set (some state)
        pure state
    let (_, state) ← (importModulesCore imports (arts := arts)).run initial
    finalizeImport state allImports options (leakEnv := false) (loadExts := true)
  let env := env.setMainModule moduleName
  let messages := checkDeprecatedImports env header.imports options input header.startPos
    messages (some header)
  return (env, messages)

private def start (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) (inspecting : Bool) (certificate := "") : IO Session := do
  let input := Parser.mkInputContext source file
  let (header, ps, messages) ← Parser.parseHeader input
  checkMessages messages
  let options := ({} : Options).setBool `Elab.async false
  -- The host serializes frontend sessions. Imported modules use the
  -- toolchain and native implementations that initialized this process.
  let (env, messages) ← importHeader header options messages input modName.toName artifacts certificate
  checkMessages messages
  let env := Compiler.Editor.hosted.setState env true
  let state : Frontend.State :=
    { commandState := Command.mkState env messages options, parserState := ps, cmdPos := ps.pos }
  let action : FrontendM _ := do
    let programs ← runCommandElabM (bindPrograms bindings)
    -- Only compiler data is trusted. Replay the whole preamble as well as
    -- the generated goal labels, each shadow, and each theorem.
    let initial := (← getCommandState).env.toKernelEnv
    let entries := bindings.head?.map (externals ·.image) |>.getD []
    unless entries.isEmpty do discard <| advance inspecting true
    let result ← runCommandElabM do
      try return some (← resolveRefinements entries)
      catch e => logException e; return none
    checkMessages (← getCommandState).messages
    let some specs := result | throw <| IO.userError "cannot resolve foreign specifications"
    let goals ← runCommandElabM (bindAssertions programs specs)
    if inspecting || !certificate.isEmpty then
      let targets := goals.map Goal.target
      let current ← getCommandState
      let fresh := current.env
      if Certificate.template fresh input header ps targets then
        if inspecting then
          -- No other command can inspect the result of an earlier
          -- theorem in this file. Defer expensive searches at all sites.
          let env := Proof.Inspection.deferred.setState fresh (some {})
          setCommandState { current with env }
          return (goals, specs.descriptions, initial, ← advance inspecting, none)
        let name := certificate.toName
        if artifacts.any (fun a => a.automatic && a.moduleName == name) then
          if ← runCommandElabM (Command.liftCoreM <| Certificate.reuse name targets) then
            -- Recreate the editor's bindings from this program, including
            -- the source positions and shadow selection of the current file.
            try Compiler.Editor.cache input.fileName fresh
            catch e => runCommandElabM do
              logWarning m!"could not cache MIR bindings for the editor: {toString e}"
            Certificate.report s!"reused {name}"
            return (goals, specs.descriptions, initial, none, none)
        else
          return (goals, specs.descriptions, initial, ← advance inspecting, some name)
    return (goals, specs.descriptions, initial, ← advance inspecting, none)
  let ((goals, assumptions, initial, pending, candidate), state) ← (action.run ⟨input⟩).run state
  return ⟨input, initial, state, pending, goals, assumptions, pending.isSome, inspecting, candidate⟩

@[export sl_start_file] def startFile (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) (certificate : String) : IO Session :=
  start file source modName bindings artifacts false certificate

@[export sl_start_templates] def startTemplates (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) : IO Session :=
  start file source modName bindings artifacts true

@[export sl_request_file] def requestFile (s : Session) :=
  (s.pending.map (·.file)).getD ""
@[export sl_request_entry] def requestEntry (s : Session) :=
  (s.pending.map (·.entry)).getD ""
@[export sl_request_selector] def requestSelector (s : Session) :=
  (s.pending.map (·.selector)).getD ""

@[export sl_bind_file] def bindFile (s : Session) (data : Compiler.Capture) : IO Session := do
  let some req := s.pending | throw <| IO.userError "unexpected MIR binding"
  let action : FrontendM _ := do
    discard <| runCommandElabM (Compiler.registerProgram req.name data)
    advance s.inspecting
  let (pending, state) ← (action.run ⟨s.input⟩).run s.state
  return { s with state, pending }

private def audit (goals : List Goal) : Command.CommandElabM Unit := Command.liftCoreM do
  let env ← getEnv
  for goal in goals do
    let some info := env.constants.map₂.find? goal.name
      | throwError "missing theorem {goal.name} : {goal.proposition}\nUse `some-lang proof add` on the source or project entry."
    unless info.isTheorem && info.levelParams.isEmpty do
      throwError "expected a theorem {goal.name} : {goal.proposition}"
    let .ok true := Kernel.isDefEq env {} info.type goal.proposition
      | throwError "{goal.name} has type\n  {info.type}\nexpected\n  {goal.proposition}"
  let declarations := env.constants.map₂.toList
  for (name, info) in declarations do
    if info.isTheorem then Audit.checkTheorem name
  for (name, info) in declarations do
    if info.isAxiom then throwError "unexpected axiom {name} in a proof file"
    unless info.isTheorem do
      if info.type.hasSorry || (info.value? true).any Expr.hasSorry then
        throwError "unfinished declaration {name} uses sorry"

-- Replay all new safe declarations with kernel checking enabled. An option
-- in a proof file cannot turn off this second check.
private def verify (s : Session) (declarations : Certificate.Declarations) : IO Environment := do
  let checked := Environment.ofKernelEnv (← s.initial.replay declarations)
  let start := { s.state with commandState := { s.state.commandState with env := checked } }
  let check := runCommandElabM do
    try audit s.goals catch e => logException e
  let (_, verified) ← (check.run ⟨s.input⟩).run start
  checkMessages verified.commandState.messages
  return checked

private def verifyFile (s : Session) (path : String) : IO Unit := do
  let env := s.state.commandState.env
  let declarations := Std.HashMap.ofList <| env.constants.map₂.toList.filter fun (name, _) =>
    (s.initial.find? name).isNone
  let batch := do
    guard (!path.isEmpty)
    let name ← s.certificate
    Certificate.prepare? env name (s.goals.map Goal.target) declarations
  if let some b := batch then
    -- A failure to close the graph must not change the result of a
    -- normal proof check. Failed writes need no second verification.
    let checked ← try some <$> verify s b.replay catch _ => pure none
    if let some checked := checked then
      try b.publish checked path
      catch e => Certificate.report s!"could not save the certificate: {e}"
      return
  discard <| verify s declarations

@[export sl_finish_file] def finishFile (s : Session) (output certificateOutput : String) :
    IO String := do
  if s.inspecting then throw <| IO.userError "cannot verify a template inspection"
  if s.pending.isSome then throw <| IO.userError "unresolved MIR binding"
  let cs := s.state.commandState
  checkMessages cs.messages
  -- Automatic call proofs must not install foreign assumptions, even
  -- through an indirect import. Check the loaded registry before caching.
  if Compiler.Editor.isAutoModule cs.env.mainModule then
    if let spec :: _ := FFI.refinements.getState cs.env then
      throw <| IO.userError s!"automatic proof {cs.env.mainModule} includes a foreign refinement \
        for '{spec.selector}' from {spec.source}"
  -- Lean discards an anonymous example after elaboration. Its warning
  -- remains in the command log even though it has no stored declaration.
  let unfinished := cs.messages.toList.find? fun msg => msg.data.hasTag (· == `hasSorry)
  verifyFile s (if output.isEmpty && unfinished.isNone then certificateOutput else "")
  if let some msg := unfinished then
    throw <| IO.userError (← msg.toString)
  if !output.isEmpty then
    writeModule cs.env output
  else if s.requested then
    try Compiler.Editor.cache s.input.fileName cs.env
    catch e => return s!"could not cache the checked module for the editor: {e}\n"
  return String.join (← cs.messages.toList.mapM (·.toString))

end SomeLang.Host
