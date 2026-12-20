import Lean.Replay
import SomeLang
import SomeLang.Runtime

/-!
The host owns one Lean frontend state per source file. A top-level
`some_lang` command pauses the frontend. The compiler supplies that binding
and resumes the same parser. No command executes a compiler callback.
-/

namespace SomeLang.Host
open Lean Elab Frontend

structure Binding where
  name : String
  image : Compiler.Image
  sites : List Nat
  target : Option Nat

@[export sl_proof_binding] def binding (name : String) (image : Compiler.Image) (sites : List Nat) :
    Binding := ⟨name, image, sites, none⟩

@[export sl_runtime_binding] def runtimeBinding (name : String) (image : Compiler.Image)
    (sites : List Nat) (body : Nat) : Binding := ⟨name, image, sites, some body⟩

-- The sequential input convention installs owned values and independent
-- referents. Use the actual caller for nested borrows and resource handles.
private def independent : Ty → Bool
  | .int _ | .float _ | .unit | .bool => true
  | .array t | .boxed t => independent t
  | _ => false

@[export sl_independent] def isIndependent (image : Compiler.Image) : Bool := Id.run do
  let .ok data := image.sequential | return false
  let some b := data.program.bodies[data.program.entry]? | return false
  return b.locals.all fun l => match l.role with
    | .vacantParameter _ => false
    | .parameter => match l.ty with
      | .shared t | .exclusive t | .sharedSlice t | .exclusiveSlice t => independent t
      | t => independent t
    | _ => true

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

structure Session where
  input : Parser.InputContext
  initial : Kernel.Environment
  state : Frontend.State
  pending : Option Compiler.Request
  goals : List Goal
  requested : Bool
  inspecting : Bool

private def checkMessages (log : MessageLog) : IO Unit := do
  if log.hasErrors then
    let errors ← log.toList.filterMapM fun m => do
      if m.severity != .error then return none
      return some (← m.toString)
    throw <| IO.userError (String.join errors)

private def register (name : Name) (image : Compiler.Image) : Command.CommandElabM Name := do
  if let .ok data := image.sequential then
    Compiler.registerProgram name data
    return ``Proof.AssertionHolds
  Compiler.defineData name image.program
  Compiler.defineData (name ++ `sources) image.sources
  return ``Runtime.AssertionHolds

/-- Keep theorem names stable when a source identifier such as `id` is
already a Lean declaration. The MIR and its metadata share one prefix. -/
def assertionProgramName (env : Environment) (symbol : Name) : Name :=
  if env.contains symbol then symbol ++ `program else symbol

private def bindAssertions (bindings : List Binding) : Command.CommandElabM (List Goal) := do
  let mut goals := []
  for b in bindings do
    let symbol := b.name.toName
    let name := assertionProgramName (← getEnv) symbol
    let predicate ← match b.target with
      | none => do pure (mkApp (mkConst (← register name b.image)) (mkConst name))
      | some body => do
        Compiler.defineData name b.image.program
        Compiler.defineData (name ++ `sources) b.image.sources
        Compiler.defineData (name ++ `body) body
        pure (mkApp2 (mkConst ``Runtime.AssertionHoldsAt) (mkConst name) (toExpr body))
    for site in b.sites do
      let proposition := mkApp predicate (toExpr site)
      let goal := Name.str symbol s!"assertion{site}"
      Command.liftCoreM do
        addDecl <| .defnDecl {
          name := goal, levelParams := [], type := mkSort .zero
          value := proposition, hints := .abbrev, safety := .safe
        }
      goals := ⟨Name.str symbol s!"assertion{site}_proof", proposition, goal, name, b, site⟩ :: goals
  return goals.reverse

private partial def advance (inspecting : Bool) : FrontendM (Option Compiler.Request) := do
  updateCmdPos
  let cs ← getCommandState
  let scope := cs.scopes.head!
  let ctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand (← getInputContext) ctx
    (← getParserState) cs.messages
  checkMessages messages
  setParserState ps
  setMessages messages
  if let some req := Compiler.request? scope.currNamespace cmd then
    return some req
  if inspecting then
    if cmd.isOfKind ``Parser.Command.exit then
      throw <| IO.userError "cannot inspect declarations beyond #exit"
    if let `(command| some_lang assertions) := cmd then
      -- Remember the editor command without writing a cache during proof list.
      modify fun state => { state with commands := state.commands.push cmd }
      return ← advance inspecting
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
    setCommandState { done with messages, snapshotTasks := #[], codeQualityEntryTasks := #[] }
    return ← advance inspecting
  checkMessages current
  let log := current.toArray.foldl
    (fun log m => if m.isSilent then log else log.add m) messages
  setCommandState { done with messages := log, snapshotTasks := #[], codeQualityEntryTasks := #[] }
  if Parser.isTerminalCommand cmd then return none
  advance inspecting

-- An import that executes initializers must keep its compacted regions
-- alive. Share the toolchain import graph between files. Add each file's
-- dependencies to a fresh branch so it cannot see a sibling's declarations.
private builtin_initialize toolchain : IO.Ref (Option ImportState) ← IO.mkRef none

@[export sl_import_artifact] def importArtifact (moduleName path : String) := (moduleName, path)

private def importHeader (header : HeaderSyntax) (options : Options) (messages : MessageLog)
    (input : Parser.InputContext) (moduleName : Name) (artifacts : List (String × String)) :
    IO (Environment × MessageLog) := do
  unsafe enableInitializersExecution
  -- SDK modules share their root name with the compiler. Select their
  -- checked files explicitly and leave the toolchain search path unchanged.
  let mut arts : NameMap ImportArtifacts := {}
  for (name, path) in artifacts do
    arts := arts.insert name.toName (.ofArrays #[#[System.FilePath.mk path]])
  if header.isModule then
    return ← processHeaderCore header.startPos header.imports header.isModule options messages input
      (mainModule := moduleName) (arts := arts) (headerStx? := header)
  let base := #[{ module := `Lean : Import }]
  let imports := base ++ header.imports
  let env ← withImporting do
    let initial ← match ← toolchain.get with
      | some state => pure state
      | none => do
        let (_, state) ← (importModulesCore base).run
        toolchain.set (some state)
        pure state
    let (_, state) ← (importModulesCore header.imports (arts := arts)).run initial
    finalizeImport state imports options (leakEnv := false) (loadExts := true)
  let env := env.setMainModule moduleName
  let messages := checkDeprecatedImports env header.imports options input header.startPos
    messages (some header)
  return (env, messages)

private def start (file source modName : String) (bindings : List Binding)
    (artifacts : List (String × String)) (inspecting : Bool) : IO Session := do
  let input := Parser.mkInputContext source file
  let (header, ps, messages) ← Parser.parseHeader input
  checkMessages messages
  let options := ({} : Options).setBool `Elab.async false
  -- The host serializes frontend sessions. Imported modules use the
  -- toolchain and native implementations that initialized this process.
  let (env, messages) ← importHeader header options messages input modName.toName artifacts
  checkMessages messages
  let env := Compiler.Editor.hosted.setState env true
  let state : Frontend.State :=
    { commandState := Command.mkState env messages options, parserState := ps, cmdPos := ps.pos }
  let action : FrontendM _ := do
    let goals ← runCommandElabM (bindAssertions bindings)
    -- Keep the exact declarations installed by the driver. Replay the
    -- user's code against these declarations after elaboration.
    let initial := (← getCommandState).env.toKernelEnv
    return (goals, initial, ← advance inspecting)
  let ((goals, initial, pending), state) ← (action.run ⟨input⟩).run state
  return ⟨input, initial, state, pending, goals, pending.isSome, inspecting⟩

@[export sl_start_file] def startFile (file source modName : String) (bindings : List Binding)
    (artifacts : List (String × String)) : IO Session :=
  start file source modName bindings artifacts false

@[export sl_start_templates] def startTemplates (file source modName : String) (bindings : List Binding)
    (artifacts : List (String × String)) : IO Session :=
  start file source modName bindings artifacts true

@[export sl_request_file] def requestFile (s : Session) :=
  (s.pending.map (·.file)).getD ""
@[export sl_request_entry] def requestEntry (s : Session) :=
  (s.pending.map (·.entry)).getD ""
@[export sl_request_selector] def requestSelector (s : Session) :=
  (s.pending.map (·.selector)).getD ""

@[export sl_bind_file] def bindFile (s : Session) (data : Compiler.Image) : IO Session := do
  let some req := s.pending | throw <| IO.userError "unexpected MIR binding"
  let action : FrontendM _ := do
    discard <| runCommandElabM (register req.name data)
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

@[export sl_finish_file] def finishFile (s : Session) (output : String) : IO String := do
  if s.inspecting then throw <| IO.userError "cannot verify a template inspection"
  if s.pending.isSome then throw <| IO.userError "unresolved MIR binding"
  let cs := s.state.commandState
  checkMessages cs.messages
  -- Replay all new safe declarations with kernel checking enabled. An option
  -- in a proof file cannot turn off this second check.
  let declarations := Std.HashMap.ofList <| cs.env.constants.map₂.toList.filter fun (name, _) =>
    (s.initial.find? name).isNone
  let checked := Environment.ofKernelEnv (← s.initial.replay declarations)
  let start := { s.state with commandState := { cs with env := checked } }
  let check := runCommandElabM do
    try audit s.goals catch e => logException e
  let (_, verified) ← (check.run ⟨s.input⟩).run start
  checkMessages verified.commandState.messages
  -- Lean discards an anonymous example after elaboration. Its warning
  -- remains in the command log even though it has no stored declaration.
  if let some msg := cs.messages.toList.find? fun msg =>
      msg.data.hasTag (· == `hasSorry) then
    throw <| IO.userError (← msg.toString)
  if !output.isEmpty then
    writeModule cs.env output
  else if s.requested then
    try Compiler.Editor.cache s.input.fileName cs.env
    catch e => return s!"could not cache the checked module for the editor: {e}\n"
  return String.join (← cs.messages.toList.mapM (·.toString))

end SomeLang.Host
