import Lean.Replay
import SomeLang
import SomeLang.Runtime
import SomeLang.Host.Certificate
import SomeLang.Host.Laws
import SomeLang.Host.Refinements

/-!
The host owns one Lean frontend state per source file. A top-level
`some_lang` command pauses the frontend. The compiler supplies that binding
and resumes the same parser. No command executes a compiler callback.
-/

namespace SomeLang.Host
open Lean Elab Frontend

inductive SiteKind where
  | assertion | requirement | reach | law
  deriving BEq, Hashable

structure Site where
  body : Nat
  id : Nat
  kind : SiteKind
  marker : String := ""
  givens : List LawApp := []
  atoms : List LawApp := []
  deriving Hashable, BEq

@[export sl_require_site] def requireSite (body id : Nat) : Site := {body, id, kind := .requirement}
@[export sl_marker_goal] def markerGoal (body id : Nat) (marker : String) (reach : Bool) : Site :=
  {body, id, marker, kind := if reach then .reach else .assertion}
@[export sl_site_laws] def siteLaws (s : Site) (givens : List LawApp) : Site := {s with givens}
@[export sl_law_site] def lawSite (name : String) (atoms : List LawApp) : Site :=
  {body := 0, id := 0, kind := .law, marker := name, atoms}

structure Binding where
  name : String
  image : Compiler.Capture
  sites : List Site
  target : Nat
  independent : Bool
  family : Option Proof.Family := none
  callbacks : List (Nat × Nat) := []
  /-- Display names only. The captured program already selects the implementations. -/
  fixed : String := ""
  deriving BEq

-- Different marker assignments can select exactly the same code. Compare
-- every field of the obligation except the generated branch name.
@[export sl_same_obligation] def sameObligation (a b : Binding) : Bool :=
  a == {b with name := a.name}

@[export sl_runtime_binding] def runtimeBinding (name : String) (image : Compiler.Capture)
    (sites : List Site) (body : Nat) (independent : Bool) : Binding :=
  { name, image, sites, target := body, independent }

@[export sl_family_binding] def familyBinding (b : Binding) (f : Proof.Family) : Binding :=
  {b with family := some f}

@[export sl_fixed_parameters] def fixedParameters (b : Binding) (fixed : String) : Binding :=
  {b with fixed}

@[export sl_select_callback] def selectCallback (b : Binding) (parameter tag : Nat) : Binding :=
  { b with callbacks := (parameter, tag) :: b.callbacks }

def Binding.tags (b : Binding) : Runtime.Selection.Tags :=
  (Runtime.Assertion.parameterTypes b.image.program).mapIdx fun i _ => b.callbacks.lookup i

-- This key selects a candidate. Only the current goal can accept it.
@[export sl_certificate_key] def certificateKey (bindings : List Binding) : String :=
  toString <| hash <| bindings.map fun b =>
    (b.name, (toExpr b.image.program).hash, b.image.sources.map (·.name), b.sites, b.target,
      b.independent, b.family, b.callbacks, b.image.sources[b.target]?.map (·.bindings))

@[export sl_imports] def imports (source : String) : IO String := do
  let (modules, _, _) ← Elab.parseImports source
  return String.intercalate "\n" (modules.toList.map (·.module.toString))

structure Goal where
  name : Name
  proposition : Expr
  label : Name
  program : Name
  binding : Binding
  site : Site
  assumptions : List String
  aliases : Array Name

private def Goal.target (g : Goal) : Certificate.Target :=
  ⟨g.name, g.label, g.proposition, g.aliases⟩

-- The source locations stay in the driver. Keep the failed goal's index
-- across a frontend exception, including one after a MIR binding request.
abbrev FailureSite := IO.Ref (Option Nat)

@[export sl_failure_site] def failureSite : IO FailureSite := IO.mkRef none
@[export sl_failed_goal] def failedGoal (site : FailureSite) : IO Nat := do
  return ((← site.get).map Nat.succ).getD 0
@[export sl_goal_index] def goalIndex (n : Nat) := n.toUSize

structure Session where
  input : Parser.InputContext
  initial : Kernel.Environment
  state : Frontend.State
  pending : Option Compiler.Request
  goals : List Goal
  failure : FailureSite
  assumptions : List String
  requested : Bool
  inspecting : Bool
  certificate : Option Name
  aliases : NameMap Certificate.Alias := {}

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

-- Reject an input shape for which Assertion.Independent has no constructor.
-- The theorem still has to establish independence and successful installation.
private partial def independentType (p : Runtime.Program) (path : List Nat) : Ty → Bool
  | .int _ | .float _ | .bool | .unit => true
  | .array t | .boxed t | .shared t | .exclusive t | .sharedSlice t | .exclusiveSlice t =>
    independentType p path t
  | .aggregate id =>
    !path.contains id && (p.resources.lookup id).isNone &&
      p.layouts[id]?.any fun layout => layout.fieldTypes.all (independentType p (id :: path))
  | .never | .buffer _ => false

private def checkIndependentInputs (b : Binding) : IO Unit := do
  let p := b.image.program
  unless b.callbacks.isEmpty do
    unless b.independent && b.sites.all (·.kind != .law) do
      throw <| IO.userError s!"callback selection requires an independent function in {b.name}"
    let mut seen := #[]
    for (i, tag) in b.callbacks do
      if seen.contains i then throw <| IO.userError s!"duplicate selection for parameter {i} of {b.name}"
      seen := seen.push i
      let some (.aggregate id) := (Runtime.Assertion.parameterTypes p)[i]?
        | throw <| IO.userError s!"invalid callable parameter {i} of {b.name}"
      let some (.callable envs) := p.layouts[id]?
        | throw <| IO.userError s!"expected a callable parameter at {i} of {b.name}"
      unless tag < envs.length do throw <| IO.userError s!"unknown callable for parameter {i} of {b.name}"
  unless b.independent && b.sites.any (·.kind != .law) do return
  unless b.target == p.entry do throw <| IO.userError s!"invalid independent entry {b.name}"
  -- The template represents type parameters by empty plain layouts. Check
  -- its fixed inputs here. Family.Instance checks all substituted inputs too.
  for ty in Runtime.Assertion.parameterTypes p do
    unless independentType p [] ty do
      let name := (b.image.sources[p.entry]?.map (·.name)).getD b.name
      throw <| IO.userError s!"cannot construct independent input '{b.image.typeName ty}' for '{name}'. \
        Construct the value inside a wrapper function."

-- Derive names from the actual parameter slots. Disambiguate callbacks
-- sharing a layout by the same tag selection used by the proposition.
private def Binding.callbackAliases (b : Binding) (family : Proof.Family) (root : Name)
    (names : NameMap (Option Nat)) : NameMap (Option Nat) := Id.run do
  let some caller := b.image.program.bodies[b.target]? | return names
  let some source := b.image.sources[b.target]? | return names
  let params := caller.locals.zipIdx.filter (·.1.role.isParameter)
  let mut result := names
  for ((decl, slot), i) in params.zipIdx do
    let .aggregate layout := decl.ty | continue
    let some param := source.localName? slot | continue
    let [(_, tag, body)] := family.captures.filter fun (id, tag, _) =>
      layout == id && (b.callbacks.lookup i).all (· == tag) | continue
    let name := Name.str (root ++ `callbacks) param
    result := result.insert (name ++ `body) (some body)
    result := result.insert (name ++ `layout) (some layout)
    result := result.insert (name ++ `tag) (some tag)
  return result

-- Metadata names are definitions of compiler data. They do not add any
-- hypotheses to the proposition. Record the installed names for certificates.
private def Binding.defineAliases (b : Binding) (root : Name) : Command.CommandElabM (Array Name) := do
  let mut aliases := #[]
  let mut indices := if b.family.isSome || b.sites.any (fun s => !s.givens.isEmpty || s.kind == .law)
    then Compiler.functionAliases root b.image else {}
  indices := indices.insert (root ++ `body) (some b.target)
  for site in b.sites do
    -- A called function can use the same marker name as the root.
    if site.kind != .law && site.body == b.target && !site.marker.isEmpty then
      indices := indices.insert (Name.str (root ++ `sites) site.marker) (some site.id)
  if let some f := b.family then
    Compiler.defineData (root ++ `family) f
    aliases := aliases.push (root ++ `family)
    indices := b.callbackAliases f root indices
  for (key, value) in indices do
    let some n := value | continue
    Compiler.defineData key n
    aliases := aliases.push key
  return aliases

-- The program value includes its entry. Never substitute a caller's
-- image for a function selected as an independent root.
private def bindPrograms (bindings : List Binding) :
    Command.CommandElabM (List (Name × Binding × Array Name)) := do
  let mut programs := []
  for b in bindings do
    let name := assertionProgramName (← getEnv) b.name.toName
    Compiler.defineData name b.image.program
    Compiler.defineData (name ++ `sources) b.image.sources
    programs := (name, b, ← b.defineAliases name) :: programs
  return programs.reverse

-- All executable goals share a graph. Each independent root has its own
-- graph, even when its function is also reachable from the executable.
def Binding.root (b : Binding) : String :=
  if b.independent then b.name else ""

def Binding.guards (b : Binding) : Option (List Nat) :=
  if b.independent then
    some <| b.sites.filterMap fun s =>
      if s.body == b.target && s.kind == .requirement then some s.id else none
  else none

def Site.selectedKind (s : Site) (b : Binding) : Runtime.Selection.Kind :=
  match s.kind with
  | .reach => .reach (b.guards.getD [])
  | .requirement => if s.body == b.target then .requirement else .assertion
  | _ => .assertion

private def Site.label (s : Site) (b : Binding) : Name :=
  let scope := if s.body == b.target then b.name.toName
    else Name.str b.name.toName s!"call{s.body}"
  Name.str scope <| match s.kind with
    | .assertion => s!"assertion_{s.marker}"
    | .requirement => s!"requires{s.id}"
    | .reach => s!"reach_{s.marker}"
    | .law => s.marker

private def Site.theoremName (s : Site) (b : Binding) : Name :=
  (s.label b).appendAfter "_proof"

@[export sl_first_goal] def firstGoal (b : Binding) : String :=
  match b.sites with
  | site :: _ => toString (site.theoremName b)
  | [] => ""

private def Site.proposition (s : Site) (name : Name) (b : Binding) (specs : Assumptions) :
    MetaM Expr :=
  lawStatement (mkConst name) specs.bindings b.image.program.bodies.length b.family s.givens fun ctx => do
  let args := #[ctx.program, toExpr s.body, toExpr s.id]
  let make := fun plain foreign args =>
    -- A quantified implementation can call external code even if none
    -- of the concrete blocks in the template has an external instruction.
    if specs.descriptions.isEmpty && b.family.isNone then
      mkApp (mkAppN (mkConst plain) args) (mkConst ``FFI.World.empty)
    else mkApp (mkAppN (mkConst foreign) args) specs.bindings
  unless b.callbacks.isEmpty do
    return make ``Runtime.SelectedHoldsAt ``Runtime.SelectedHoldsWith
      (args.push (toExpr b.tags) |>.push (toExpr (s.selectedKind b)))
  match s.kind with
  | .law => lawConclusion s.atoms ctx
  | .reach => return make ``Runtime.ReachHoldsAt ``Runtime.ReachHoldsWith (args.push (toExpr b.guards))
  | .requirement | .assertion =>
    return if s.kind == .requirement && b.independent && s.body == b.target then
      make ``Runtime.RequireHoldsAt ``Runtime.RequireHoldsWith args
    else make ``Runtime.AssertionHoldsAt ``Runtime.AssertionHoldsWith args

private def bindAssertions (programs : List (Name × Binding × Array Name))
    (specs : List (String × Assumptions)) :
    Command.CommandElabM (List Goal) := do
  let mut goals := []
  for (name, b, aliases) in programs do
    let some selected := specs.lookup b.root | throwError "missing proof environment for {name}"
    for site in b.sites do
      let proposition ← Command.liftTermElabM <| site.proposition name b selected
      let label := site.label b
      Command.liftCoreM do
        addDecl <| .defnDecl {
          name := label, levelParams := [], type := mkSort .zero
          value := proposition, hints := .abbrev, safety := .safe
        }
      goals := ⟨site.theoremName b, proposition, label, name, b, site,
        selected.descriptions, aliases⟩ :: goals
  if !programs.isEmpty then modifyEnv fun e => FFI.sealedBindings.setState e true
  return goals.reverse

-- Local shadows can use helper theorems. Only the binding command or an
-- actual goal declaration closes the preamble before the end of the file.
def assertionCommand : Syntax → Bool
  | `(command| some_lang assertions) | `(command| some_lang assertions cached) => true
  | _ => false

private def endPreamble (targets : NameSet) (ns : Name) (cmd : Syntax) : Bool := Id.run do
  if assertionCommand cmd then return true
  if Parser.isTerminalCommand cmd then return true
  let cmd := match cmd with
    | `(command| set_option maxHeartbeats $_:num in $decl:command) => decl.raw
    | _ => cmd
  unless cmd.isOfKind ``Parser.Command.declaration &&
      cmd[1].isOfKind ``Parser.Command.«theorem» do return false
  return targets.contains (ns ++ cmd[1][1][0].getId)

private partial def advance (failure : FailureSite) (inspecting : Bool) (preamble : Option NameSet := none)
    (goals : List Goal := [])
    (aliases : NameMap Certificate.Alias := {}) : FrontendM (Option Compiler.Request) := do
  updateCmdPos
  let cs ← getCommandState
  let scope := cs.scopes.head!
  let ctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand (← getInputContext) ctx
    (← getParserState) cs.messages
  checkMessages messages
  let request := Compiler.request? scope.currNamespace cmd
  if let some targets := preamble then
    if request.isSome || endPreamble targets scope.currNamespace cmd then return none
  setParserState ps
  setMessages messages
  if let some req := request then
    return some req
  if scope.currNamespace.isAnonymous then
    if let some alias := Certificate.alias? aliases cmd then
      runCommandElabM (Command.liftCoreM <| Certificate.install alias)
      return ← advance failure inspecting preamble goals aliases
  if inspecting then
    if cmd.isOfKind ``Parser.Command.exit then
      throw <| IO.userError "cannot inspect declarations beyond #exit"
    if assertionCommand cmd then
      -- Remember the editor command without writing a cache during proof list.
      modify fun state => { state with commands := state.commands.push cmd }
      return ← advance failure inspecting preamble goals aliases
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
    return ← advance failure inspecting preamble goals aliases
  if current.hasErrors then
    -- An elaboration error can leave a theorem with an incomplete proof.
    -- Find it by its Lean name. The file can declare theorems in any order.
    failure.set <| goals.findIdx? fun g => !cs.env.contains g.name && done.env.contains g.name
  checkMessages current
  let log := current.toArray.foldl
    (fun log m => if m.isSilent then log else log.add m) messages
  setCommandState { done with messages := log, snapshotTasks := #[], codeQualityEntryTasks := #[] }
  if Parser.isTerminalCommand cmd then return none
  advance failure inspecting preamble goals aliases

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

/-- Read only the declarations exported by the requested modules. The
artifact list includes paths to transitive dependencies, which may not
contribute additional public names or unrequested FFI refinements. -/
@[export sl_law_exports] def lawExports (modules : List String) (artifacts : List ImportArtifact) :
    IO String := do
  let input := Parser.mkInputContext "" "<law imports>"
  let (header, _, messages) ← Parser.parseHeader input
  let files := artifacts.map fun a => {a with automatic := modules.contains a.moduleName.toString}
  let (env, log) ← importHeader header {} messages input `SomeLangLawImport files ""
  checkMessages log
  if let spec :: _ := FFI.refinements.getState env then
    throw <| IO.userError s!"law import includes a foreign refinement for '{spec.selector}' from {spec.source}"
  IO.ofExcept <| lawMetadata env modules

private def start (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) (failure : FailureSite) (inspecting : Bool) (certificate := "") : IO Session := do
  bindings.forM checkIndependentInputs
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
    let roots := (bindings.eraseDupsBy (·.root == ·.root)).map fun b => (b.root, externals b.image)
    let entries := roots.flatMap Prod.snd
    unless entries.isEmpty do
      let mut targets : NameSet := {}
      for b in bindings do
        for site in b.sites do targets := targets.insert (site.theoremName b)
      discard <| advance failure inspecting (some targets)
    let result ← runCommandElabM do
      try
        return some (← roots.mapM fun (name, calls) => do
          return (name, ← resolveRefinements calls (scope := some entries)))
      catch e => logException e; return none
    checkMessages (← getCommandState).messages
    let some specs := result | throw <| IO.userError "cannot resolve foreign specifications"
    let goals ← runCommandElabM (bindAssertions programs specs)
    let assumptions := (specs.flatMap fun (_, s) => s.descriptions).eraseDups
    let targets := goals.map Goal.target
    let current ← getCommandState
    let fresh := current.env
    let plain := (inspecting || !certificate.isEmpty) &&
      Certificate.template fresh input header ps targets
    if inspecting && plain then
      -- A template has no other commands that inspect a proof.
      let env := Proof.Inspection.deferred.setState fresh (some {})
      setCommandState { current with env }
    let mixed := !certificate.isEmpty && !plain && !targets.isEmpty && Id.run do
      let (cmd, _, _) := Parser.parseCommand input { env := fresh, options := {} } ps {}
      return cmd matches `(command| some_lang assertions cached)
    let mut aliases := {}
    let mut candidate := none
    if !certificate.isEmpty && (plain || mixed) then
      let name := certificate.toName
      if artifacts.any (fun a => a.automatic && a.moduleName == name) then
        if let some checked := Certificate.aliases? fresh name targets then
          Certificate.report s!"reused {name}"
          if plain then
            runCommandElabM <| Command.liftCoreM do
              for t in targets do
                if let some decl := checked.find? t.name then Certificate.install decl
            unless inspecting do
              try Compiler.Editor.cache input.fileName fresh
              catch e => runCommandElabM do
                logWarning m!"could not cache MIR bindings for the editor: {e}"
            return (goals, assumptions, initial, none, none, {})
          aliases := checked
      else candidate := some name
    let pending ← advance failure inspecting (goals := goals) (aliases := aliases)
    return (goals, assumptions, initial, pending, candidate, aliases)
  let ((goals, assumptions, initial, pending, candidate, aliases), state) ← (action.run ⟨input⟩).run state
  return ⟨input, initial, state, pending, goals, failure, assumptions, pending.isSome, inspecting, candidate, aliases⟩

@[export sl_start_file] def startFile (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) (certificate : String) (failure : FailureSite) : IO Session :=
  start file source modName bindings artifacts failure false certificate

@[export sl_start_templates] def startTemplates (file source modName : String) (bindings : List Binding)
    (artifacts : List ImportArtifact) (certificate : String) : IO Session := do
  start file source modName bindings artifacts (← failureSite) true certificate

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
    advance s.failure s.inspecting (goals := s.goals) (aliases := s.aliases)
  let (pending, state) ← (action.run ⟨s.input⟩).run s.state
  return { s with state, pending }

private def audit (s : Session) : Command.CommandElabM Unit := Command.liftCoreM do
  let env ← getEnv
  for goal in s.goals, i in [:s.goals.length] do
    s.failure.set (some i)
    let some info := env.constants.map₂.find? goal.name
      | throwError "missing theorem {goal.name} : {goal.proposition}\nUse `some-lang proof add` on the source or project entry."
    unless info.isTheorem && info.levelParams.isEmpty do
      throwError "expected a theorem {goal.name} : {goal.proposition}"
    let .ok true := Kernel.isDefEq env {} info.type goal.proposition
      | throwError "{goal.name} has type\n  {info.type}\nexpected\n  {goal.proposition}"
  s.failure.set none
  let declarations := env.constants.map₂.toList
  let compiled := some s.state.commandState.env
  for (name, info) in declarations do
    if info.isTheorem then
      try Audit.checkTheorem name compiled
      catch e =>
        s.failure.set (s.goals.findIdx? (·.name == name))
        throw e
  for (name, info) in declarations do
    if info.isAxiom then
      unless ← Audit.checkNativeDecision name compiled do
        throwError "unexpected axiom {name} in a proof file"
    unless info.isTheorem do
      if info.type.hasSorry || (info.value? true).any Expr.hasSorry then
        throwError "unfinished declaration {name} uses sorry"

-- Replay all new safe declarations with kernel checking enabled. An option
-- in a proof file cannot turn off this second check.
private def verify (s : Session) (declarations : Certificate.Declarations) : IO Environment := do
  let checked := Environment.ofKernelEnv (← s.initial.replay declarations)
  let start := { s.state with commandState := { s.state.commandState with env := checked } }
  let check := runCommandElabM do
    try audit s catch e => logException e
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
