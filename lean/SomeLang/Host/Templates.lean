import SomeLang.Host.Frontend

/-! Render the declarations installed by the proof frontend. Inspection
checks declaration presence only. Only finishFile can certify a proof. -/

namespace SomeLang.Host
open Lean Elab

private def comment (text : String) : String :=
  String.intercalate "\n" (((text.replace "\r" "").splitOn "\n").map ("-- " ++ ·))

private def context (goal : Goal) : List String := Id.run do
  let image := goal.binding.image
  let entry := image.program.entry
  let target := goal.binding.target
  let some body := image.program.bodies[target]? | return []
  let some info := image.sources[target]? | return []
  let signature := Compiler.Capture.signature image.layoutInfo body.locals body.returnLocal info
  let caller := (image.sources[entry]?.map (·.name)).getD "main"
  let predicate := if goal.proposition.isAppOf ``Runtime.AssertionHoldsWith then
      "Runtime.AssertionHoldsWith" else "Runtime.AssertionHoldsAt"
  return [signature, s!"Cover all legal schedules from {caller}.",
    s!"Prove {predicate} {goal.program} {goal.program}.body {goal.site}"]

private def status (env : Environment) (goal : Goal) : String :=
  match env.constants.map₂.find? goal.name with
  | none => "missing"
  | some info =>
    if !info.isTheorem || !info.levelParams.isEmpty ||
        !(Kernel.isDefEq env {} info.type goal.proposition matches .ok true) then "conflict"
    else if (Proof.Inspection.deferred.getState env).any (·.contains goal.name) then "deferred"
    else if (info.value? true).any Expr.hasSorry then "unfinished"
    else "declared"

structure Templates where
  text : String
  notices : String

@[export sl_template_text] def templateText (t : Templates) := t.text
@[export sl_template_notices] def templateNotices (t : Templates) := t.notices
@[export sl_source_note] def sourceNote (location source : String) := (location, source)

-- Source positions and comments are advisory. Only the Lean environment
-- determines whether a declaration already exists.
private def review (source header origin : String) : Option String := Id.run do
  let [before, _] := source.splitOn ("\n" ++ header) | return none
  let lines := (before.splitOn "\n").reverse.takeWhile (·.startsWith "-- ")
  let block := String.intercalate "\n" ("" :: lines.reverse)
  if lines.any (·.startsWith "-- Prove AssertionHolds ") ||
      lines.contains "-- Cover all admissible inputs to this function." then
    return some "The assertion now covers executions from the program entry."
  if lines.any (·.startsWith "-- Prove ") && !block.contains ("\n" ++ origin ++ "\n") then
    return some "Its source or location changed."
  return none

@[export sl_templates] def templates (s : Session) (notes : List (String × String))
    (listing write : Bool) : IO Templates := do
  unless s.inspecting && s.pending.isNone && s.goals.length == notes.length do
    throw <| IO.userError "incomplete proof template session"
  let cs := s.state.commandState
  let existing := s.input.inputString.replace "\r" ""
  let mut text := ""
  let mut notices := ""
  if listing then
    for assumption in s.assumptions do
      text := text ++ s!"external  {assumption}\n"
    if let some first := s.goals.head? then
      let labels := first.binding.image.sources.map (·.name)
      let candidates := Proof.VCG.registeredCalls cs.env
      for source in labels.eraseDups do
        for (label, theoremName) in candidates do
          if source == label then
            text := text ++ s!"candidate  {source}  {theoremName}\n"
  for (goal, (location, source)) in s.goals.zip notes do
    let state := status cs.env goal
    let header := s!"theorem {goal.name} : {goal.label} := by"
    let origin := comment s!"{location}\n{source}"
    if listing then
      text := text ++ s!"{location}  {state}  {goal.name}\n"
    if state != "missing" then
      if !listing && state != "declared" then
        notices := notices ++ s!"{location}: {state} declaration {goal.name}. Run some-lang check.\n"
      if let some reason := review existing header origin then
        notices := notices ++ s!"{location}: review {goal.name}. {reason}\n"
      continue
    if listing then continue
    let details := (context goal).map comment
    -- A symbolic scan checks several branches of the same runtime graph.
    -- Scope the increased elaboration budget to the generated theorem.
    if !s.assumptions.isEmpty then
      text := text ++ "set_option maxHeartbeats 1800000 in\n"
    text := text ++ String.intercalate "\n" (origin :: details) ++ s!"\n{header}\n  some_auto\n\n"
  if !listing && !text.isEmpty then
    unless cs.scopes.head!.currNamespace.isAnonymous do
      throw <| IO.userError "close the namespace before appending proof templates"
    if !s.assumptions.isEmpty then
      let notes := s.assumptions.map fun spec => comment s!"External: {spec}"
      text := String.intercalate "\n" notes ++ "\n\n" ++ text
    if !s.state.commands.any (fun cmd => match cmd with
        | `(command| some_lang assertions) => true
        | _ => false) then
      text := "some_lang assertions\n\n" ++ text
  if write then
    try Compiler.Editor.cache s.input.fileName cs.env
    catch e => notices := notices ++ s!"could not cache MIR bindings for the editor: {e}\n"
  return ⟨text.trimAsciiEnd.toString, notices⟩

private def scalarType : FFI.Scalar → String
  | .unit => ".unit"
  | .bool => ".bool"
  | .handle => ".handle"
  | .int t => s!"(.int .{Compiler.typeLabel [] (.int t)})"
  | .float t => s!"(.float .{Compiler.typeLabel [] (.float t)})"

private def paramType : FFI.Param → String
  | .scalar t => s!".scalar {scalarType t}"
  | .bytes mutable => s!".bytes {mutable}"
  | .callback args r =>
    s!".callback [{String.intercalate ", " (args.map scalarType)}] {scalarType r}"

private def shadowName (entry : External) : Name := Name.str (Name.str `SomeFFI entry.decl.symbol) "shadow"

private def shadowTemplate (entry : External) : String :=
  let decl := entry.decl
  let name := shadowName entry
  let args := Format.joinSep (decl.signature.params.map (format ∘ paramType)) ("," ++ Format.line)
  let indices := Format.line ++ Format.bracket "[" args "]" ++ Format.line ++
    format s!"{scalarType decl.signature.result} := .unknown"
  let ty := Format.group ("SomeLang.FFI.Shadow" ++ Format.nest 2 indices)
  let header := Format.group (format s!"def {name} :" ++ Format.nest 4 (Format.line ++ ty))
  s!"\n{header.pretty 100}\nsome_lang refine {repr decl.symbol} using {name}\n"

/-- Use the same elaborated registry for ABI checking, listing and adding
specifications. An explicit unknown definition preserves the default. -/
@[export sl_ffi_templates] def foreignTemplates (s : Session) (decls : List External)
    (listing : Bool) : IO String := do
  let run := Elab.Frontend.runCommandElabM do
    try return some (← resolveRefinements decls (ownerFile := true))
    catch e => logException e; return none
  let (specs, state) ← (run.run ⟨s.input⟩).run s.state
  let cs := state.commandState
  checkMessages cs.messages
  let some specs := specs | throw <| IO.userError "invalid FFI declarations"
  if listing then
    return String.join <| (decls.zip specs.descriptions).filterMap fun (e, description) =>
      if e.declared || specs.registered.contains e.decl.symbol then
        some s!"external  {description}\n"
      else none
  let missing := decls.filter fun e => e.declared && !specs.registered.contains e.decl.symbol
  if !missing.isEmpty && !cs.scopes.head!.currNamespace.isAnonymous then
    throw <| IO.userError "close the namespace before appending FFI templates"
  for e in missing do
    if cs.env.contains (shadowName e) then
      throw <| IO.userError s!"{shadowName e} already exists. Register it with `some_lang refine`."
  return String.join (missing.map shadowTemplate)

end SomeLang.Host
