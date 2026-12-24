import SomeLang.Host.Frontend

/-! Render the declarations installed by the proof frontend. Inspection
checks declaration presence only. Only finishFile can certify a proof. -/

namespace SomeLang.Host
open Lean Elab

private def comment (text : String) : String :=
  String.intercalate "\n" (((text.replace "\r" "").splitOn "\n").map ("-- " ++ ·))

private def lawText (goal : Goal) (app : LawApp) : String :=
  let image := goal.binding.image
  let params := app.args.map fun
    | .type ty _ => image.typeName ty
    | .operation body => (image.sources[body]?.map (·.name)).getD s!"body {body}"
    | .callback _ _ name => name
  let law := s!"{app.decl}({String.intercalate ", " params})"
  if (`SomeLang.Local).isPrefixOf app.source then law else s!"{law} from {app.source}"

private def Binding.entryDomain (b : Binding) : String :=
  if b.callbacks.isEmpty then
    if b.family.isSome then "all compatible instances, fresh inputs and legal schedules"
    else "all fresh inputs and legal schedules"
  else
    let body := b.image.program.bodies[b.target]?.getD default
    let params := body.locals.zipIdx.filter (·.1.role.isParameter)
    let tags := params.zipIdx.filterMap fun ((_, slot), i) => do
      let tag ← b.callbacks.lookup i
      let name := b.image.sources[b.target]?.bind (·.localName? slot)
      return s!"{name.getD s!"slot{slot}"} = {tag}"
    let instances := if b.family.isSome then "all compatible instances, " else ""
    s!"{instances}all fresh inputs matching the selected callback tags ({String.intercalate ", " tags}) and all legal schedules"

-- The frontend checks that independent inputs have finite layouts. A type
-- parameter or an open closure can introduce references after instantiation.
private partial def Binding.mayBorrow (b : Binding) : Ty → Bool
  | .array t | .boxed t => b.mayBorrow t
  | .aggregate id =>
    (b.family.any fun f => f.types.contains id || f.captures.any (·.1 == id)) ||
    (b.image.program.layouts[id]?).any fun l => l.fieldTypes.any b.mayBorrow
  | t => t.isRef

private def Binding.storageNote (b : Binding) : List String :=
  if b.independent && (Runtime.Assertion.parameterTypes b.image.program).any b.mayBorrow then
    ["Each input reference has separate backing storage."]
  else []

private def context (goal : Goal) : List String := Id.run do
  if goal.site.kind == .law then
    return goal.site.atoms.map fun app => s!"Prove {lawText goal app}"
  let image := goal.binding.image
  let entry := image.program.entry
  let target := goal.site.body
  let some body := image.program.bodies[target]? | return []
  let some info := image.sources[target]? | return []
  let signature := Compiler.Capture.signature image.layoutInfo body.locals body.returnLocal info
  let caller := (image.sources[entry]?.map (·.name)).getD "main"
  let predicate := goal.proposition.getForallBody.getAppFn.constName!.replacePrefix `SomeLang .anonymous
  let scope := if goal.binding.independent then
      let prep := if goal.binding.family.isSome then "for" else "with"
      let fixed := if goal.binding.fixed.isEmpty then "" else s!"[{goal.binding.fixed}]"
      s!"Start {caller}{fixed} independently {prep} {goal.binding.entryDomain}."
    else s!"Cover all legal schedules from {caller}."
  let body := if target == goal.binding.target then s!"{goal.program}.body" else toString target
  let detail := match goal.site.kind with
    | .requirement =>
      if goal.binding.independent && target == entry then
        ["The initial call can reject an input. Recursive calls must pass."]
      else ["Every call must satisfy this precondition."]
    | .reach =>
      if goal.binding.independent then ["The initial activation must reach this point for each admitted input."]
      else ["Every fair execution must reach this point at least once."]
    | .assertion => ["At each visit, the assertion must finish with true."]
    | .law => []
  let givens := goal.site.givens.map fun app => s!"Given {lawText goal app}"
  let inputs := if goal.binding.callbacks.isEmpty then
      if goal.site.kind == .reach then s!" ({repr goal.binding.guards})" else ""
    else
      let kind := match goal.site.selectedKind goal.binding with
        | .assertion => ".assertion"
        | .requirement => ".requirement"
        | .reach guards => s!"(.reach {repr guards})"
      s!" {repr goal.binding.tags} {kind}"
  return [signature, scope] ++ goal.binding.storageNote ++ givens ++ detail ++
    [s!"Prove {predicate} {goal.program} {body} {goal.site.id}{inputs}"]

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
private def review (source header description : String) : Option String := Id.run do
  let [before, _] := source.splitOn ("\n" ++ header) | return none
  let lines := (before.splitOn "\n").reverse.takeWhile (·.startsWith "-- ")
  let block := String.intercalate "\n" ("" :: lines.reverse)
  if lines.any (·.startsWith "-- Prove ") && !block.contains ("\n" ++ description) then
    return some "Its source, location or proof context changed."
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
    let roots := s.goals.eraseDupsBy (fun a b => a.binding.root == b.binding.root)
    let candidates := Proof.VCG.registeredCalls cs.env
    for root in roots do
      if root.binding.independent && root.site.kind != .law then
        let kind := if root.binding.family.isSome then "family" else "independent"
        text := text ++ s!"{kind}  {root.program}  {root.binding.entryDomain}\n"
        unless root.binding.fixed.isEmpty do
          text := text ++ s!"  fixed  {root.binding.fixed}\n"
      let indent := if root.binding.independent then "  " else ""
      for assumption in root.assumptions do
        text := text ++ s!"{indent}external  {assumption}\n"
      let labels := root.binding.image.sources.map (·.name)
      for src in labels.eraseDups do
        for (label, theoremName) in candidates do
          if src == label then
            text := text ++ s!"{indent}candidate  {src}  {theoremName}\n"
  for (goal, (location, source)) in s.goals.zip notes do
    let state := status cs.env goal
    let header := s!"theorem {goal.name} : {goal.label}"
    let description := comment <| String.intercalate "\n" (location :: source :: context goal)
    if listing then
      text := text ++ s!"{location}  {state}  {goal.name}\n"
      for app in goal.site.givens do
        text := text ++ s!"  given  {lawText goal app}\n"
      for app in goal.site.atoms do
        text := text ++ s!"  prove  {lawText goal app}\n"
    if state != "missing" then
      if !listing && state != "declared" then
        notices := notices ++ s!"{location}: {state} declaration {goal.name}. Run some-lang check.\n"
      if let some reason := review existing header description then
        notices := notices ++ s!"{location}: review {goal.name}. {reason}\n"
      continue
    if listing then continue
    -- A symbolic scan checks several branches of the same runtime graph.
    -- Scope the increased elaboration budget to the generated theorem.
    if !goal.assumptions.isEmpty then
      text := text ++ "set_option maxHeartbeats 1800000 in\n"
    text := text ++ s!"{description}\n{header} := by\n  some_auto\n\n"
  if !listing && !text.isEmpty then
    unless cs.scopes.head!.currNamespace.isAnonymous do
      throw <| IO.userError "close the namespace before appending proof templates"
    if !s.assumptions.isEmpty then
      let notes := s.assumptions.map fun spec => comment s!"External: {spec}"
      text := String.intercalate "\n" notes ++ "\n\n" ++ text
    if !s.state.commands.any assertionCommand then
      text := "some_lang assertions\n\n" ++ text
  if write then
    try Compiler.Editor.cache s.input.fileName cs.env
    catch e => notices := notices ++ s!"could not cache MIR bindings for the editor: {e}\n"
  return ⟨text.trimAsciiEnd.toString, notices⟩

mutual
  private def scalarType : FFI.Scalar → String
    | .unit => ".unit"
    | .bool => ".bool"
    | .handle => ".handle"
    | .int t => s!"(.int .{Compiler.typeLabel [] (.int t)})"
    | .float t => s!"(.float .{Compiler.typeLabel [] (.float t)})"
    | .array t n => s!"(.array {scalarType t} {n})"
    | .record name fields =>
      s!"(.record {repr name} [{String.intercalate ", " (fieldTypes fields)}])"

  private def fieldTypes : List (String × FFI.Scalar) → List String
    | [] => []
    | (name, t) :: fs => s!"({repr name}, {scalarType t})" :: fieldTypes fs
end

private def paramType : FFI.Param → String
  | .scalar t => s!".scalar {scalarType t}"
  | .bytes mutable => s!".bytes {mutable}"
  | .ref w t => s!".ref {w} {scalarType t}"
  | .slice w t => s!".slice {w} {scalarType t}"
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
