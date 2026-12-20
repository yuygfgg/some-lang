import SomeLang.Host.Frontend

/-! Render the declarations installed by the proof frontend. Inspection
checks declaration presence only. Only finishFile can certify a proof. -/

namespace SomeLang.Host
open Lean

private def comment (text : String) : String :=
  String.intercalate "\n" (((text.replace "\r" "").splitOn "\n").map ("-- " ++ ·))

private def context (env : Kernel.Environment) (goal : Goal) : List String := Id.run do
  let image := goal.binding.image
  let entry := image.program.entry
  let target := goal.binding.target.getD entry
  let some body := image.program.bodies[target]? | return []
  let some info := image.sources[target]? | return []
  let signature := Compiler.Capture.signature image.layoutInfo body.locals body.returnLocal info
  if goal.binding.target.isSome then
    let caller := (image.sources[entry]?.map (·.name)).getD "main"
    return [signature, s!"Cover all legal schedules from {caller}.",
      s!"Prove Runtime.AssertionHoldsAt {goal.program} {goal.program}.body {goal.site}"]
  let mut lines := #[signature, "Cover all admissible inputs to this function.",
    s!"Prove AssertionHolds {goal.program} {goal.site}"]
  for (block, i) in info.loopHeaders.zipIdx do
    let some loc := Compiler.lookup image.sources ⟨entry, block, 0⟩ | continue
    lines := lines.push s!"{goal.program}.loop{i} at line {loc.line}, column {loc.column}"
  if !info.loopHeaders.isEmpty then
    for (name, slot) in info.bindings do
      let key := Name.str (goal.program ++ `locals) name
      if (env.find? key).isNone then continue
      let some localDecl := body.locals[slot]? | continue
      lines := lines.push s!"{key} : {Compiler.typeLabel image.layoutInfo localDecl.ty} (slot {slot})"
  return lines.toList

private def status (env : Environment) (goal : Goal) : String :=
  match env.constants.map₂.find? goal.name with
  | none => "missing"
  | some info =>
    if !info.isTheorem || !info.levelParams.isEmpty ||
        !(Kernel.isDefEq env {} info.type goal.proposition matches .ok true) then "conflict"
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
private def changed (source header origin : String) : Bool := Id.run do
  let [before, _] := source.splitOn ("\n" ++ header) | return false
  let lines := (before.splitOn "\n").reverse.takeWhile (·.startsWith "-- ")
  let block := String.intercalate "\n" ("" :: lines.reverse)
  return lines.any (·.startsWith "-- Prove ") && !block.contains ("\n" ++ origin ++ "\n")

@[export sl_templates] def templates (s : Session) (notes : List (String × String))
    (listing write : Bool) : IO Templates := do
  unless s.inspecting && s.pending.isNone && s.goals.length == notes.length do
    throw <| IO.userError "incomplete proof template session"
  let cs := s.state.commandState
  let existing := s.input.inputString.replace "\r" ""
  let mut text := ""
  let mut notices := ""
  for (goal, (location, source)) in s.goals.zip notes do
    let state := status cs.env goal
    let header := s!"theorem {goal.name} : {goal.label} := by"
    let origin := comment s!"{location}\n{source}"
    if listing then
      text := text ++ s!"{location}  {state}  {goal.name}\n"
    if state != "missing" then
      if !listing && state != "declared" then
        notices := notices ++ s!"{location}: {state} declaration {goal.name}. Run some-lang check.\n"
      if changed existing header origin then
        notices := notices ++ s!"{location}: review {goal.name}. Its source or location changed.\n"
      continue
    if listing then continue
    let details := (context s.initial goal).map comment
    text := text ++ String.intercalate "\n" (origin :: details) ++ s!"\n{header}\n  some_auto\n\n"
  if !listing && !text.isEmpty then
    unless cs.scopes.head!.currNamespace.isAnonymous do
      throw <| IO.userError "close the namespace before appending proof templates"
    if s.state.commands.isEmpty then
      text := "some_lang assertions\n\n" ++ text
  if write then
    try Compiler.Editor.cache s.input.fileName (Environment.ofKernelEnv s.initial)
    catch e => notices := notices ++ s!"could not cache MIR bindings for the editor: {e}\n"
  return ⟨text.trimAsciiEnd.toString, notices⟩

end SomeLang.Host
