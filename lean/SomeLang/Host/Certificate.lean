import SomeLang

/-!
Reuse checked assertion theorems in another frontend session. Each theorem
names a literal runtime program. A caller must still bind its own program,
resolve its foreign implementations and check the resulting proposition.
-/

namespace SomeLang.Host.Certificate
open Lean Elab

structure Target where
  name : Name
  label : Name
  proposition : Expr
  aliases : Array Name

def report (message : String) : IO Unit := do
  try
    if (← IO.getEnv "SOME_PROOF_TRACE") == some "1" then IO.eprintln s!"proof: {message}"
  catch _ => pure ()

private def automatic? (cmd : Syntax) : Option (Name × Name) := do
  let cmd := match cmd with
    | `(command| set_option maxHeartbeats 1800000 in $decl:command) => decl.raw
    | _ => cmd
  let `(command| theorem $name:ident : $label:ident := by some_auto $[fuel $_:num]?) := cmd
    | none
  return (name.getId, label.getId)

/-- Only a complete generated file can skip command elaboration. An extra
command, another tactic, an explicit theorem or a local refinement requires
the ordinary frontend, even if an earlier theorem has the same name. -/
def template (env : Environment) (input : Parser.InputContext) (header : HeaderSyntax)
    (ps : Parser.ModuleParserState) (targets : List Target) : Bool := Id.run do
  if targets.isEmpty then return false
  let `(Parser.Module.header| import SomeLang) := header | return false
  let mut expected : NameMap Name := {}
  for t in targets do expected := expected.insert t.name t.label
  let mut ps := ps
  let mut opened := false
  let mut bound := false
  for _ in [:targets.length + 3] do
    let (cmd, next, log) := Parser.parseCommand input { env, options := {} } ps {}
    if log.hasErrors then return false
    ps := next
    if cmd.isOfKind ``Parser.Command.eoi then return opened && bound && expected.isEmpty
    match cmd with
    | `(command| some_lang assertions) =>
      if bound then return false
      bound := true
    | `(command| open SomeLang SomeLang.Proof) =>
      if opened then return false
      opened := true
    | _ =>
      let some (name, label) := automatic? cmd | return false
      unless bound && opened && expected.find? name == some label do return false
      expected := expected.erase name
  return false

-- A program name can belong to many different callers. Resolve the
-- compiler's data in this session before comparing or exporting a goal.
private def bind? (env : Environment) (t : Target) (bindings : NameMap Expr) :
    Option (NameMap Expr) := do
  let p := t.proposition
  let name ← Compiler.Editor.goalProgram? p
  let some (.defnInfo data) := env.find? name | none
  guard (data.type.isConstOf ``Runtime.Program)
  -- Capture every occurrence of the program, including law arguments and
  -- the scope of a universal quantifier. A local definition or shadow
  -- would require replaying the user's preamble.
  for n in p.getUsedConstantsAsSet do
    guard (n == name || (env.getModuleIdxFor? n).isSome)
  let mut bindings := bindings
  if !bindings.contains name then
    bindings := bindings.insert name data.value
    -- The frontend records the exact aliases it installed before reading
    -- any user declarations. A user-defined name under the same prefix
    -- is not eligible for substitution into a cached proof.
    for alias in t.aliases do
      let some (.defnInfo d) := env.find? alias | none
      bindings := bindings.insert alias d.value
  let statement := p.replace fun e => if e.isConstOf name then some data.value else none
  return bindings.insert t.label statement

private def exported (moduleName : Name) (index : Nat) := Name.str moduleName s!"goal{index}"

-- Check the module before Lean can follow its imports. In particular, a
-- candidate cannot reinstate a shadow that the caller no longer selects.
private def validHeader (data : ModuleData) (name : Name) (imports : Array Import) : Bool := Id.run do
  if data.imports != imports || data.isModule || !data.entries.isEmpty ||
      !data.extraConstNames.isEmpty || data.constants.isEmpty ||
      data.constNames.size != data.constants.size then return false
  for i in [:data.constants.size] do
    let some (.thmInfo thm) := data.constants[i]? | return false
    unless thm.name == exported name i && data.constNames[i]? == some thm.name do return false
  return true

-- No pointer into the mapped data escapes this function.
@[noinline] private def inspect (file : System.FilePath) (name : Name) (imports : Array Import) :
    IO (Bool × CompactedRegion) := do
  let (data, region) ← readModuleData file
  return (validHeader data name imports, region)

/-- Inspect only the locked artifact supplied by the compiler. -/
def compatible (file : System.FilePath) (name : Name) (imports : Array Import) : IO Bool := do
  try
    let (ok, region) ← inspect file name imports
    -- Only the Boolean result survives. A real import owns its own mapping.
    unsafe region.free
    return ok
  catch _ => return false

abbrev Declarations := Std.HashMap Name ConstantInfo

structure Batch where
  replay : Declarations
  private moduleName : Name
  private names : Array Name

-- Keep native decisions out of the saved module. Abstract each decision
-- over exactly the theorems that use it, including indirect uses.
private def parameters (env : Environment) (decisions : NameMap Expr) (name : Name) : Array Name :=
  if decisions.isEmpty then #[] else
  letI : MonadEnv (StateM Environment) := ⟨get, modify⟩
  ((collectAxioms name : StateM Environment _).run' env).filter decisions.contains

private def parameter (name : Name) := mkFVar ⟨name⟩

-- Keep the proof graph shared. Inlining a theorem for each incoming edge
-- would repeatedly check the same paths of a symbolic external call.
private def rename (bindings : NameMap Expr) (names : NameMap Name)
    (args : NameMap (Array Name)) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => match names.find? n with
      | some newName =>
        let deps := (args.find? n).getD #[]
        some (mkAppN (mkConst newName us) (deps.map parameter))
      | none => bindings.find? n
    | _ => none

/-- Replace only the generated roots and their theorem dependencies in
normal replay. Each original declaration now references a checked theorem
with the same statement. A local definition causes a cache miss. -/
def prepare? (env : Environment) (moduleName : Name) (targets : List Target)
    (decls : Declarations) : Option Batch := do
  guard (!targets.isEmpty)
  let mut bindings : NameMap Expr := {}
  let mut names : NameMap Name := {}
  let mut decisions : NameMap Expr := {}
  let mut pending := #[]
  for t in targets do
    let some (.thmInfo thm) := decls[t.name]? | none
    guard (thm.levelParams.isEmpty && thm.type.consumeMData.isConstOf t.label)
    bindings ← bind? env t bindings
    names := names.insert t.name (exported moduleName pending.size)
    pending := pending.push thm
  -- Each local dependency enters the work list at most once. The first
  -- entries are the assertion proofs, in the order of the binding list.
  for i in [:decls.size] do
    let some thm := pending[i]? | break
    for dep in (ConstantInfo.thmInfo thm).getUsedConstantsAsSet do
      if bindings.contains dep || names.contains dep || (env.getModuleIdxFor? dep).isSome then continue
      if let some (.axiomInfo ax) := decls[dep]? then
        guard (ax.levelParams.isEmpty && (Audit.nativeAxiom? ax).isSome)
        let premise := rename bindings {} {} ax.type
        guard (!premise.hasFVar && premise.getUsedConstantsAsSet.all fun n =>
          (env.getModuleIdxFor? n).isSome)
        decisions := decisions.insert dep premise
        bindings := bindings.insert dep (parameter dep)
        continue
      let some (.thmInfo helper) := decls[dep]? | none
      names := names.insert dep (exported moduleName pending.size)
      pending := pending.push helper
  let mut replay := decls
  let mut saved := #[]
  let args : NameMap (Array Name) := pending.foldl (init := {}) fun args thm =>
    NameMap.insert args thm.name (parameters env decisions thm.name)
  let close := rename bindings names args
  for thm in pending do
    let name ← names.find? thm.name
    guard (!env.contains name)
    let deps ← args.find? thm.name
    let mut type := close thm.type
    let mut value := close thm.value
    for dep in deps.reverse do
      let premise ← decisions.find? dep
      type := mkForall `decision .default premise (type.abstract #[parameter dep])
      value := mkLambda `decision .default premise (value.abstract #[parameter dep])
    let proof := ConstantInfo.thmInfo { name, type, levelParams := thm.levelParams, value }
    -- Keep helper names for ordinary theorems later in the same file.
    let reference := mkAppN (mkConst name (thm.levelParams.map Level.param)) (deps.map (mkConst ·))
    replay := (replay.insert name proof).insert thm.name (.thmInfo { thm with value := reference })
    saved := saved.push name
  return ⟨replay, moduleName, saved⟩

/-- Write only the audited kernel declarations. No local declarations,
module initializers or extension entries accompany the proof. -/
def Batch.publish (b : Batch) (checked : Environment) (path : System.FilePath) : IO Unit := do
  let constants ← b.names.mapM fun n => do
    let some (.thmInfo thm) := checked.find? n | throw (IO.userError s!"missing certificate {n}")
    return ConstantInfo.thmInfo thm
  let data := { (default : ModuleData) with
    imports := checked.imports, constants, constNames := b.names }
  -- The caller only publishes the requested staging file. A failed write
  -- must leave no partial module at that path.
  let pending := path.addExtension "partial"
  saveModuleDataParts b.moduleName #[(pending, data)]
  IO.FS.rename pending path

structure Alias where
  name : Name
  label : Name
  proof : Name
  decisions : Array Expr

/-- Validate all statements before reusing any of the saved proofs. -/
def aliases? (env : Environment) (moduleName : Name) (targets : List Target) :
    Option (NameMap Alias) := do
  let idx ← env.getModuleIdx? moduleName
  guard (!targets.isEmpty && env.header.moduleData[idx]!.constants.size >= targets.length)
  let mut aliases := {}
  for t in targets, i in [:targets.length] do
    let cert := exported moduleName i
    guard (env.getModuleIdxFor? cert == some idx)
    let some (.thmInfo thm) := env.find? cert | none
    let bindings ← bind? env t {}
    let statement ← bindings.find? t.label
    guard thm.levelParams.isEmpty
    let mut type := thm.type
    let mut decisions := #[]
    while type != statement do
      guard type.isArrow
      decisions := decisions.push (← Audit.decision? type.bindingDomain!)
      type := type.bindingBody!
    aliases := NameMap.insert aliases t.name ⟨t.name, t.label, cert, decisions⟩
  return aliases

/-- In a mixed file replace only the designated theorem at its original
position. Other commands, including MIR requests, must still run. -/
def alias? (aliases : NameMap Alias) (cmd : Syntax) : Option Alias := do
  guard (!aliases.isEmpty)
  let cmd := match cmd with
    | `(command| set_option maxHeartbeats $_:num in $decl:command) => decl.raw
    | _ => cmd
  let `(command| theorem $name:ident : $label:ident := by $_:tacticSeq) := cmd | none
  let thm ← aliases.find? name.getId
  guard (thm.label == label.getId)
  return thm

-- Recompute the premises in the current session. The ordinary theorem
-- audit checks the resulting decisions again after kernel replay.
def install (alias : Alias) : CoreM Unit :=
  withOptions (debug.skipKernelTC.set · false) do
    let mut value := mkConst alias.proof
    for decision in alias.decisions do
      let .success proof ← (Meta.nativeEqTrue `native_decide decision).run'
        | throwError "native decision for {alias.name} evaluated to false"
      value := mkApp value proof
    addDecl (.thmDecl { name := alias.name, type := mkConst alias.label, levelParams := [], value })

end SomeLang.Host.Certificate
