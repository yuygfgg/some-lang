import SomeLang.Audit
import SomeLang.Compiler.API
import SomeLang.Proof.Family
import SomeLang.Proof.Law
import SomeLang.Proof.Tactic.Contracts
import SomeLang.Source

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
  d.type.isConstOf ``Runtime.Program

private def isBinding (name : Name) (d : DefinitionVal) : Bool :=
  if !name.isPrefixOf d.name then false
  else if d.type.isConstOf ``Nat then
    -- A program and an independent entry can have nested names. Avoid
    -- installing the second entry's metadata along with the first one.
    d.name.getPrefix == name || [`locals, `functions, `layouts, `tags, `callbacks, `sites].any
      (fun part => (name ++ part).isPrefixOf d.name)
  else d.name == name || d.name == name ++ `sources ||
    (d.name == name ++ `family && d.type.isConstOf ``Proof.Family)

/-- Find the compiler-owned program under the generic binders or a chain of
law assumptions. A standalone law uses the same program in each argument. -/
def goalProgram? (p : Expr) : Option Name := do
  let claim := p.getForallBody.consumeMData
  let graph ← if Proof.VCG.assertionType claim then claim.getAppArgs[0]? else
    Proof.VCG.lawProgram? claim
  let template ← if graph.isAppOf ``Proof.Family.Instance.program then graph.getAppArgs[1]? else some graph
  template.constName?

private def isAssertion (d : DefinitionVal) : Bool :=
  d.type.isProp && (goalProgram? d.value).isSome

private def isShadowModule : Name → Bool
  | .str parent name => parent.getPrefix == `SomeLang.Foreign && name.startsWith "F"
  | _ => false

private def isLibrary (name : Name) : Bool :=
  (`SomeLang.Std).isPrefixOf name || (`SomeLang.Packages).isPrefixOf name ||
    (`SomeLang.Local).isPrefixOf name

def isAutoModule : Name → Bool
  | .str (.str parent "Auto") _ => isLibrary parent
  | _ => false

private def automatic (env : Environment) (m : Import) : Bool := Id.run do
  if isShadowModule m.module || isAutoModule m.module then return true
  let some i := env.getModuleIdx? m.module | return false
  return isLibrary m.module && !(PersistentEnvExtension.getModuleEntries Law.exports env i).isEmpty

-- A provider can re-export a theorem from another proof module.
private partial def addProvider (env : Environment) (seen : NameSet) (m : Name) : NameSet :=
  if seen.contains m || !isLibrary m then seen else
  match env.getModuleIdx? m with
  | none => seen
  | some i => env.header.moduleData[i]!.imports.foldl
      (fun acc dep => addProvider env acc dep.module) (seen.insert m)

-- A string literal records each source label. The editor reads these
-- names as data. It never adds the labels themselves to the environment.
private def labelRoot := `SomeLang.Compiler.Editor.cachedCall
private def lawRoot := `SomeLang.Compiler.Editor.cachedLaw
private def lawProofRoot := `SomeLang.Compiler.Editor.cachedLawProof

private def label (root : Name) (source : String) (name : Name) : ConstantInfo :=
  .defnInfo {
    name := root ++ name, levelParams := [], type := mkConst ``String,
    value := mkStrLit source, hints := .abbrev, safety := .safe }

private def recordFields (ctor : ConstructorVal) : Option (Array StructureFieldInfo) := do
  let mut type := ctor.type
  for _ in [:ctor.numParams] do
    let .forallE _ _ rest _ := type | none
    type := rest
  let mut fields := #[]
  for _ in [:ctor.numFields] do
    let .forallE fieldName _ rest binderInfo := type | none
    let projFn := ctor.induct ++ fieldName
    fields := fields.push { fieldName, projFn, binderInfo, subobject? := none }
    type := rest
  return fields

-- Collect dependencies before the declarations that need them. Keep
-- mutual inductive declarations together so the kernel can rebuild them.
private partial def visit (lookup : Name → Option ConstantInfo) (name : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  if (← get).1.contains name then return
  let some info := lookup name | return
  modify fun (seen, defs) => (seen.insert name, defs)
  if let .inductInfo ind := info then
    for dep in ind.all do visit lookup dep
  for dep in info.getUsedConstantsAsSet do
    visit lookup dep
  modify fun (seen, defs) => (seen, defs.push info)

-- A caller can construct a record even if a summary reads only one field.
-- Add the remaining projections after the initial traversal. A later field
-- can depend on the projection that first led us to the record.
private def visitRecord (lookup : Name → Option ConstantInfo) (info : ConstantInfo) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  let .inductInfo ind := info | return
  let [ctor] := ind.ctors | return
  let flat := mkFlatCtorOfStructCtorName ctor
  unless (lookup flat).isSome do return
  visit lookup flat
  let some (.ctorInfo c) := lookup ctor | return
  let some fields := recordFields c | return
  for field in fields do visit lookup field.projFn

private def dependencies (decls : Array ConstantInfo) (lookup : Name → Option ConstantInfo) :
    Array ConstantInfo := Id.run do
  let mut roots : NameSet := {}
  for decl in decls do
    let .defnInfo d := decl | continue
    for root in [labelRoot, lawRoot, lawProofRoot] do
      if root.isPrefixOf d.name then roots := roots.insert (d.name.replacePrefix root .anonymous)
    if d.type.isProp then
      if let some program := goalProgram? d.value then
        -- A goal can reference selected shadows and imported law definitions.
        -- The editor installs the program separately with its source labels.
        for n in d.value.getUsedConstantsAsSet do
          if n != program then roots := roots.insert n
  let walk : StateM (NameSet × Array ConstantInfo) Unit := do
    for name in roots do visit lookup name
    let mut index := 0
    repeat
      let some info := (← get).2[index]? | break
      index := index + 1
      visitRecord lookup info
  return (walk.run ({}, #[])).2.2

-- The editor has no SDK search path. Store only imported dependencies
-- of selected shadows, law definitions and checked rules. Omit local proofs.
private def snapshot? (env : Environment) : Option ModuleData := do
  let imports := env.imports.filter (automatic env)
  guard (!imports.isEmpty)
  let moduleOf := fun name => (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!)
  let providers := imports.foldl (fun seen m => addProvider env seen m.module) {}
  let calls := (Proof.VCG.registeredCalls env).filterMap fun (source, name) => do
    guard (providers.contains (← moduleOf name))
    return label labelRoot source name
  let laws := (Law.exports.getState env).toArray.filterMap fun name => do
    guard (providers.contains (← moduleOf name))
    return label lawRoot "" name
  let proofs := (Proof.VCG.registeredLaws env).reverse.toArray.filterMap fun name => do
    guard (providers.contains (← moduleOf name))
    return label lawProofRoot "" name
  let decls := env.toKernelEnv.constants.foldStage2 (fun cs _ c => cs.push c) #[]
  let programs := decls.filterMap fun
    | .defnInfo d => if isProgram d then some d.name else none
    | _ => none
  let bindings := decls.filter fun
    | .defnInfo d => isAssertion d || programs.any (isBinding · d)
    | _ => false
  let roots := bindings ++ calls ++ laws ++ proofs
  let defs := dependencies roots fun name => do
    let m ← moduleOf name
    guard (isShadowModule m || isLibrary m)
    env.find? name
  let constants := roots ++ defs
  return { (default : ModuleData) with
    imports, constants, constNames := constants.map (·.name) }

-- Publish a Lean object outside the import path. The next compiler check
-- always creates its own program definitions, even when this file exists.
def cache (file : System.FilePath) (env : Environment) : IO Unit := do
  let obj := objectPath file
  let pending := obj.withExtension s!"{← IO.Process.getPID}.olean"
  IO.FS.createDirAll (obj.parent.getD ".")
  match snapshot? env with
  | some snapshot => saveModuleData pending env.mainModule snapshot
  | none => writeModule env pending
  IO.FS.rename pending obj

-- The compiler installs the current bindings itself. Only the editor
-- may read an old module, even if a macro emits a binding command.
initialize hosted : EnvExtension Bool ← registerEnvExtension (pure false)

-- Keep the mapped module for this document's environment only.
initialize data : EnvExtension (Option ModuleData) ← registerEnvExtension (pure none)

private def current (assertions := false) : CommandElabM ModuleData := do
  let env ← getEnv
  if hosted.getState env then throwError "use a top-level MIR binding"
  unless assertions do
    if let some module := data.getState env then return module
  let path := System.FilePath.mk (← getFileName)
  -- Only a companion file has assertion bindings. A caller can keep its
  -- sources under Examples or std without becoming a compiler module.
  let name := if assertions then none else moduleFor (path.withExtension "").components
  let obj ← match name with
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
    | .opaqueInfo val =>
      if compile then addAndCompile (.opaqueDecl val) else addDecl (.opaqueDecl val)
    | .thmInfo val =>
      addDecl (.thmDecl val)
      Audit.checkTheorem val.name
    | .axiomInfo val =>
      let env ← getEnv
      try
        addDecl (.axiomDecl val)
        unless ← Audit.checkNativeDecision val.name do
          throwError "unexpected cached axiom {val.name}"
      catch e =>
        setEnv env
        throw e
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

-- Rebuild record syntax only when all projections are present and are
-- genuine projections of the kernel-checked single constructor.
private def restoreRecord (name : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? name | return
  let [ctor] := ind.ctors | return
  unless env.contains (mkFlatCtorOfStructCtorName ctor) do return
  let some (.ctorInfo info) := env.find? ctor | return
  if ind.numIndices != 0 || info.numFields == 0 || (getStructureInfo? env name).isSome then return
  let some fields := recordFields info | return
  for field in fields, i in [:fields.size] do
    let some (.defnInfo proj) := env.find? field.projFn | return
    let .proj owner pos (.bvar 0) := proj.value.getLambdaBody | return
    unless name == owner && i == pos do return
  modifyEnv fun env => registerStructure env { structName := name, fields }
  for field in fields, i in [:fields.size] do
    modifyEnv fun env => addProjectionFnInfo env field.projFn ctor ind.numParams i false

-- Read declarations as kernel terms. Never import the modules, replay
-- their extension tables or execute initializers from an editor cache.
private def restore (snapshot : ModuleData) : CoreM Unit := do
  if snapshot.imports.isEmpty ||
      !snapshot.imports.all (fun m => isShadowModule m.module || isLibrary m.module) then return
  let env ← getEnv
  let mut required : NameSet := {}
  let mut calls := #[]
  let mut laws := #[]
  let mut proofs := #[]
  let mut table : NameMap ConstantInfo := {}
  for info in snapshot.constants do
    table := table.insert info.name info
    let .defnInfo goal := info | continue
    if isAssertion goal then required := required.insert (goal.name.appendAfter "_proof")
    if labelRoot.isPrefixOf goal.name then
      let .lit (.strVal source) := goal.value | throwError "invalid cached contract label"
      calls := calls.push (source, goal.name.replacePrefix labelRoot .anonymous)
    if lawRoot.isPrefixOf goal.name then
      laws := laws.push (goal.name.replacePrefix lawRoot .anonymous)
    if lawProofRoot.isPrefixOf goal.name then
      proofs := proofs.push (goal.name.replacePrefix lawProofRoot .anonymous)
  for (_, name) in calls do
    let some (.thmInfo thm) := table.find? name | throwError "missing call theorem {name}"
    unless Proof.VCG.namedContract thm.type do
      throwError "invalid cached call theorem {name}"
  let lookup := fun name =>
    if env.contains name then none else table.find? name
  let defs := dependencies snapshot.constants lookup
  -- Compile only the local definitions needed to repeat a native check.
  -- The snapshot supplies kernel declarations, never executable code.
  let (_, (native, _)) := ((defs.filter (·.isAxiom)).forM fun d =>
    visit lookup d.name).run ({}, #[])
  for d in defs do
    if d.isAxiom && !Audit.nativeDecideEnabled then throwError "unexpected cached axiom {d.name}"
    if required.contains d.name then throwError "cannot restore a proof of {d.name} from the cache"
    if d.isUnsafe || d.isPartial || d.type.hasSorry then throwError "invalid cached declaration {d.name}"
  for d in defs do
    match d with
    | .inductInfo ind =>
      if (← getEnv).contains d.name then continue
      let blocks ← ind.all.mapM fun n => do
        let some (.inductInfo info) := table.find? n | throwError "missing inductive {n}"
        let ctors ← info.ctors.mapM fun c => do
          let some (.ctorInfo ctor) := table.find? c | throwError "missing constructor {c}"
          return { name := c, type := ctor.type : Constructor }
        return { name := n, type := info.type, ctors : InductiveType }
      withOptions (debug.skipKernelTC.set · false) do
        addDecl (.inductDecl ind.levelParams ind.numParams blocks false)
        compileDecls ind.all.toArray
    | .ctorInfo _ | .recInfo _ => pure () -- The kernel generates both.
    | _ => checked d (compile := native.contains d.name)
  for d in defs do
    if d.isInductive then restoreRecord d.name
  for (source, name) in calls do Proof.VCG.restoreCall source name
  for name in laws do
    if let .error msg := Law.argumentKinds (← getConstInfo name) then
      throwError "invalid cached law {name}: {msg}"
    modifyEnv fun e => Law.exports.modifyState e (·.insert name)
  for name in proofs do Proof.VCG.restoreLaw name

/-- Expose the generated propositions to a standalone Lean language server.
The driver has already installed these definitions during a normal check. -/
elab "some_lang " &"assertions" : command => do
  if hosted.getState (← getEnv) then
    -- Save the inputs before the first theorem. An incomplete proof can
    -- still use the Lean infoview while the compiler rejects the program.
    try cache (← getFileName) (← getEnv)
    catch e => logWarning m!"could not cache MIR bindings for the editor: {e.toMessageData}"
    return
  let module ← current (assertions := true)
  liftCoreM <| restore module
  let mut programs : NameSet := {}
  for info in module.constants do
    let .defnInfo goal := info | continue
    unless goal.type.isProp do continue
    let some program := goalProgram? goal.value | continue
    unless programs.contains program do
      install program
      programs := programs.insert program
    liftCoreM <| checked info
  if programs.isEmpty then throwError "no assertion goals in the last checked module"

/-- The compiler can reuse checked proofs of the generated declarations.
The editor always elaborates the proof bodies from source. -/
macro "some_lang " &"assertions" &"cached" : command => `(command| some_lang assertions)

elab_rules : command
  | `(command| some_lang $id:ident function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)
  | `(command| some_lang $id:ident from $_:str entry $_:str function $_:str) => do
    install ((← getCurrNamespace) ++ id.getId)

end SomeLang.Compiler.Editor
