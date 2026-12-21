import Lean
import SomeLang.FFI.Pure

/-!
Imported modules contribute specifications by name. The host resolves a
selector against the executable graph and checks its full ABI before it
constructs the assertion. A proof never executes the host's C symbol.
-/

namespace SomeLang.FFI
open Lean Elab Command

structure Refinement where
  selector : String
  implementation : Name
  source : Name

initialize refinements : SimplePersistentEnvExtension Refinement (List Refinement) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun entries item => item :: entries
    addImportedFn := fun imports => imports.toList.flatMap (·.toList)
  }

initialize sealedBindings : EnvExtension Bool ← registerEnvExtension (pure false)

elab "some_lang " &"refine" selector:str " using " implementation:ident : command => do
  let env ← getEnv
  if sealedBindings.getState env then
    throwError "place refinements before `some_lang assertions`"
  let symbol := selector.getString
  if symbol.isEmpty then throwErrorAt selector "expected a foreign symbol"
  let name ← liftTermElabM do realizeGlobalConstNoOverloadWithInfo implementation
  if (refinements.getEntries env).any (·.selector == symbol) then
    throwErrorAt selector "duplicate refinement for {symbol}"
  modifyEnv fun current => refinements.addEntry current ⟨symbol, name, env.mainModule⟩

end SomeLang.FFI
