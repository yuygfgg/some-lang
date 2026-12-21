import Lean

/-!
Template commands inspect declarations. They can stop before an expensive
call replay or external search. Only the normal verifier can certify a file.
-/

namespace SomeLang.Proof.Inspection
open Lean

initialize deferred : EnvExtension (Option NameSet) ← registerEnvExtension (pure none)

def active (env : Environment) : Bool := (deferred.getState env).isSome

/-- Stop proof search during inspection. This never supplies a proof. -/
def requireVerification : CoreM Unit := do
  if active (← getEnv) then
    throwError (MessageData.tagged `someLang.deferred m!"run some-lang check to verify this proof")

def record (before after : Environment) (errors : MessageLog) : Environment := Id.run do
  let some names := deferred.getState after | return after
  unless errors.toList.any (fun m => m.data.hasTag (· == `someLang.deferred)) do return after
  let names := after.constants.map₂.toList.foldl (fun names (n, d) =>
    if d.isTheorem && !before.contains n then names.insert n else names) names
  return deferred.setState after (some names)

end SomeLang.Proof.Inspection
