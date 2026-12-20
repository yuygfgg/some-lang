import SomeLang.Compiler

/-! Source labels belong to source declarations. A label can have several bodies. -/

namespace NameTests

open SomeLang Lean

some_lang tokenSwap from "../Examples/swap.lang" function "swap::swap_tokens"
some_lang switches from "programs/overloads.lang" function "switches"
some_lang duplicate from "programs/overloads.lang" function "clone"
some_lang generic from "programs/generic.lang" function "main"
some_lang clientExchange from "../Examples/reuse.lang" function "exchange"

-- The entry declaration wins over the imported algorithm helper.
#guard clientExchange.sources[0]!.name == "reuse::exchange"

-- The specialized implementation keeps its source name and a usable alias.
#guard tokenSwap.sources.map (·.name) ==
  ["swap::swap_tokens", "algorithm::swap", "algorithm::exchange"]
#guard tokenSwap.functions.swap == 1

-- Moving a noncopyable item and copying an integer use different implementations.
#guard switches.sources.map (·.name) ==
  ["overloads::switches", "algorithm::swap", "algorithm::swap", "algorithm::exchange"]
#guard switches.bodies[1]!.locals[0]!.ty == .exclusiveSlice (.int .i64)
#guard switches.bodies[2]!.locals[0]!.ty == .exclusiveSlice (.aggregate switches.layouts.Item)
#guard execute switches [] 1000 == .stopped (.returned (.bool true))

-- An implementation of a qualified interface can share a local function's name.
#guard duplicate.sources.map (·.name) == ["overloads::clone", "overloads::clone"]
#guard execute duplicate [.int .i64 42] 100 == .stopped (.returned (.int .i64 42))

-- Ordinary generic instances also retain the base identifier.
#guard (generic.sources.filter (·.name == "id")).length == 3
#guard generic.functions.choose == 1

run_cmd do
  let env ← getEnv
  for key in [`NameTests.switches.functions.swap, `NameTests.generic.functions.id,
              `NameTests.duplicate.functions.clone] do
    if env.contains key then throwError "ambiguous alias {key} was created"

end NameTests
