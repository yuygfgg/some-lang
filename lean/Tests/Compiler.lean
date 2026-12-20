import SomeLang.Compiler

open Lean SomeLang

namespace CompilerTests

some_lang twice from "scalars.lang" function "twice"
some_lang choose from "programs/some.toml" function "choose"
some_lang digit from "programs/some.toml" entry "all-bytes" function "ascii::is_digit"
some_lang tail from "programs/parameters.lang" function "tail"
some_lang equal from "programs/parameters.lang" function "ascii::equal_ignore_case"
some_lang swap from "programs/calls.lang" function "swap"
some_lang count from "../Examples/count.lang" function "count"
some_lang consume from "../Examples/vacancy.lang" function "consume"
some_lang removeFirst from "programs/slices.lang" function "remove_first"

#guard twice.bodies.length == 2
#guard twice.functions.increment == 1
#guard count.locals.n == 0
#guard count.locals.i != count.locals.n
#guard count.bodies[0]!.locals[count.locals.i]!.role == .binding
#guard consume.locals.item.layout == consume.layouts.Pair
example : twice.functions.increment = 1 := by simp [twice.functions.increment]
#guard twice.sources.map (·.name) == ["twice", "increment"]
#guard execute twice [.int .i64 40] 200 == .stopped (.returned (.int .i64 42))
#guard execute choose [.bool false, .int .i64 7, .int .i64 8] 100 == .stopped (.returned (.int .i64 8))
#guard execute digit [.int .u8 48] 100 == .stopped (.returned (.bool true))
#guard (Compiler.lookup twice.sources ⟨1,0,0⟩).map (·.line) == some 1
#guard execute tail [.frozenSlice (.int .i64) (.ofList [.int .i64 10, .int .i64 20])] 300 ==
  .stopped (.returned (.int .i64 20))
#guard execute equal [.bytes [65, 0, 255], .bytes [97, 0, 255]] 1000 == .stopped (.returned (.bool true))
#guard execute swap [.unique (.int .i64 4), .unique (.int .i64 7)] 100 ==
  .stopped (.returned .unit [.present (.int .i64 7), .present (.int .i64 4)])
#guard execute removeFirst [.uniqueSlice (.int .i64) (.ofList [.int .i64 4, .int .i64 7])] 100 ==
  .stopped (.returned .unit [.present (.buffer (.int .i64) (.vacant (.present (.int .i64 7) .nil)))])

end CompilerTests
