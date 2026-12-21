import SomeLang.Aggregate

/-! Layout checks distinguish declaration order, tags, and vacant fields. -/

namespace SomeLang.Tests.Aggregate

private def pair : Layout := .record 20 [(41, .int .u8), (7, .bool)]
private def choice : Layout := .enumTy 21 [(9, [.aggregate 0]), (5, [])]
private def layouts := [pair, choice]
private def item (n : Int) : Value :=
  .aggregate 0 none (.ofList [.int .u8 n, .bool true])
private def wrap (v : Value) : Value := .aggregate 1 (some 9) (.present v .nil)

example : pair.project (.field 7) = some (1, .bool) := rfl
example : pair.project (.field 0) = none := rfl
example : pair.project (.tupleField 0) = none := rfl
example : pair.members (some 9) = none := rfl
example : choice.members (some 5) = some [] := rfl
example : choice.members none = none := rfl
example : choice.project (.variantPayload 9 0) = some (0, .aggregate 0) := rfl
example : choice.project (.variantPayload 5 0) = none := rfl
example : choice.project (.variantPayload 3 0) = none := rfl

example : (wrap (item 12)).matchesLayout layouts false = true := rfl
example : (wrap (.int .u8 12)).matchesLayout layouts false = false := rfl
example : (wrap (item 255)).valid := by decide
example : ¬(wrap (item 256)).valid := by decide

private def gap : Value := .aggregate 0 none (.vacant (.present (.bool true) .nil))

example : (wrap gap).matchesLayout layouts false = false := rfl
example : (wrap gap).matchesLayout layouts true = true := rfl
example : (wrap (.aggregate 0 none (.empty 1))).matchesLayout layouts true = false := rfl
example : (Fields.empty 2).get? 1 = some none := rfl
example : (Fields.empty 2).get? 2 = none := rfl
example : ((Fields.empty 2).set 1 (some (.bool true))).allVacant = false := rfl

private def triple := Layout.inlineArray (.int .u8) 3

example : triple.locate (.index 1) (fun _ => .ok 2) = .ok (2, .int .u8) := rfl
example : triple.locate (.index 1) (fun _ => .ok (-1)) = .error (.abort .boundsFailure) := rfl
example : triple.locate (.indexCursor 1) (fun _ => .ok 3) = .error (.abort .boundsFailure) := rfl
example : triple.locate (.index 1) (fun _ => .error .moved) = .error .moved := rfl
example : (.aggregate 0 none .nil : Value).matchesLayout [.inlineArray .unit (2^63)] true
    = false := rfl

private def fields := Fields.ofList [.int .u8 1, .int .u8 2, .int .u8 3]

example : fields.extract 1 2 = some (.ofList [.int .u8 2, .int .u8 3]) := by decide
example : fields.extract 3 0 = some .nil := by decide
example : fields.extract 4 0 = none := by decide
example : fields.extract 1 3 = none := by decide
example : (Fields.vacant fields).extract 0 1 = some (.vacant .nil) := by decide

example : (Value.frozen .unit).matchesLayout [] false = true := by decide
example : (Value.unique .unit).matchesLayout [] false = true := by decide
example : (Value.frozen (.unique .unit)).matchesLayout [] true = false := by decide
example : (Value.frozen (.frozen .unit)).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.int .u8) fields).matchesLayout [] false = true := by decide
example : ¬ (Value.unique (.int .i8 128)).valid := by decide

-- Public inputs must be complete. An internal snapshot preserves vacancies.
example : (Value.frozenSlice (.int .u8) (.vacant fields)).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.int .u8) (.vacant fields)).matchesLayout [] true = true := by decide
example : (Value.frozenSlice (.int .i8) fields).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.shared .unit) .nil).matchesLayout [] false = false := by decide
example : ¬ (Value.frozen (.int .u8 (-1))).valid := by decide
example : ¬ (Value.frozenSlice (.int .u8) (.present (.int .u8 256) fields)).valid := by decide

end SomeLang.Tests.Aggregate
