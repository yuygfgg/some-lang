import SomeLang.Machine.Loans.Lemmas
import SomeLang.Aggregate.Lemmas

/-! Borrowed slots, nested slices, and snapshots passed across calls. -/

open SomeLang SomeLang.Machine

namespace Tests.Loans

private def owner : Address := ⟨0, [1]⟩
private def view : Slot := .present (.sharedSlice (.int .i64) owner 2 3)
private def cell : Slot := .present (.shared (.int .i64) ⟨0, [1, 3]⟩)

example : blocked [view] ⟨0, []⟩ = true := by decide
example : blocked [view] owner = true := by decide
example : blocked [view] ⟨0, [1, 1]⟩ = false := by decide
example : blocked [view] ⟨0, [1, 2, 0]⟩ = true := by decide
example : blocked [view] ⟨0, [1, 4]⟩ = true := by decide
example : blocked [view] ⟨0, [1, 5]⟩ = false := by decide
example : blocked [view] ⟨0, [2, 3]⟩ = false := by decide
example : blocked [view] ⟨1, [1, 3]⟩ = false := by decide
example : blocked [cell] ⟨0, [1, 3, 2]⟩ = true := by decide
example : blocked [cell] ⟨0, [1, 2]⟩ = false := by decide
example : blocked [view, cell, .dead, cell] owner [0, 1] = true := by decide
example : blocked [view, cell, .dead, cell] owner [3, 0, 1] = false := by decide

private def parent : Loan := ⟨.array owner, .exclusive, []⟩
private def child : Loan := ⟨.slice owner 2 3, .shared, parent.chain⟩
private def inside : Region := .cell ⟨0, [1, 4]⟩
private def outside : Region := .cell ⟨0, [1, 5]⟩
private def empty : Loan := ⟨.slice owner 4 0, .exclusive, []⟩

example : loanConflict child inside .exclusive (some parent) false =
    some .suspendedAuthority := by decide
example : loanConflict child inside .shared (some parent) false = none := by decide
example : loanConflict child outside .exclusive (some parent) false = none := by decide
example : loanConflict child inside .exclusive (some parent) true =
    some .sharedConflict := by decide
example : loanConflict parent inside .shared (some child) false = none := by decide
example : loanConflict child inside .shared none false = some .exclusiveConflict := by decide
example : loanConflict empty inside .exclusive none false = none := by decide
example : loanConflict empty (.array owner) .exclusive none false =
    some .exclusiveConflict := by decide
example : loanConflict empty empty.region .exclusive none true = none := by decide
example : regionsOverlap (.slice owner 2 3) (.slice owner 5 4) = false := by decide
example : regionsOverlap (.slice owner 2 3) (.slice owner 4 4) = true := by decide
example : regionsOverlap (.slice owner 2 3) (.slice ⟨0, [1, 3]⟩ 5 2) = true := by decide
example : regionsOverlap (.slice ⟨0, [1, 5]⟩ 5 2) (.slice owner 2 3) = false := by decide

private def fields := Fields.ofList [.int .u8 1, .int .u8 2, .int .u8 3]

example : fields.extract 1 2 = some (.ofList [.int .u8 2, .int .u8 3]) := by decide
example : fields.extract 3 0 = some .nil := by decide
example : fields.extract 4 0 = none := by decide
example : fields.extract 1 3 = none := by decide
example : (Fields.vacant fields).extract 0 1 = some (.vacant .nil) := by decide

example : (Value.shared .unit owner).matchesLayout [] false = false := by decide
example : (Value.frozen .unit).matchesLayout [] false = true := by decide
example : (Value.unique .unit).matchesLayout [] false = true := by decide
example : (Value.unique (.shared .unit owner)).matchesLayout [] true = false := by decide
example : (Value.frozen (.unique .unit)).matchesLayout [] true = false := by decide
example : ¬ (Value.unique (.int .i8 128)).valid := by decide
example : (Value.frozen (.shared .unit owner)).matchesLayout [] true = false := by decide
example : (Value.frozen (.frozen .unit)).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.int .u8) fields).matchesLayout [] false = true := by decide
-- Public inputs must be complete. An internal snapshot preserves vacancies.
example : (Value.frozenSlice (.int .u8) (.vacant fields)).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.int .u8) (.vacant fields)).matchesLayout [] true = true := by decide
example : (Value.frozenSlice (.int .i8) fields).matchesLayout [] false = false := by decide
example : (Value.frozenSlice (.shared .unit) .nil).matchesLayout [] false = false := by decide
example : ¬ (Value.frozen (.int .u8 (-1))).valid := by decide
example : ¬ (Value.frozenSlice (.int .u8) (.present (.int .u8 256) fields)).valid := by decide

end Tests.Loans
