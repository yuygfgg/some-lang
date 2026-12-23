import SomeLang

some_lang assertions cached

open SomeLang SomeLang.Proof

-- ordering.lang:7:7
-- rules::Ascending(u8, asc)
-- Prove Order.AcceptsSmaller(u8, ordering::asc) from SomeLang.Std.Algorithm.Order
-- Prove Order.RejectsEqualOrLarger(u8, ordering::asc) from SomeLang.Std.Algorithm.Order
theorem laws.rules_Ascending_u8_asc.holds_proof : laws.rules_Ascending_u8_asc.holds := by
  apply Order.ofCompare (w := .u8) rfl
  intro a b ha hb
  apply Law.Operation.Returns.ofCheck 48
  intro oracle
  mir_step

-- ordering.lang:8:7
-- rules::StrictWeakOrder(u8, asc)
-- Prove Order.Irreflexive(u8, ordering::asc) from SomeLang.Std.Algorithm.Order
-- Prove Order.Transitive(u8, ordering::asc) from SomeLang.Std.Algorithm.Order
-- Prove Order.TransitiveTies(u8, ordering::asc) from SomeLang.Std.Algorithm.Order
theorem laws.rules_StrictWeakOrder_u8_asc.holds_proof : laws.rules_StrictWeakOrder_u8_asc.holds := by
  some_auto fuel 0 using [laws.rules_Ascending_u8_asc.holds_proof]

-- ordering.lang:19:5
-- #ordered assert {
--         alg::sort_by(&mut data[..], move less);
--         check_sorted(&data[..])
--     }
-- fn ordering::check_pair(less: fn(&u8, &u8) -> bool) -> void
-- Start ordering::check_pair[less = asc] independently with all fresh inputs and legal schedules.
-- The initial activation must reach this point for each admitted input.
-- Prove Runtime.ReachHoldsAt check_pair_less_asc.independent check_pair_less_asc.independent.body 0 (some [])
theorem check_pair_less_asc.independent.reach_ordered_proof : check_pair_less_asc.independent.reach_ordered := by
  some_auto

-- ordering.lang:19:5
-- #ordered assert {
--         alg::sort_by(&mut data[..], move less);
--         check_sorted(&data[..])
--     }
-- fn ordering::check_pair(less: fn(&u8, &u8) -> bool) -> void
-- Start ordering::check_pair[less = asc] independently with all fresh inputs and legal schedules.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt check_pair_less_asc.independent check_pair_less_asc.independent.body 0
theorem check_pair_less_asc.independent.assertion_ordered_proof : check_pair_less_asc.independent.assertion_ordered := by
  some_auto fuel 512
