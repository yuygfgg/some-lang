//! Concrete-to-abstract observation and coverage regression tests.
//!
//! Accepted programs are executed step by step at MIR boundaries. At each
//! reached point the concrete state is projected into `MayObs`/`MustObs` and
//! checked against the abstract state. The negative cases mutate the abstract
//! side deliberately so under-approximation is observable.

#[path = "support/program.rs"]
pub mod program;

use std::collections::BTreeSet;

use program::checked;
use some_lang::analysis::{AbstractState, BaseState, MayFact, MustFact, PartitionKey};
use some_lang::driver::execute_checked_with_observer;
use some_lang::ids::{AllocationRoleId, CellId, LoanOriginId, LoanRoleId, SlotId, StorageRoleId};
use some_lang::runtime::{
    ConcreteFootprint, ExecutionLimits, ExecutionOutcome, LoanStore, PermissionStore, Storage,
    ValueOccurrenceId,
};
use some_lang::types::RefMode;
use some_lang::validation::{
    check_correspondence, check_observation, observe, observe_parts, ConcreteObservation,
    MismatchKind, ObservationConfig, RoleInterpretation,
};

fn coverage(name: &str, text: &str) -> usize {
    let checked = checked(name, text);
    let root = checked.report.root;
    let root_body = checked
        .report
        .analysis
        .contexts
        .get(root)
        .expect("root context")
        .key()
        .body;
    let prepared = &checked.report.bodies_prepared;
    let mut first = true;
    let mut point_count = 0_usize;
    let mut failures: Vec<String> = Vec::new();

    let outcome = execute_checked_with_observer(
        &checked,
        ExecutionLimits::unlimited(),
        |machine, outcome| {
            if outcome.is_some() {
                return;
            }
            let Some(activation) = machine.activations().last() else {
                return;
            };
            if activation.body != root_body {
                return;
            }
            if first {
                // The entry boundary is the callable contract, before the concrete
                // storage-live prologue. Coverage begins at the first MIR point.
                first = false;
                return;
            }
            let point = activation.point;
            let Some(state) = checked
                .report
                .analysis
                .contexts
                .get(root)
                .and_then(|context| context.nodes.get(&point))
            else {
                failures.push(format!(
                    "no abstract node for {} at block {} operation {}",
                    activation.body, point.block, point.operation
                ));
                return;
            };
            let observation = observe(machine, prepared);
            let report = check_observation(&observation, state);
            point_count += 1;
            if !report.is_ok() {
                failures.push(format!(
                    "{} at block {} operation {}: {:?}",
                    activation.body, point.block, point.operation, report.mismatches
                ));
            }
        },
    );

    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected normal execution for {name}, got {outcome:?}"
    );
    assert!(
        failures.is_empty(),
        "concrete/abstract coverage failed for {name}:\n{}",
        failures.join("\n")
    );
    assert!(point_count > 0, "no MIR boundary checked for {name}");
    point_count
}

#[test]
fn nested_array_paths_match_the_storage_after_index_erasure() {
    coverage(
        "array_paths.lang",
        r#"
struct Row { empty: Array<i64>; filled: Array<i64>; }
struct Batch { rows: Array<Row>; }
fn main() -> void {
    let @rows = [Row { empty: [], filled: [3] }, Row { empty: [], filled: [] }];
    push(&mut rows[1].filled, 7);
    let nested = [Batch { rows: move rows }, Batch { rows: [] }];
    drop nested;
}"#,
    );
}

#[test]
fn selected_function_matches_the_runtime_after_return_move_and_replacement() {
    let source = r#"
        import /fmt/raw as out;
        fn inc(x: i64) -> i64 { x + 1 }
        fn dec(x: i64) -> i64 { x - 1 }
        fn choose(test: bool) -> fn(i64) -> i64 {
            if (test) { inc } else { dec }
        }
        fn main() -> void {
            let f = choose(true);
            let @g = move f;
            out::write_i64(g(1));
            g = inc;
            out::write_i64(g(2));
            drop g;
        }
    "#;
    coverage("function_choice.lang", source);
    coverage("function_choice.lang", &source.replace("true", "false"));
    let indexed = source.replace(
        "let f = choose(true);",
        "let @fs: Array<fn(i64) -> i64> = [inc, dec];
         let f = move fs[dec(2)];",
    );
    coverage("function_index.lang", &indexed);
}

#[test]
fn tasks_keep_their_captures_and_environment_grants_in_the_right_activation() {
    coverage(
        "task_capture.lang",
        "fn main() -> void {
            let x = 42;
            let t = spawn(|| with (p = &x) *p);
            let v = join(move t);
        }",
    );
    coverage(
        "task_group.lang",
        "fn main() -> void {
            let @x = 0;
            let @group = task_group();
            spawn_in(&mut group, || with (p = &mut x) { *p = 42; });
            join_group(move group);
        }",
    );
}

#[test]
fn coverage_holds_for_copy_move_and_drop() {
    coverage(
        "validation_copy_move.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = x;\n\
             let z: i64 = move y;\n\
             drop z;\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn split_slice_children_retain_the_source_and_distinct_loan_roles() {
    coverage("split.lang", "fn main() -> void { let @a = [1, 2, 3]; let (l, r) = split_at(&mut a[..], 1); drop r; drop l; }");
}

#[test]
fn split_lanes_and_their_subviews_keep_distinct_loan_roles() {
    coverage(
        "lane_roles.lang",
        r#"
        fn main() -> void {
            let @data = [0, 1, 2, 3, 4];
            let (left, rest) = __split_lane(__lanes_mut(&mut data[..], 2));
            let (right, _) = __split_lane(move rest);
            let (_, tail) = __split_strided(move left, 1);
            let x = __strided_slice_mut(move tail, 0, 1);
            let y = __strided_slice_mut(move right, 1, 1);
            #positions assert x[0] == 2 && y[0] == 3;
        }
        "#,
    );
}

#[test]
fn views_from_a_shared_split_site_keep_their_own_arrays() {
    coverage(
        "two_sources.lang",
        r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @a = [1, 2, 3];
            let @x = split_lanes_mut(&mut a[..], 2);
            let @first = x.take_lane().unwrap();
            {
                let @b = [4, 5, 6];
                let @y = split_lanes_mut(&mut b[..], 2);
                let @second = y.take_lane().unwrap();
                let p = first.at_mut(0);
                let q = second.at_mut(0);
                #both assert *p == 1 && *q == 4;
            }
            #remaining assert *first.at_mut(1) == 3;
        }
        "#,
    );
}

#[test]
fn returned_slice_reborrows_name_the_sequence_even_after_the_callee_exits() {
    for array in ["Array<i64>", "[i64; 3]"] {
        coverage(
            "returned_slice.lang",
            &format!(
                "fn skip(s: &[i64]) -> &[i64] {{ &s[1..] }}
                 fn main() -> void {{
                     let rows: {array} = [1, 2, 3];
                     let first = skip(&rows[..]);
                     let second = skip(&rows[1..]);
                     let empty = skip(&rows[2..]);
                     if (len(empty) != 0 || first[0] != 2 || second[0] != 3) {{ abort(); }}
                 }}"
            ),
        );
    }
}

#[test]
fn boxed_tuple_fields_are_observed_through_the_payload() {
    coverage(
        "boxed_tuple.lang",
        "fn main() -> void { let a = boxed((1, 2)); drop a; }",
    );
}

#[test]
fn an_inline_range_retains_read_permission_after_a_disjoint_element_move() {
    coverage(
        "disjoint_inline_range.lang",
        "fn main() -> void {
            let @a: [i64; 3] = [1, 2, 3];
            let head = move a[0];
            let tail = &a[1..];
            if (tail[0] != 2) { abort(); }
            a[0] = head;
            if (a[0] != 1) { abort(); }
        }",
    );
}

#[test]
fn an_append_position_matches_the_caller_after_clearing_and_refilling() {
    coverage(
        "clear_refill.lang",
        "fn reset(xs: &mut Array<i64>) -> void {
            clear(&mut *xs);
            push(&mut *xs, 3);
            push(&mut *xs, 7);
        }
        fn main() -> void {
            let @xs: Array<i64> = [1, 2, 3];
            reset(&mut xs);
            if (xs[1] != 7) { abort(); }
        }",
    );
}

#[test]
fn an_array_literal_initializes_only_its_current_prefix() {
    coverage(
        "grow_boxes.lang",
        "fn main() -> void {
            let @items: Array<Box<i64>> = [boxed(4)];
            push(&mut items, boxed(5));
            let first = remove(&mut items, 0);
            if (unbox(move first) != 4) { abort(); }
            let last = remove(&mut items, 0);
            if (unbox(move last) != 5) { abort(); }
        }",
    );
}

#[test]
fn a_shorter_array_has_no_cells_in_the_old_suffix() {
    coverage(
        "short_literal.lang",
        "fn main() -> void {
            let @xs: Array<i64> = [1, 2, 3];
            if (remove(&mut xs, 1) != 2 || xs[1] != 3) { abort(); }
            push(&mut xs, 4);
            if (xs[2] != 4) { abort(); }
        }",
    );
    coverage(
        "short_prefix.lang",
        "fn reset(xs: &mut Array<i64>) -> void {
            clear(xs);
            push(xs, 10);
            push(xs, 11);
        }
        fn main() -> void {
            let @xs: Array<i64> = [1, 2, 3, 4];
            reset(&mut xs);
            for (x in &xs[..]) { if (*x <= 4) { abort(); } }
            if (remove(&mut xs, 0) != 10 || xs[0] != 11) { abort(); }
            let @other = move xs;
            push(&mut other, 13);
            if (other[1] != 13) { abort(); }
        }",
    );
}

#[test]
fn restoring_an_element_keeps_the_array_borrowed_until_the_reference_ends() {
    for ty in ["Array<i64>", "[i64; 2]"] {
        coverage(
            "restore_element.lang",
            &format!(
                "import /fmt/raw as out;
                fn main() -> void {{
                    let @a: {ty} = [1, 2];
                    let p = &mut a[0];
                    let old = move *p;
                    *p = move old;
                    out::write_i64(a[0]);
                }}"
            ),
        );
    }
}

#[test]
fn a_vacant_box_payload_preserves_the_handle_but_refutes_full() {
    for (owner, payload) in [
        ("boxed(1)", "*x"),
        ("boxed(boxed(1))", "**x"),
        ("(boxed(1), 2)", "*x.0"),
        ("[boxed(1), boxed(2)]", "*x[0]"),
    ] {
        coverage(
            "refill_box.lang",
            &format!(
                "fn main() -> void {{
                    let @x = {owner};
                    let old = move {payload};
                    {payload} = move old;
                }}"
            ),
        );
    }
    let checked = checked(
        "empty_box.lang",
        "fn main() -> void { let @x = boxed(1); let old = move *x; *x = move old; }",
    );
    let mut observed = false;
    let outcome =
        execute_checked_with_observer(&checked, ExecutionLimits::unlimited(), |machine, _| {
            let observation = observe(machine, &checked.report.bodies_prepared);
            for fact in observation.must.iter() {
                let MustFact::Vacant(slot) = *fact else {
                    continue;
                };
                if observation.must.contains(&MustFact::owns(slot)) {
                    assert!(!observation.must.contains(&MustFact::full(slot)));
                    assert!(!observation.must.contains(&MustFact::can_read(slot)));
                    observed = true;
                }
            }
        });
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    assert!(observed, "missing owned box with a vacant payload");
}

#[test]
fn moving_an_array_element_preserves_ownership_of_the_handle() {
    coverage(
        "array_hole.lang",
        "fn main() -> void { let a = [1, 2]; let x = move a[0]; }",
    );
    coverage(
        "array_dynamic_drop.lang",
        "fn index() -> usize { 1 }
         fn main() -> void { let @a: Array<i64> = [1, 2]; drop a[index()]; }",
    );
}

#[test]
fn borrowing_a_whole_record_suspends_reads_of_its_fields() {
    coverage(
        "record_borrow.lang",
        "struct Record { pair: (i64, i64); }
         fn touch(x: &mut Record) -> void { let _ = (*x).pair.0; }
         fn main() -> void {
             let @record = Record { pair: (1, 2) };
             let whole = &mut record;
             (*whole).pair.1 = 4;
             let child = &mut (*whole).pair;
             drop child;
             touch(&mut *whole);
             let first = (*whole).pair.0;
             drop whole;
             touch(&mut record);
             let left = &mut record.pair.0;
             let second = record.pair.1;
             *left = first + second;
         }",
    );
}

#[test]
fn reborrows_distinguish_an_array_loan_from_a_single_element_loan() {
    for (source, target) in [("array", "(*parent)[0]"), ("array[0]", "*parent")] {
        coverage(
            "array_reborrow.lang",
            &format!(
                "fn main() -> void {{
                     let @array = [(1, 2), (3, 4)];
                     let parent = &mut {source};
                     let child = &mut {target};
                     drop child;
                     drop parent;
                 }}"
            ),
        );
    }
}

#[test]
fn last_use_of_a_copied_reborrow_matches_both_branch_edges() {
    let source = r#"
        import /fmt/raw as out;
        fn choose() -> bool {
            match (parse_i64("1")) { Result::Ok(_) => true, Result::Err(_) => false, }
        }
        fn main() -> void {
            let @n = 1;
            let parent = &mut n;
            let child = &*parent;
            let copy = child;
            if (choose()) {
                out::write_i64(*copy);
                n = 2;
            } else {
                n = 3;
            }
            out::write_i64(n);
        }
    "#;
    coverage("last_read.lang", source);
    coverage("unused_copy.lang", &source.replace("\"1\"", "\"bad\""));
}

#[test]
fn last_use_releases_each_iteration_before_the_backedge() {
    coverage(
        "loop_borrow.lang",
        "fn main() -> void {
            let @n = 0;
            for (i in 0..3) {
                let r = &mut n;
                *r += i;
                n += 1;
            }
            if (n != 6) { abort(); }
        }",
    );
}

#[test]
fn missing_field_reborrow_dependencies_are_reported() {
    let checked = checked(
        "field_reborrow.lang",
        "struct Record { pair: (i64, i64); }
         fn main() -> void {
             let @record = Record { pair: (1, 2) };
             let whole = &mut record;
             let child = &mut (*whole).pair;
         }",
    );
    let prepared = &checked.report.bodies_prepared;
    let mut observed = false;
    let outcome =
        execute_checked_with_observer(&checked, ExecutionLimits::unlimited(), |machine, _| {
            let Some((id, loan)) = machine
                .loans()
                .iter()
                .find(|(_, loan)| loan.is_live() && !loan.parents.is_empty())
            else {
                return;
            };
            let observation = observe(machine, prepared);
            let child = &observation.loans[&id];
            let parent = &observation.loans[loan.parents.first().unwrap()];
            let record = *parent.target_slots.first().unwrap();
            let shape = &prepared
                .get(machine.activations().last().unwrap().body)
                .unwrap()
                .shape;
            let pair = shape.field_children(record)[0];
            assert_eq!(child.target_slots, BTreeSet::from([pair]));
            assert_eq!(child.targets.len(), 3);

            let role = child.role.unwrap();
            let address = shape.footprint(pair)[0];
            let missing = [
                MayFact::targets(role, pair),
                MayFact::needs_address(role, address),
                MayFact::needs_lifetime(role, shape.storage_allocation(address).unwrap()),
            ];
            let mut may = observation.may.as_set().clone();
            for fact in missing {
                assert!(may.remove(&fact));
            }
            let state = AbstractState::single(
                PartitionKey::empty(),
                BaseState::reachable(may, BTreeSet::new()),
            );
            let report = check_observation(&observation, &state);
            assert_eq!(report.may_mismatch_count(), missing.len());
            observed = true;
        });
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    assert!(observed);
}

#[test]
fn replacing_through_an_exclusive_reference_preserves_its_loan() {
    coverage(
        "reference_write.lang",
        "fn main() -> void { let @a = 1; let r = &mut a; *r = 3; }",
    );
    coverage(
        "field_write.lang",
        "fn main() -> void { let @a = (1, 2); let r = &mut a.1; *r = 3; }",
    );
}

#[test]
fn replacing_a_nested_element_selected_by_a_dynamic_row_tracks_its_vacancy() {
    coverage(
        "dynamic_row_overwrite.lang",
        "import /fmt/raw as out;
        fn index(i: usize) -> usize { i }
        fn main() -> void {
            let @a: [[i64; 2]; 2] = [[1, 2], [3, 4]];
            a[index(1)][0] = 7;
            out::write_i64(a[1][0]);
        }",
    );
}

#[test]
fn a_returned_array_handle_survives_the_drop_before_a_nested_write() {
    coverage(
        "returned_array_overwrite.lang",
        "import /fmt/raw as out;
         fn rows() -> Array<Array<i64>> { [[1], [2, 3]] }
         fn main() -> void {
             let @a = rows();
             a[1][0] = 7;
             out::write_i64(a[1][0]);
         }",
    );
}

#[test]
fn a_matrix_element_reference_uses_its_element_role() {
    coverage("matrix_element.lang", "fn main() -> void { let @m = matrix_from_values(2, 1, [1, 2]); let @r = matrix_rows(&mut m); let v = element_mut(&mut r, 0, 0); *v = 3; }");
}

#[test]
fn coverage_holds_for_borrow_and_dereference() {
    coverage(
        "validation_borrow.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             let y: i64 = *r;\n\
             drop r;\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn matrix_fields_and_row_views_match_analysis_through_moves_and_drops() {
    coverage(
        "row_pipeline.lang",
        include_str!("../examples/row_pipeline.lang"),
    );
}

#[test]
fn returned_split_views_keep_their_matrix_loan_through_recombination() {
    coverage(
        "returned_split_views.lang",
        "fn halves(@m: &mut Matrix<i64>) -> (RowView<i64>, RowView<i64>) {
             split_rows(matrix_rows(move m), 1)
         }
         fn main() -> void {
             let @m = matrix_from_values(2, 1, [1, 2]);
             let (a, b) = halves(&mut m);
             let whole = recombine_rows(move a, move b);
             drop whole;
             drop m;
         }",
    );
}

#[test]
fn captured_values_match_analysis_before_and_after_a_closure_call() {
    coverage(
        "closure_capture.lang",
        "import /fmt/raw as out;
    fn main() -> void {
        let x: i64 = 3;
        let f = |v: i64| v + x;
        out::write_i64(f(4));
    }",
    );
}

#[test]
fn nested_callbacks_hold_the_loan_and_task_until_dispatch() {
    let source = r#"
struct Row { emit: fn() -> i64; }
fn wrap(input: fn() -> i64) -> fn() -> i64 {
    || with (row = Row { emit: move input }) row.emit()
}
fn group(input: fn() -> i64) -> fn() -> i64 {
    || with (rows = [Row { emit: move input }]) rows[0].emit()
}
fn main() -> void {
    let @n = 3;
    let job = spawn(|| 7);
    let @f = group(wrap(|| with (p = &mut n, t = move job) {
        let delta = join(move t);
        *p += delta;
        *p
    }));
    if (f() != 10) { abort(); }
    drop f;
    if (n != 10) { abort(); }
}
"#;
    coverage("nested_callback.lang", source);
}

#[test]
fn a_moved_capture_is_distinct_from_an_unused_position() {
    use some_lang::runtime::RuntimeValue;

    let source = r#"
        fn choose(captures: bool) -> fn() -> i64 {
            if (captures) { || with (item = boxed(7)) unbox(move item) }
            else { || 7 }
        }
        fn main() -> void {
            let @take = choose(CAPTURES);
            if (take() != 7) { abort(); }
        }
    "#;
    let (mut present, mut moved, mut unused) = (false, false, false);
    for input in ["true", "false"] {
        let checked = checked("capture_state.lang", &source.replace("CAPTURES", input));
        let prepared = &checked.report.bodies_prepared;
        let root = program::body_id(&checked.program, "main");
        let shape = &prepared.get(root).unwrap().shape;
        let outcome =
            execute_checked_with_observer(&checked, ExecutionLimits::unlimited(), |machine, _| {
                let roles = RoleInterpretation::from_machine(machine, prepared);
                let observation = observe(machine, prepared);
                for (&owner, slots) in shape.env_fields() {
                    let Some(cell) = roles.slot_root(owner) else {
                        continue;
                    };
                    let Ok(RuntimeValue::Closure { fields, .. }) = machine.storage().value(cell)
                    else {
                        continue;
                    };
                    for (i, &slot) in slots.iter().enumerate() {
                        let ready = observation.must.contains(&MustFact::CaptureReady(slot));
                        match fields.get(i) {
                            Some(&cell) if machine.storage().value(cell).is_ok() => {
                                assert!(ready);
                                present = true;
                            }
                            Some(_) => {
                                assert!(!ready);
                                moved = true;
                            }
                            None => {
                                assert!(ready && !observation.must.contains(&MustFact::full(slot)));
                                unused = true;
                            }
                        }
                    }
                }
            });
        assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    }
    assert!(present && moved && unused, "{present} {moved} {unused}");
}

#[test]
fn a_live_loan_without_a_prepared_role_fails_correspondence() {
    let mut loans = LoanStore::new();
    let instance = loans
        .create(
            LoanOriginId::from_u32(7),
            RefMode::Exclusive,
            ConcreteFootprint::from_cells([CellId::from_u64(1)]),
            BTreeSet::new(),
            ValueOccurrenceId::from_u64(11),
            Vec::new(),
        )
        .unwrap();
    let observation = observe_parts(
        &Storage::new(),
        &loans,
        &PermissionStore::new(),
        &RoleInterpretation::new(),
        ObservationConfig::default(),
    );
    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
    );
    let report = check_observation(&observation, &state);
    assert_eq!(report.mismatches.len(), 1);
    assert_eq!(
        report.mismatches[0].kind,
        MismatchKind::UnmappedLiveLoan { instance }
    );
}

#[test]
fn void_call_results_are_initialized_on_return() {
    coverage(
        "touch.lang",
        include_str!("cases/regression/valid/touch1.lang"),
    );
}

#[test]
fn coverage_holds_for_a_direct_call() {
    coverage(
        "validation_call.lang",
        "fn add(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void {\n\
             let x: i64 = 1;\n\
             let y: i64 = add(x, 2);\n\
             drop y;\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn coverage_holds_for_records() {
    coverage(
        "validation_records.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let p = Pair { left: 1, right: 2 };\n\
             let x: i64 = p.left;\n\
             let y: i64 = p.right;\n\
             drop p;\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
}

#[test]
fn coverage_holds_for_match() {
    coverage(
        "validation_match.lang",
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(9);\n\
             let x: i64 = match (move v) {\n\
                 Maybe::Some(n) => n,\n\
                 Maybe::None => 0,\n\
             };\n\
             drop x;\n\
         }\n",
    );
}

#[test]
fn coverage_holds_for_arrays() {
    coverage(
        "validation_arrays.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             push(&mut a, 4);\n\
             let removed = remove(&mut a, 0);\n\
             drop removed;\n\
             drop x;\n\
             drop a;\n\
         }\n",
    );
}

#[test]
fn array_payload_exclusions_match_concrete_tags_and_loan_holders() {
    coverage(
        "field_array.lang",
        r#"
enum Part { Text(&i64), Nil }
struct Data { items: Array<Part>; }
fn main() -> void {
    let n: i64 = 42;
    let @data = Data { items: [] };
    push(&mut data.items, Part::Nil);
    push(&mut data.items, Part::Text(&n));
    clear(&mut data.items);
    push(&mut data.items, Part::Nil);
}
"#,
    );
    coverage(
        "nested_array.lang",
        r#"
enum Part { Text(&i64), Nil }
fn main() -> void {
    let n: i64 = 42;
    let @xs = array::<Array<Part>>();
    push(&mut xs, []);
    push(&mut xs, [Part::Nil]);
    push(&mut xs, [Part::Text(&n)]);
}
"#,
    );
    coverage(
        "projected_array.lang",
        r#"
enum Part<T> { Text(T), Nil }
fn keep<T>(items: Array<T>) -> Array<T> { move items }
fn main() -> void {
    let n: i64 = 42;
    let @mixed = keep([Part::Nil, Part::Text(&n)]);
    let @uniform: Array<Part<&i64>> = keep([Part::Nil]);
    clear(&mut mixed);
    push(&mut uniform, Part::Text(&n));
}
"#,
    );
}

#[test]
fn an_observed_array_tag_must_match_a_tracked_partition() {
    use some_lang::analysis::ObservationLabel::Tag;
    use some_lang::ids::VariantId;
    let mut observation = ConcreteObservation::default();
    observation.labels.push(Tag(VariantId::from_u32(1)));
    observation.array_positions.insert(0);
    let state = AbstractState::single(
        PartitionKey::positional(vec![Tag(VariantId::from_u32(2))]),
        BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
    );
    let report = check_observation(&observation, &state);
    assert!(matches!(
        report.mismatches[0].kind,
        MismatchKind::PartitionMissing { .. }
    ));
}

#[test]
fn coverage_holds_for_generated_legal_sequences() {
    for width in 1..=4 {
        let mut source = String::from("fn main() -> void {\n");
        for index in 0..width {
            source.push_str(&format!(
                "    let @x{index}: i64 = {index};\n    let y{index}: i64 = x{index};\n    drop y{index};\n"
            ));
        }
        for index in 0..width {
            source.push_str(&format!("    drop x{index};\n"));
        }
        source.push_str("}\n");
        let name = format!("validation_generated_{width}.lang");
        coverage(&name, &source);
    }
}

#[test]
fn deliberately_missing_may_fact_is_reported() {
    let role = LoanRoleId::from_u32(3);
    let mut observation = ConcreteObservation::default();
    observation.may.insert(MayFact::live_loan(role));

    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
    );
    let report = check_observation(&observation, &state);
    assert!(!report.is_ok());
    assert_eq!(report.may_mismatch_count(), 1);
    assert!(matches!(
        report.mismatches[0].kind,
        MismatchKind::MayNotCovered { .. }
    ));
}

#[test]
fn deliberately_extra_must_fact_is_reported() {
    let slot = SlotId::from_u32(4);
    let observation = ConcreteObservation::default();
    let mut must = BTreeSet::new();
    must.insert(MustFact::full(slot));
    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), must),
    );
    let report = check_observation(&observation, &state);
    assert!(!report.is_ok());
    assert_eq!(report.must_mismatch_count(), 1);
    assert!(matches!(
        report.mismatches[0].kind,
        MismatchKind::MustNotSupported { .. }
    ));
}

#[test]
fn selection_must_name_a_reachable_partition() {
    let observation = ConcreteObservation::default();
    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
    );
    let labels = [some_lang::analysis::ObservationLabel::Inactive];
    let report = check_correspondence(&observation, &state, &labels);
    assert!(!report.is_ok());
    assert!(matches!(
        report.mismatches[0].kind,
        MismatchKind::PartitionMissing { .. }
    ));
}

#[test]
fn complementary_conditions_select_one_complete_history_per_execution() {
    // Two different lenders require two resource histories. A plain
    // integer needs only the initialization predicate at its read.
    let checked = checked(
        "complementary.lang",
        "import /fmt/raw as out;
        fn example(n: i64) -> void {
            let first = 1;
            let second = 2;
            let @x: &i64;
            if (n > 1) { x = &first; }
            if (n <= 1) { x = &second; }
            out::write_i64(*x);
        }
        fn main() -> void { example(2); example(0); }",
    );
    let body = program::body_id(&checked.program, "example");
    let report = &checked.report;
    let mut histories = BTreeSet::new();
    let outcome =
        execute_checked_with_observer(&checked, ExecutionLimits::unlimited(), |machine, _| {
            let [caller, frame] = machine.activations() else {
                return;
            };
            if frame.body != body {
                return;
            }
            let (_, waiter) = report
                .analysis
                .waiters
                .iter()
                .find(|(_, w)| w.caller == report.root && w.call_point == caller.point)
                .expect("example call");
            let context = report.analysis.contexts.get(waiter.callee).unwrap();
            let state = context.nodes.get(&frame.point).expect("reached point");
            let observation = observe(machine, &report.bodies_prepared);
            let check = check_observation(&observation, state);
            assert!(check.is_ok(), "{:?}: {:?}", frame.point, check.mismatches);
            if state.entry_count() > 1 {
                histories.extend(state.entries().keys().cloned());
            }
        });
    assert!(matches!(outcome, ExecutionOutcome::Returned { output, .. } if output == b"12"));
    assert_eq!(histories.len(), 2);

    // Only the first history has the loan. It also requires a full target.
    // Joining the may and must sets would lose the second requirement.
    let first = histories.first().unwrap();
    let second = histories.last().unwrap();
    assert_eq!(first.labels(), second.labels());
    let loan = MayFact::live_loan(LoanRoleId::from_u32(0));
    let full = MustFact::full(SlotId::from_u32(1));
    let state = AbstractState::from_entries([
        (
            first.clone(),
            BaseState::reachable(BTreeSet::from([loan]), BTreeSet::from([full])),
        ),
        (
            second.clone(),
            BaseState::reachable(BTreeSet::new(), BTreeSet::new()),
        ),
    ]);
    let mut observation = ConcreteObservation {
        labels: first.labels().to_vec(),
        ..Default::default()
    };
    let check = check_observation(&observation, &state);
    assert!(check.is_ok(), "{check:?}");
    assert_eq!(&check.selected, second);

    observation.may.insert(loan);
    let check = check_observation(&observation, &state);
    assert_eq!(check.may_mismatch_count(), 1, "{check:?}");
    assert_eq!(check.must_mismatch_count(), 1, "{check:?}");

    observation.must.insert(full);
    let check = check_observation(&observation, &state);
    assert!(check.is_ok(), "{check:?}");
    assert_eq!(&check.selected, first);
}

#[test]
fn loan_instances_with_one_origin_stay_distinct() {
    let origin = LoanOriginId::from_u32(7);
    let target_cell = CellId::from_u64(1);
    let target = ConcreteFootprint::from_cells([target_cell]);
    let first_holder = ValueOccurrenceId::from_u64(11);
    let second_holder = ValueOccurrenceId::from_u64(22);
    let mut loans = LoanStore::new();
    let first = loans
        .create(
            origin,
            RefMode::Shared,
            target.clone(),
            BTreeSet::new(),
            first_holder,
            Vec::new(),
        )
        .expect("first loan");
    let second = loans
        .create(
            origin,
            RefMode::Shared,
            target,
            BTreeSet::new(),
            second_holder,
            Vec::new(),
        )
        .expect("second loan");

    let first_role = LoanRoleId::from_u32(40);
    let second_role = LoanRoleId::from_u32(41);
    let first_slot = SlotId::from_u32(5);
    let second_slot = SlotId::from_u32(6);
    let target_slot = SlotId::from_u32(2);
    let mut interpretation = RoleInterpretation::new();
    interpretation.map_cell(target_cell, target_slot, StorageRoleId::from_u32(3));
    interpretation.map_allocation(
        some_lang::ids::AllocationId::from_u64(1),
        AllocationRoleId::from_u32(4),
    );
    interpretation.map_loan(first, first_role);
    interpretation.map_loan(second, second_role);
    interpretation.map_holder(first_holder, first_slot);
    interpretation.map_holder(second_holder, second_slot);

    let storage = Storage::new();
    let permissions = PermissionStore::new();
    let observation = observe_parts(
        &storage,
        &loans,
        &permissions,
        &interpretation,
        ObservationConfig::default(),
    );

    assert_eq!(observation.loans.len(), 2);
    assert_eq!(observation.loans[&first].origin, origin);
    assert_eq!(observation.loans[&second].origin, origin);
    assert_ne!(
        observation.loans[&first].role,
        observation.loans[&second].role
    );
    assert!(observation.may.contains(&MayFact::live_loan(first_role)));
    assert!(observation.may.contains(&MayFact::live_loan(second_role)));
    assert!(observation
        .may
        .contains(&MayFact::held_by(first_role, first_slot)));
    assert!(observation
        .may
        .contains(&MayFact::held_by(second_role, second_slot)));
    assert_ne!(
        observation.loans[&first].holder_slots, observation.loans[&second].holder_slots,
        "instances that share an origin keep distinct holder evidence"
    );
}

#[test]
fn indexed_enum_calls_keep_the_array_grant_in_the_caller() {
    coverage(
        "indexed_enum.lang",
        r#"
        enum View { I(&mut i64) }
        fn double(view: &mut View) -> void {
            match (move view) { View::I(n) => { **n *= 2; } }
        }
        fn choose() -> usize { 1 }
        fn main() -> void {
            let @a = 2;
            let @b = 3;
            {
                let @views = [View::I(&mut a), View::I(&mut b)];
                double(&mut views[0]);
                double(&mut views[choose()]);
            }
            if (a != 4 || b != 6) { abort(); }
        }
        "#,
    );
}
