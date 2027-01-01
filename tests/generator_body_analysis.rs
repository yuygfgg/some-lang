//! Generator-body tabulation regressions.
//!
//! These tests pin the integration between a generator body's suspension and
//! completion exits and the caller-visible constructor/resume summaries:
//!
//! - the prepared frame schema maps every body local into the frame;
//! - suspension exits carry the body state and completion exits are explicit;
//! - `Some` maps yielded dependencies onto the caller frame and child loan;
//! - `None` performs completion cleanup and records `FrameCompleted`;
//! - invalid body transfers propagate as a checked rejection;
//! - late suspension/completion growth refreshes existing resume sites.

#[path = "support/program.rs"]
pub mod program;

use program::{body_id, capability_rejection as reject, checked, compile, prepare_all, run};
use some_lang::analysis::{AnalysisLimits, MayFact, MustFact};
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::analyze_main;

const COUNTER: &str = "gen counter(n: i64) -> i64 {\n\
    let @i: i64 = 0;\n\
    while (i < n) { yield i; i += 1; }\n\
}\n";

fn counter_main() -> String {
    format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(2);\n\
             let a0 = next(&mut g);\n\
             let a1 = next(&mut g);\n\
             let a2 = next(&mut g);\n\
             drop a0;\n\
             drop a1;\n\
             drop a2;\n\
             drop g;\n\
         }}\n"
    )
}

const SCRATCH: &str = "gen scratch_mut() -> &mut i64 {\n\
    let @scratch: [i64; 1] = [0];\n\
    let saved = &mut scratch;\n\
    yield &mut (*saved)[0];\n\
}\n";

#[test]
fn counter_frame_schema_is_complete_and_suspension_and_completion_exits_exist() {
    let program = compile("generator_frame_schema.lang", &counter_main());
    let prepared = prepare_all(&program);
    let generator = body_id(&program, "counter");
    let prepared_generator = prepared.get(generator).expect("generator prepared shape");
    let frame = prepared_generator
        .shape
        .generator_frame_schema()
        .expect("generator frame schema");
    let body = program
        .bodies
        .iter()
        .find(|body| body.id == generator)
        .expect("generator body");
    assert_eq!(frame.locals.len(), body.iter_locals().count());
    for (local, slot) in &frame.locals {
        assert_eq!(
            prepared_generator.shape.direct_local_slot(*local),
            Some(*slot)
        );
    }
    assert_ne!(frame.yielded_slot, prepared_generator.return_slot);

    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    assert!(
        !data.suspensions.is_empty(),
        "yield states must be tabulated"
    );
    assert!(
        data.generator_completed.is_some(),
        "completion must be an exit"
    );
    for suspension in data.suspensions.values() {
        assert!(suspension.yielded_slot.is_some());
    }
}

#[test]
fn frame_suspension_states_join_across_loop_iterations() {
    let program = compile("generator_suspension_join.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    // One static yield site is one frame state, even though the backedge can
    // reach it with different local values.
    assert_eq!(data.suspensions.len(), 1);
    let suspension = data.suspensions.values().next().expect("suspension state");
    assert!(suspension
        .state
        .iter()
        .any(|(_, base)| base.must().is_some_and(|must| !must.is_empty())));
}

#[test]
fn moving_a_suspended_inline_frame_is_rejected() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = next(&mut g);\n\
        let @h = move g;\n\
        drop h;\n\
        drop a;\n\
    }\n";
    reject("generator_bodies_move_suspended.lang", text);
}

#[test]
fn resuming_after_the_yielded_item_is_dropped_is_accepted() {
    let text = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = next(&mut g);\n\
        drop a;\n\
        let b = next(&mut g);\n\
        drop b;\n\
        drop g;\n\
    }\n";
    checked("generator_bodies_resume_after_drop.lang", text);
}

#[test]
fn completion_cleanup_ends_internal_loans_and_records_completed() {
    let program = compile("generator_bodies_completion.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator body context");
    let completed = data.generator_completed.as_ref().expect("completion state");
    // The counter body owns no borrow, so the post-cleanup completion state has
    // no live body-created loans left.
    assert!(!completed.iter().any(|(_, base)| {
        base.may()
            .is_some_and(|may| may.iter().any(|fact| matches!(fact, MayFact::LiveLoan(_))))
    }));

    let main = body_id(&program, "main");
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    assert!(main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            base.must().is_some_and(|must| {
                must.iter()
                    .any(|fact| matches!(fact, MustFact::FrameCompleted(_)))
            })
        })
    }));
}

#[test]
fn use_after_move_inside_a_generator_body_is_rejected() {
    let text = "gen bad(n: i64) -> i64 {\n\
        let @x: Array<i64> = array::<i64>();\n\
        push(&mut x, n);\n\
        let @y = move x;\n\
        push(&mut x, n);\n\
        drop y;\n\
        yield 0;\n\
    }\n\
    fn main() -> void {\n\
        let @g = bad(1);\n\
        let a = next(&mut g);\n\
        drop a;\n\
        drop g;\n\
    }\n";
    reject("generator_bodies_use_after_move.lang", text);
}

#[test]
fn contradictory_borrows_inside_a_generator_body_are_rejected() {
    let text = "gen bad(n: i64) -> &mut i64 {\n\
        let @x: i64 = n;\n\
        let a = &mut x;\n\
        let b = &mut x;\n\
        yield move a;\n\
        let _ = move b;\n\
    }\n\
    fn main() -> void {\n\
        let @g = bad(1);\n\
        let a = next(&mut g);\n\
        drop a;\n\
        drop g;\n\
    }\n";
    reject("generator_bodies_borrow_conflict.lang", text);
}

#[test]
fn yielded_reference_dependencies_target_the_caller_frame() {
    let program = compile(
        "generator_bodies_yielded_frame.lang",
        &format!(
            "{SCRATCH}fn main() -> void {{\n\
             let @g = scratch_mut();\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let b = next(&mut g);\n\
             drop b;\n\
             drop g;\n\
         }}\n"
        ),
    );
    let prepared = prepare_all(&program);
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let main = body_id(&program, "main");
    let main_body = program.bodies.iter().find(|body| body.id == main).unwrap();
    let main_shape = prepared.get(main).expect("main shape");
    let mut resume_point = None;
    for (block, basic_block) in main_body.iter_blocks() {
        if let some_lang::mir::TerminatorKind::Call {
            target: some_lang::mir::CallTarget::GeneratorResume { .. },
            ..
        } = &basic_block.terminator.kind
        {
            resume_point = Some(some_lang::ids::ProgramPoint::new(
                block,
                u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
            ));
            break;
        }
    }
    let point = resume_point.expect("resume point");
    let yielded = main_shape.shape.resume_loan(point).expect("yielded loan");
    let frame_storage: Vec<_> = main_body
        .iter_locals()
        .filter(|(_, declaration)| {
            matches!(
                program.types.get(declaration.ty),
                Some(some_lang::types::TypeKind::GeneratorFrame { .. })
            )
        })
        .filter_map(|(local, _)| main_shape.shape.direct_local_slot(local))
        .flat_map(|slot| main_shape.shape.frame_storage_roles(slot).iter().copied())
        .collect();
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    let targeted = main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            let Some(may) = base.may() else {
                return false;
            };
            may.contains(&MayFact::live_loan(yielded))
                && frame_storage
                    .iter()
                    .any(|storage| may.contains(&MayFact::needs_address(yielded, *storage)))
        })
    });
    assert!(
        targeted,
        "the per-resume yielded loan must carry the frame address dependency"
    );
}

#[test]
fn scratch_self_borrow_blocks_movement_but_completion_allows_it() {
    let moving = "gen scratch_mut() -> &mut i64 {\n\
        let @scratch: [i64; 1] = [0];\n\
        let saved = &mut scratch;\n\
        yield &mut (*saved)[0];\n\
        drop saved;\n\
    }\n\
    fn main() -> void {\n\
        let @g = scratch_mut();\n\
        let a = next(&mut g);\n\
        drop a;\n\
        let b = next(&mut g);\n\
        match (move b) {\n\
            Option::Some(v) => { drop v; },\n\
            Option::None => { let @h = move g; drop h; },\n\
        }\n\
    }\n";
    checked("generator_bodies_scratch_completed_move.lang", moving);
}

#[test]
fn small_cells_and_pair_bodies_are_accepted() {
    let cells = "gen each_mut(v: &mut [i64; 2]) -> &mut i64 {\n\
        let @i: usize = 0;\n\
        while (i < 2) {\n\
            yield &mut (*v)[i];\n\
            i += 1;\n\
        }\n\
    }\n\
    fn main() -> void {\n\
        let @values: [i64; 2] = [1, 2];\n\
        let @g = each_mut(&mut values);\n\
        let a = next(&mut g);\n\
        drop a;\n\
        let b = next(&mut g);\n\
        drop b;\n\
        let done = next(&mut g);\n\
        drop done;\n\
        drop g;\n\
    }\n";
    checked("generator_bodies_cells.lang", cells);

    let pair = "gen pair(left: &mut i64, right: &mut i64) -> (&mut i64, &mut i64) {\n\
        yield (move left, move right);\n\
    }\n\
    fn main() -> void {\n\
        let @a: i64 = 1;\n\
        let @b: i64 = 2;\n\
        let @g = pair(&mut a, &mut b);\n\
        let item = next(&mut g);\n\
        drop item;\n\
        let done = next(&mut g);\n\
        drop done;\n\
        drop g;\n\
    }\n";
    checked("generator_bodies_pair.lang", pair);
}

#[test]
fn a_callback_can_forward_a_loan_from_another_generator() {
    let source = r#"
        import /fmt/raw as out;
        gen biases() -> &mut i64 {
            let @n = 1;
            yield &mut n;
            yield &mut n;
        }
        gen pairs<G>(g: &mut G, @step: fn(&mut G) -> Option<&mut i64>) -> (i64, &mut i64) {
            while (true) {
                match (step(&mut *g)) {
                    Option::Some(p) => { yield (10, move p); },
                    Option::None => { break; },
                }
            }
        }
        fn main() -> void {
            let @inner = biases();
            let @outer = pairs(&mut inner, |g| next(move g));
            for ((value, bias) in &mut outer) {
                out::write_i64(value + *bias);
                *bias += 1;
            }
        }
    "#;
    assert_eq!(run("forwarded_pair.lang", source), b"1112");
}

#[test]
fn a_forwarded_item_keeps_its_storage_and_restoration_obligation() {
    let source = r#"
        gen cells() -> &mut i64 {
            let @n = 1;
            yield &mut n;
            yield &mut n;
        }
        gen relay() -> &mut i64 {
            let @g = cells();
            for (p in &mut g) { yield move p; }
        }
        fn main() -> void {
            let @g = relay();
            for (p in &mut g) {
                let q = &mut *p;
                *q += 1;
                drop q;
                let old = move *p; *p = old;
            }
        }
    "#;
    run("forwarded_cell.lang", source);
    let restored = "let old = move *p; *p = old;";
    run(
        "replaced_yield.lang",
        &source.replace(restored, "drop *p; *p = 1;"),
    );
    for invalid in [
        source
            .replace("let @g = relay();", "let @g = cells();")
            .replace("*p = old;", ""),
        source.replace("*p = old;", ""),
        source.replace(restored, "if (*p == 2) { drop *p; }"),
    ] {
        let diagnostics = reject("vacant_yield.lang", &invalid);
        assert!(
            diagnostics.iter().any(|error| {
                error.code == DiagnosticCode::Capability(CapabilityCode::VacancyViolation)
            }),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn a_forwarded_field_reborrow_still_excludes_overlapping_writes() {
    let source = r#"
        gen pair() -> &mut (i64, i64) {
            let @value = (1, 2);
            yield &mut value;
        }
        gen relay() -> &mut (i64, i64) {
            let @g = pair();
            for (p in &mut g) { yield move p; }
        }
        fn main() -> void {
            let @g = relay();
            for (p in &mut g) {
                let first = &mut (*p).0;
                *first += 1;
                drop first;
                (*p).1 += (*p).0;
            }
        }
    "#;
    run("forwarded_fields.lang", source);
    let overlap = source.replace("*first += 1;", "(*p).0 = 0; *first += 1;");
    reject("forwarded_alias.lang", &overlap);
    let missing = source.replace("(*p).1 += (*p).0;", "drop (*p).1; (*p).0 = 0;");
    reject("forwarded_missing_field.lang", &missing);
}

#[test]
fn simultaneous_yields_from_one_body_keep_distinct_values() {
    let source = r#"
        import /fmt/raw as out;
        gen cells() -> &mut i64 {
            let @cell = 1;
            yield &mut cell;
            yield &mut cell;
        }
        gen relay() -> &mut i64 {
            let @inner = cells();
            for (r in &mut inner) { yield &mut *r; }
        }
        fn main() -> void {
            let @left = CONSTRUCTOR();
            let @right = CONSTRUCTOR();
            for (p in &mut left) {
                for (q in &mut right) {
                    BODY
                }
            }
        }
    "#;
    let modify = "let r = &mut *p; *q += 1; *r += *q; out::write_i64(*r);";
    let missing = "let x = move *p; *q = x; out::write_i64(*p);";
    for constructor in ["cells", "relay"] {
        let source = source.replace("CONSTRUCTOR", constructor);
        assert_eq!(
            run("sibling_yields.lang", &source.replace("BODY", modify)),
            b"36"
        );
        let errors = reject(
            "sibling_cannot_restore.lang",
            &source.replace("BODY", missing),
        );
        assert!(errors.iter().any(|error|
            error.code == DiagnosticCode::Capability(CapabilityCode::UseAfterMove)),
            "{errors:?}");
    }
}

#[test]
fn moving_one_yielded_payload_keeps_the_other_tuple_field_readable() {
    let source = r#"
        gen cell(n: i64) -> &mut i64 {
            let @value = n;
            yield &mut value;
        }
        fn main() -> void {
            let @left = cell(1);
            let @right = cell(2);
            match ((next(&mut left), next(&mut right))) {
                (Option::Some(x), Option::Some(y)) => {
                    *x += *y;
                    if (*x != 3 || *y != 2) { abort(); }
                },
                _ => abort(),
            }
        }
    "#;
    run("sibling_payloads.lang", source);
}

#[test]
fn a_live_yield_only_blocks_its_own_frame() {
    let source = r#"
        gen item() -> &mut i64 {
            let @pair = (1, 2);
            yield &mut pair.1;
        }
        fn main() -> void {
            let @left = item();
            let @right = item();
            let a = next(&mut left);
            let b = next(&mut right);
            drop b;
            drop right;
            drop a;
        }
    "#;
    run("drop_sibling.lang", source);
    for op in ["drop left;", "let _ = next(&mut left);"] {
        let diagnostics = reject("live_frame.lang", &source.replace("drop right;", op));
        assert!(
            diagnostics
                .iter()
                .any(|error| error.code
                    == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn a_child_kept_in_the_frame_still_suspends_a_yielded_parent() {
    let source = r#"
        gen cell() -> &mut i64 {
            let @n = 1;
            let parent = &mut n;
            let child = BORROW;
            yield move parent;
            let value = *child;
        }
        fn main() -> void {
            let @g = cell();
            for (p in &mut g) { *p += 1; }
        }
    "#;
    for borrow in ["&mut *parent", "&*parent"] {
        let errors = reject("suspended_parent.lang", &source.replace("BORROW", borrow));
        assert!(
            errors
                .iter()
                .any(|error| error.code
                    == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)),
            "{errors:?}"
        );
    }
}

fn paired_frames(generator: &str, operation: &str) -> String {
    let template = r#"
        GENERATOR
        gen zip<T, G>(
            left: &mut G, right: &mut G,
            @first: fn(&mut G) -> Option<&mut T>,
            @second: fn(&mut G) -> Option<&mut T>,
        ) -> (&mut T, &mut T) {
            while (true) {
                match ((first(&mut *left), second(&mut *right))) {
                    (Option::Some(x), Option::Some(y)) => { yield (move x, move y); },
                    _ => { break; },
                }
            }
        }
        fn main() -> void {
            let @left = cells();
            let @right = cells();
            let @both = zip(&mut left, &mut right, |g| next(move g), |g| next(move g));
            match (next(&mut both)) {
                Option::Some((x, y)) => { OPERATION },
                Option::None => abort(),
            }
        }
    "#;
    template
        .replace("GENERATOR", generator)
        .replace("OPERATION", operation)
}

#[test]
fn two_callbacks_lend_independent_elements_from_the_same_generator_body() {
    for definition in [
        "let @n = 1; yield &mut n;",
        "let @a = [1, 2]; yield &mut a[0];",
        "let @a: [i64; 2] = [1, 2]; let r = &mut a; yield &mut (*r)[1];",
        "let @a = [1, 2]; for (i in 0..2) { yield &mut a[i]; }",
    ] {
        let generator = format!("gen cells() -> &mut i64 {{ {definition} }}");
        let valid = paired_frames(&generator, "let r = &mut *x; *y += 1; *r += *y;");
        run("paired_lenders.lang", &valid);
        let invalid = paired_frames(&generator, "let v = move *x; *y = v; let n = *x;");
        reject("paired_wrong_target.lang", &invalid);
    }
}

#[test]
fn a_copied_reference_field_protects_the_original_lender_across_an_adapter() {
    let generator = r#"
        gen cells() -> &mut (i64, &i64) {
            let n = 5;
            let @pair = (1, &n);
            yield &mut pair;
        }
    "#;
    let source = paired_frames(
        generator,
        r#"
        (*x).0 += (*y).0;
        let saved = (*x).1;
        drop x;
        drop y;
        drop both;
        drop right;
        let n = *saved;
    "#,
    );
    run("copied_reference.lang", &source);
    let invalid = source.replace("drop right;", "drop left;");
    reject("destroy_lender.lang", &invalid);
    let invalid = source.replace("drop both;", "let _ = next(&mut both); drop both;");
    reject("resume_with_reference.lang", &invalid);
}

#[test]
fn a_yielded_array_must_have_its_moved_element_restored() {
    let source = r#"
        gen arrays() -> &mut Array<i64> {
            let @a = [1, 2];
            yield &mut a;
            yield &mut a;
        }
        fn main() -> void {
            let @g = arrays();
            for (p in &mut g) {
                let value = move (*p)[0];
                (*p)[0] = value;
            }
        }
    "#;
    run("restored_array.lang", source);
    for replacement in ["", "(*p)[1] = value;"] {
        let invalid = source.replace("(*p)[0] = value;", replacement);
        let errors = reject("vacant_array.lang", &invalid);
        assert!(
            errors
                .iter()
                .any(|error| error.code
                    == DiagnosticCode::Capability(CapabilityCode::VacancyViolation)),
            "{errors:?}"
        );
    }
}

#[test]
fn moving_an_array_handle_keeps_the_lent_element_in_place() {
    let source = r#"
        gen cell() -> &mut i64 { let @a = [1, 2]; yield &mut a[0]; }
        fn main() -> void {
            let @g = cell();
            let item = next(&mut g);
            let other = move g;
            drop item; drop other;
        }
    "#;
    run("move_array_owner.lang", source);
    reject(
        "destroy_array_owner.lang",
        &source.replace("drop item; drop other;", "drop other; drop item;"),
    );
    reject(
        "move_inline_cell.lang",
        &source.replace("let @a =", "let @a: [i64; 2] ="),
    );
}

#[test]
fn late_exits_are_visible_to_existing_resume_sites() {
    let program = compile("generator_bodies_late_exits.lang", &counter_main());
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let generator = body_id(&program, "counter");
    let (_, data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == generator)
        .expect("generator context");
    assert!(!data.suspensions.is_empty());
    assert!(data.generator_completed.is_some());
    // The main context reached the resume continuation after both the Some and
    // None exits became available.
    let main = body_id(&program, "main");
    let (_, main_data) = report
        .analysis
        .contexts
        .iter()
        .find(|(_, data)| data.key().body == main)
        .expect("main context");
    assert!(!main_data.bad);
    assert!(main_data.nodes.values().any(|state| {
        state.iter().any(|(_, base)| {
            base.may()
                .is_some_and(|may| may.iter().any(|fact| matches!(fact, MayFact::LiveLoan(_))))
        })
    }));
}

#[test]
fn generator_body_analysis_is_deterministic() {
    let program = compile("generator_bodies_deterministic.lang", &counter_main());
    let first = analyze_main(&program, &AnalysisLimits::default()).expect("first analysis");
    let second = analyze_main(&program, &AnalysisLimits::default()).expect("second analysis");
    assert_eq!(first.root, second.root);
    assert_eq!(first.analysis.roots, second.analysis.roots);
    assert_eq!(
        first.analysis.processed_items,
        second.analysis.processed_items
    );
    assert_eq!(
        format!("{:?}", first.analysis.contexts),
        format!("{:?}", second.analysis.contexts)
    );
}

#[test]
fn counter_body_still_runs() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(3);\n\
             let a0 = next(&mut g);\n\
             let a1 = next(&mut g);\n\
             let a2 = next(&mut g);\n\
             let a3 = next(&mut g);\n\
             match (move a3) {{ Option::Some(v) => {{ out::write_i64(v); }}, Option::None => {{ out::write_i64(-1); }} }}\n\
             drop a0;\n\
             drop a1;\n\
             drop a2;\n\
             drop g;\n\
         }}\n"
    );
    assert_eq!(run("generator_bodies_counter_run.lang", &text), b"-1");
}
