//! Precise generator frame-state mobility regressions.
//!
//! These tests distinguish an inline self-borrow from an external lender, keep
//! per-yield frame states separate, and verify that completion cleanup is
//! observed once by the caller-visible summary.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as reject, checked, compile, run};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::analyze_main;

const SCRATCH: &str = "gen scratch_mut() -> &mut i64 {\n\
    let @scratch: [i64; 1] = [0];\n\
    let saved = &mut scratch;\n\
    yield &mut (*saved)[0];\n\
    drop saved;\n\
}\n";

const EXTERNAL: &str = r#"gen elements(xs: &mut [i64; 2]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 2) { yield &mut (*xs)[i]; i += 1; }
}"#;

fn assert_conflict(name: &str, source: &str, operation: &str) {
    let diagnostics = reject(name, source);
    let start = source.find(operation).unwrap();
    assert!(
        diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
                && d.primary.start as usize == start
        }),
        "{name} expected a conflict at {operation}, got {diagnostics:?}"
    );
}

#[test]
fn a_yielded_reborrow_keeps_its_lender_after_the_original_descriptor_drops() {
    let source = r#"
        import /fmt/raw as out;
        gen first(xs: &[i64; 2]) -> &i64 { yield &(*xs)[0]; }
        fn main() -> void {
            let xs: [i64; 2] = [3, 5];
            let parent = &xs;
            let @g = first(parent);
            drop parent;
            let item = next(&mut g);
            match (move item) {
                Option::Some(child) => out::write_i64(*child),
                Option::None => abort(),
            }
        }
    "#;
    assert_eq!(run("shared_yield.lang", source), b"3");
    // The external array owns the elements, so dropping the generator
    // cannot invalidate the yielded shared reference.
    let early = source.replace(
        "out::write_i64(*child)",
        "{ drop g; out::write_i64(*child); }",
    );
    assert_eq!(run("drop_source_cursor.lang", &early), b"3");

    let changed = source.replace(
        "out::write_i64(*child)",
        "{ drop xs; out::write_i64(*child); }",
    );
    let program = compile("destroy_lender.lang", &changed);
    let errors = analyze_main(&program, &AnalysisLimits::default()).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = &errors[0];
    assert_eq!(
        error.code,
        DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)
    );
    assert_eq!(
        program.sources.span_text(error.related[0].span),
        Some("&xs")
    );
}

#[test]
fn sibling_generators_yield_slices_of_their_own_input() {
    let source = r#"
        import /fmt/raw as out;
        gen part<T>(xs: &[T]) -> &[T] { yield &xs[..1]; }
        fn main() -> void {
            let @a = [1, 2];
            let b = [3, 4];
            let @left = part(&a[..]);
            let @right = part(&b[..]);
            match (left.next()) {
                Option::Some(xs) => { drop left; out::write_i64(xs[0]); },
                Option::None => abort(),
            }
            match (right.next()) {
                Option::Some(xs) => out::write_i64(xs[0]),
                Option::None => abort(),
            }
        }
    "#;
    assert_eq!(run("sibling_slices.lang", source), b"13");
    let invalid = source.replace("drop left;", "drop left; a[0] = 7;");
    assert_conflict("sibling_slice_lender.lang", &invalid, "a[0] = 7;");

    let shared = source
        .replace("xs: &[T]", "xs: &[T], other: &[T]")
        .replace("let @left", "let c = [5]; let @left")
        .replace("[..]);", "[..], &c[..]);");
    assert_eq!(run("one_shared_input.lang", &shared), b"13");
}

#[test]
fn collected_shared_subslices_outlive_the_frame_and_retain_the_input() {
    let source = r#"
        import /fmt/raw as out;
        import /iter;
        gen parts(xs: &[u8]) -> &[u8] { yield &xs[..1]; yield &xs[1..]; }
        fn main() -> void {
            let @data: Array<u8> = [65, 66];
            let fields = parts(&data[..]).collect();
            out::write_bytes(fields[0]);
            out::write_bytes(fields[1]);
            drop fields;
            data[0] = 42;
        }
    "#;
    assert_eq!(run("retained_subslices.lang", source), b"AB");
    for operation in ["drop data;", "data[0] = 42;"] {
        let invalid = source.replace("drop fields;\n            data[0] = 42;", operation);
        let errors = reject("invalidate_collected_input.lang", &invalid);
        let start = invalid.find(operation).unwrap();
        let span = start..start + operation.len();
        assert!(
            errors
                .iter()
                .any(|e| span.contains(&(e.primary.start as usize))),
            "{errors:?}"
        );
    }
}

#[test]
fn shared_yields_keep_frame_storage_and_exclusive_ancestors_protected() {
    for (definition, constructor) in [
        ("gen g() -> &i64 { let x = 7; yield &x; }", "g()"),
        (
            "gen g(xs: Array<u8>) -> &[u8] { yield &xs[..]; }",
            "g([1, 2])",
        ),
        (
            "gen g(xs: &mut [u8]) -> &[u8] { yield &xs[..]; xs[0] = 1; }",
            "g(&mut data[..])",
        ),
        (
            "gen inner() -> &i64 { let x = 7; yield &x; }
             gen g() -> &i64 { let @it = inner(); for (x in &mut it) { yield x; } }",
            "g()",
        ),
    ] {
        let source = format!(
            "{definition}
             fn main() -> void {{
                 let @data: Array<u8> = [1, 2];
                 let @it = {constructor};
                 let first = it.next();
                 let second = it.next();
                 drop first;
             }}"
        );
        let errors = reject("blocked_shared_resume.lang", &source);
        assert!(
            errors.iter().any(|e| {
                e.code == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)
                    && e.primary.start as usize == source.rfind("it.next()").unwrap()
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn adapter_borrow_blocks_direct_child_resume() {
    let source = r#"
        gen once() -> i64 { yield 7; }
        gen forward(g: &mut Frame<once>) -> i64 {
            for (n in &mut *g) { yield n; }
        }
        fn main() -> void {
            let @child = once();
            let @outer = forward(&mut child);
            let first = child.next();
            let second = outer.next();
        }
    "#;
    assert_conflict("borrowed_child.lang", source, "child.next()");
    let suspended = source.replace("let first", "let item = outer.next(); drop item; let first");
    assert_conflict("suspended_adapter.lang", &suspended, "child.next()");
    let released = suspended
        .replace("let first", "drop outer; let first")
        .replace("let second = outer.next();", "");
    run("released_child.lang", &released);
}

const PHASES: &str = r#"
    gen phases() -> i64 {
        let @n = 40;
        yield n;
        let saved = &mut n;
        yield *saved;
        drop saved;
    }
    fn step(g: &mut Frame<phases>) -> void {
        let item = next(&mut *g);
    }
"#;

#[test]
fn helper_resume_updates_the_callers_frame_state() {
    let source = format!(
        r#"{PHASES}
        fn main() -> void {{
            let @g = phases();
            step(&mut g);
            let @h = move g;
            step(&mut h);
            let finished = move h;
        }}
    "#
    );
    assert_conflict("helper_suspended.lang", &source, "move h");
    let direct = source.replace("step(&mut g);", "let first = g.next();");
    assert_conflict("mixed_resume.lang", &direct, "move h");
    let completed = source.replace("let finished", "step(&mut h); let finished");
    run("helper_completed.lang", &completed);
}

#[test]
fn helper_resume_tracks_a_frame_inside_a_borrowed_record() {
    let source = format!(
        r#"{PHASES}
        struct Holder {{ f: Frame<phases>; }}
        fn advance(h: &mut Holder) -> void {{ step(&mut (*h).f); }}
        fn main() -> void {{
            let @g = Holder {{ f: phases() }};
            advance(&mut g);
            advance(&mut g);
            let h = move g;
        }}
    "#
    );
    assert_conflict("record_suspended.lang", &source, "move g");
    let sibling = source
        .replace("let @g =", "let other = phases(); let @g =")
        .replace("let h =", "drop other; let h =");
    reject("record_after_sibling_drop.lang", &sibling);
    let completed = source.replace("let h =", "advance(&mut g); let h =");
    run("record_completed.lang", &completed);
}

#[test]
fn saved_borrows_belong_to_individual_frames() {
    let source = format!(
        r#"{PHASES}
        fn main() -> void {{
            let @g = phases();
            let @other = phases();
            step(&mut g);
            step(&mut g);
            step(&mut other);
            let h = move other;
        }}
    "#
    );
    run("movable_sibling.lang", &source);
    let finish_other = source.replace(
        "let h = move other;",
        "step(&mut other); step(&mut other); let h = move g;",
    );
    assert_conflict("completed_sibling.lang", &finish_other, "move g");
    let drop_other = source.replace("let h = move other;", "drop other; let h = move g;");
    assert_conflict("dropped_sibling.lang", &drop_other, "move g");
    let replace = source.replace("let h = move other;", "g = phases(); let h = move g;");
    run("replaced_frame.lang", &replace);
}

fn assert_saved_borrow(source: &str, operation: &str, code: CapabilityCode, origin: &str) {
    let program = compile("saved_borrow.lang", source);
    let errors = analyze_main(&program, &AnalysisLimits::default()).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = &errors[0];
    assert_eq!(error.code, DiagnosticCode::Capability(code), "{errors:?}");
    assert_eq!(program.sources.span_text(error.primary), Some(operation));
    assert_eq!(
        program.sources.span_text(error.related[0].span),
        Some(origin)
    );
}

#[test]
fn a_sibling_resume_cannot_replace_the_saved_borrow_origin() {
    let source = r#"
        gen pending() -> i64 {
            let @x = 1;
            let first = &mut x;
            yield *first;
            drop first;
            let @y = 2;
            let second = &mut y;
            yield *second;
            drop second;
        }
        fn main() -> void {
            let @g = pending();
            let @other = pending();
            CURRENT
            SIBLING
            let moved = move g;
        }
    "#;
    for (current, sibling, origin) in [
        (1, 2, "&mut x"),
        (2, 1, "&mut y"),
        (1, 3, "&mut x"),
        (2, 3, "&mut y"),
    ] {
        let source = source
            .replace("CURRENT", &"let _ = g.next();".repeat(current))
            .replace("SIBLING", &"let _ = other.next();".repeat(sibling));
        assert_saved_borrow(&source, "move g", CapabilityCode::ConflictingBorrow, origin);
    }
}

#[test]
fn unboxing_checks_only_the_selected_frames_saved_borrows() {
    for sibling in [
        "drop other;",
        "step(&mut other);",
        "step(&mut other); step(&mut other); step(&mut other);",
    ] {
        let source = format!(
            r#"{PHASES}
            fn main() -> void {{
                let @g = boxed(phases());
                let @other = phases();
                step(&mut *g);
                step(&mut *g);
                {sibling}
                let @h = move g;
                let moved = unbox(move h);
            }}
        "#
        );
        assert_saved_borrow(
            &source,
            "unbox(move h)",
            CapabilityCode::GeneratorBorrow,
            "&mut n",
        );
        run(
            "completed_box.lang",
            &source.replace("let moved", "step(&mut *h); let moved"),
        );
    }
    let unrelated = format!(
        r#"import /fmt/raw as out;
        {PHASES}
        fn main() -> void {{
            let @g = phases();
            step(&mut g);
            step(&mut g);
            let @other = boxed(phases());
            step(&mut *other);
            let moved = unbox(move other);
            let value = boxed(42);
            out::write_i64(unbox(move value));
        }}
    "#
    );
    assert_eq!(run("unrelated_box.lang", &unrelated), b"42");
}

#[test]
fn moving_a_record_keeps_the_state_of_its_boxed_frame() {
    let source = format!(
        r#"{PHASES}
        struct Record {{ frame: Box<Frame<phases>>; }}
        fn main() -> void {{
            let @record = Record {{ frame: boxed(phases()) }};
            step(&mut *record.frame);
            step(&mut *record.frame);
            let moved = move record;
            let @h = move moved.frame;
            let result = unbox(move h);
        }}
    "#
    );
    assert_saved_borrow(
        &source,
        "unbox(move h)",
        CapabilityCode::GeneratorBorrow,
        "&mut n",
    );
    run(
        "nested_box.lang",
        &source.replace("let result", "step(&mut *h); let result"),
    );
}

#[test]
fn array_elements_keep_independent_frame_states() {
    for ty in ["Array<Frame<phases>>", "[Frame<phases>; 2]"] {
        for count in 0..=3 {
            let resumes = "step(&mut frames[0]);".repeat(count);
            let source = format!(
                r#"{PHASES}
                fn main() -> void {{
                    let @frames: {ty} = [phases(), phases()];
                    {resumes}
                    step(&mut frames[1]);
                    step(&mut frames[1]);
                    let moved = move frames[0];
                }}
            "#
            );
            if count == 2 {
                assert_saved_borrow(
                    &source,
                    "move frames[0]",
                    CapabilityCode::ConflictingBorrow,
                    "&mut n",
                );
            } else {
                run("sibling_in_array.lang", &source);
            }
        }
    }
}

#[test]
fn forwarded_frame_resumes_at_its_saved_state() {
    let source = r#"
        fn id<T>(x: T) -> T { move x }
        gen mixed(n: i64) -> i64 {
            let @x = 0; yield 1;
            if (n > 0) { let saved = &mut x; yield *saved; drop saved; }
        }
        fn main() -> void {
            let @g = mixed(1); let a = next(&mut g); drop a;
            let @h = id(move g); let b = next(&mut h); drop b;
            let v = move h; drop v;
        }
    "#;
    reject("forward_suspended.lang", source);
    let completed = source.replace(
        "let v = move h;",
        "let c = next(&mut h); drop c; let v = move h;",
    );
    run("forward_completed.lang", &completed);
    let abort = source.replace("let saved = &mut x; yield *saved; drop saved;", "abort();");
    let analysis = analyze_main(
        &compile("forward_abort.lang", &abort),
        &AnalysisLimits::default(),
    )
    .unwrap();
    assert!(
        analysis
            .analysis
            .contexts
            .get(analysis.root)
            .unwrap()
            .may_abort
    );
}

#[test]
fn yielded_loan_survives_forwarding_and_handle_moves() {
    let prefix = format!(
        r#"{EXTERNAL}
        fn id<T>(x: T) -> T {{ move x }}
        fn main() -> void {{
            let @xs: [i64; 2] = [4, 5];
            let @a = array(); push(&mut a, elements(&mut xs));
            let @b = id(move a); let x = next(&mut b[0]); let @c = move b;"#
    );
    for operation in [
        "let y = next(&mut c[0]); drop y;",
        "clear(&mut c);",
        "drop c;",
    ] {
        reject(
            "live_array_item.lang",
            &format!("{prefix} {operation} drop x; }}"),
        );
    }
    run(
        "end_array_item.lang",
        &format!("{prefix} drop x; let y = next(&mut c[0]); drop y; drop c; }}"),
    );
    let source = format!("{SCRATCH} fn main() -> void {{ let @a = array(); push(&mut a, scratch_mut()); let item = next(&mut a[0]); drop item; let @b = move a; let next = next(&mut b[0]); drop next; drop b; }}");
    run("suspended_array_handle.lang", &source);
}

#[test]
fn captured_frames_retain_their_lenders() {
    let prefix = format!(
        r#"{EXTERNAL} fn main() -> void {{
        let @xs: [i64; 2] = [4, 5]; let g = elements(&mut xs);
        let @f = || with (frame = move g) {{ next(&mut frame) }};
        let a = f();"#
    );
    reject(
        "captured_reentry.lang",
        &format!("{prefix} let b = f(); drop b; drop a; }}"),
    );
    reject(
        "captured_drop.lang",
        &format!("{prefix} drop f; drop a; }}"),
    );
    run("captured_end.lang", &format!("{prefix} drop a; drop f; }}"));
    let pinned = format!("{SCRATCH} fn main() -> void {{ let g = scratch_mut(); let @f = || with (frame = move g) {{ let a = next(&mut frame); drop a; }}; f(); let h = move f; drop h; }}");
    reject("captured_pin.lang", &pinned);
}

#[test]
fn returned_array_element_keeps_its_backing_cell() {
    let source = r#"
        import /fmt/raw as out;
        fn first(a: &mut Array<i64>) -> &mut i64 { &mut a[0] }
        fn main() -> void {
            let @a: Array<i64> = [1, 2]; let r = first(&mut a); let @b = move a;
            *r = 9; out::write_i64(b[1]); drop r; out::write_i64(b[0]);
        }"#;
    assert_eq!(run("returned_element.lang", source), b"29");
    reject(
        "returned_element_alias.lang",
        &source.replace("out::write_i64(b[1]);", "out::write_i64(b[0]);"),
    );
}

#[test]
fn scratch_internal_borrow_blocks_inline_movement_after_item_drop() {
    let text = format!(
        "{SCRATCH}\
         fn main() -> void {{\n\
             let @g = scratch_mut();\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let @h = move g;\n\
             drop h;\n\
         }}\n"
    );
    reject("scratch_inline_suspended.lang", &text);
}

#[test]
fn scratch_box_handle_move_and_unbox_follow_payload_addresses() {
    let handle = format!(
        "{SCRATCH}\
         fn main() -> void {{\n\
             let @b = boxed(scratch_mut());\n\
             let a = next(&mut *b);\n\
             drop a;\n\
             let @c = move b;\n\
             drop c;\n\
         }}\n"
    );
    checked("scratch_box_handle.lang", &handle);

    let unbox = format!(
        "{SCRATCH}\
         fn main() -> void {{\n\
             let @b = boxed(scratch_mut());\n\
             let a = next(&mut *b);\n\
             drop a;\n\
             let h = unbox(move b);\n\
             drop h;\n\
         }}\n"
    );
    reject("scratch_unbox_suspended.lang", &unbox);
}

#[test]
fn scratch_completed_inline_frame_moves_and_runs() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {SCRATCH}\
         fn main() -> void {{\n\
             let @g = scratch_mut();\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let b = next(&mut g);\n\
             drop b;\n\
             let @h = move g;\n\
             drop h;\n\
             out::write_i64(7);\n\
         }}\n"
    );
    assert_eq!(run("scratch_completed_move.lang", &text), b"7");
}

const EACH_MUT: &str = "gen each_mut(xs: &mut [u8]) -> &mut u8 {\n\
    let @i: usize = 0;\n\
    while (i < len(&*xs)) {\n\
        yield &mut (*xs)[i];\n\
        i += 1;\n\
    }\n\
}\n";

#[test]
fn external_lender_only_frame_moves_between_yields() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {EACH_MUT}\
         fn main() -> void {{\n\
             let @values: [u8; 3] = [1, 2, 3];\n\
             let @g = each_mut(&mut values[..]);\n\
             let a = next(&mut g);\n\
             match (move a) {{ Option::Some(v) => {{ out::write_i64((*v) as i64); *v += 10; }}, Option::None => {{}} }}\n\
             let @h = move g;\n\
             let b = next(&mut h);\n\
             match (move b) {{ Option::Some(v) => {{ out::write_i64((*v) as i64); *v += 10; }}, Option::None => {{}} }}\n\
             let c = next(&mut h);\n\
             match (move c) {{ Option::Some(v) => {{ out::write_i64((*v) as i64); *v += 10; }}, Option::None => {{}} }}\n\
             drop h;\n\
             out::write_i64((values[0] as i64) + (values[1] as i64) + (values[2] as i64));\n\
         }}\n"
    );
    assert_eq!(run("external_lender_move.lang", &text), b"12336");
}

#[test]
fn external_lender_box_handle_and_unbox_are_allowed_while_suspended() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {EACH_MUT}\
         fn main() -> void {{\n\
             let @values: [u8; 3] = [4, 5, 6];\n\
             let @b = boxed(each_mut(&mut values[..]));\n\
             let a = next(&mut *b);\n\
             drop a;\n\
             let @c = move b;\n\
             let @d = unbox(move c);\n\
             let e = next(&mut d);\n\
             match (move e) {{ Option::Some(v) => {{ out::write_i64((*v) as i64); }}, Option::None => {{}} }}\n\
             drop d;\n\
         }}\n"
    );
    assert_eq!(run("external_lender_box.lang", &text), b"5");
}

const MIXED: &str = "gen mixed(n: i64) -> i64 {\n\
    let @x = 0;\n\
    yield 1;\n\
    if (n > 0) {\n\
        let saved = &mut x;\n\
        yield *saved;\n\
        drop saved;\n\
    }\n\
}\n";

#[test]
fn mixed_generator_moves_in_states_without_a_self_borrow() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {MIXED}\
         fn main() -> void {{\n\
             let @g = mixed(1);\n\
             let a = next(&mut g);\n\
             match (move a) {{ Option::Some(v) => {{ out::write_i64(v); }}, Option::None => {{}} }}\n\
             let @h = move g;\n\
             let b = next(&mut h);\n\
             match (move b) {{ Option::Some(v) => {{ out::write_i64(v); }}, Option::None => {{}} }}\n\
             let c = next(&mut h);\n\
             drop c;\n\
             let @i = move h;\n\
             drop i;\n\
         }}\n"
    );
    assert_eq!(run("mixed_initial_state_move.lang", &text), b"10");
    // The match has already consumed b, including when its item is Copy.
    let dropped = text.replace("let c = next", "drop b;\nlet c = next");
    let diagnostics = reject("mixed_drop_after_match.lang", &dropped);
    assert!(diagnostics.iter().any(|d| {
        d.code == DiagnosticCode::Capability(CapabilityCode::UseAfterMove)
            && d.primary.start as usize == dropped.find("drop b;").unwrap() + 5
    }));
}

#[test]
fn mixed_generator_rejects_a_move_from_the_self_borrowing_yield_state() {
    let text = format!(
        "{MIXED}\
         fn main() -> void {{\n\
             let @g = mixed(1);\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let b = next(&mut g);\n\
             drop b;\n\
             let @h = move g;\n\
             drop h;\n\
         }}\n"
    );
    reject("mixed_self_borrow_move.lang", &text);
}

#[test]
fn mixed_generator_completion_cleanup_is_observable_once() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {MIXED}\
         fn main() -> void {{\n\
             let @g = mixed(1);\n\
             let a0 = next(&mut g);\n\
             let a1 = next(&mut g);\n\
             let a2 = next(&mut g);\n\
             let a3 = next(&mut g);\n\
             match (move a2) {{ Option::Some(v) => {{ out::write_i64(v + 100); }}, Option::None => {{ out::write_i64(-1); }} }}\n\
             match (move a3) {{ Option::Some(v) => {{ out::write_i64(v + 100); }}, Option::None => {{ out::write_i64(-1); }} }}\n\
             drop a0;\n\
             drop a1;\n\
             let @h = move g;\n\
             drop h;\n\
         }}\n"
    );
    assert_eq!(run("mixed_completed_repeat.lang", &text), b"-1-1");
}

#[test]
fn generator_mobility_analysis_is_deterministic_and_limited() {
    let source = format!(
        "{EACH_MUT}\
         fn main() -> void {{\n\
             let @values: [u8; 3] = [1, 2, 3];\n\
             let @g = each_mut(&mut values[..]);\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let @h = move g;\n\
             let b = next(&mut h);\n\
             drop b;\n\
             drop h;\n\
         }}\n"
    );
    let program = compile("mobility_deterministic.lang", &source);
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

    let limits = AnalysisLimits {
        max_work_items: 0,
        ..AnalysisLimits::default()
    };
    let diagnostics = analyze_main(&program, &limits)
        .expect_err("a zero work-item budget must report incompleteness");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn external_yield_allows_the_suspended_move_while_the_item_is_live() {
    let text = format!(
        "{EACH_MUT}\
         fn main() -> void {{\n\
             let @values: [u8; 3] = [1, 2, 3];\n\
             let @g = each_mut(&mut values[..]);\n\
             let a = next(&mut g);\n\
             let @h = move g;\n\
             drop a;\n\
             drop h;\n\
         }}\n"
    );
    checked("external_yield_move_live.lang", &text);
}

#[test]
fn external_yield_allows_reentry_after_the_item_is_dropped() {
    let text = format!(
        "import /fmt/raw as out;\n\
         {EACH_MUT}\
         fn main() -> void {{\n\
             let @values: [u8; 3] = [7, 8, 9];\n\
             let @g = each_mut(&mut values[..]);\n\
             let a = next(&mut g);\n\
             drop a;\n\
             let @h = move g;\n\
             let b = next(&mut h);\n\
             match (move b) {{ Option::Some(v) => {{ out::write_i64((*v) as i64); }}, Option::None => {{}} }}\n\
             drop h;\n\
         }}\n"
    );
    assert_eq!(run("external_yield_reentry_after_drop.lang", &text), b"8");
}

#[test]
fn early_return_before_a_later_yield_completes_once() {
    let text = "import /fmt/raw as out;\n\
        import /unwrap;\ngen early(stop: bool) -> i64 {\n\
        if (stop) { return; }\n\
        yield 5;\n\
    }\n\
    fn main() -> void {\n\
        let @g = early(true);\n\
        let a = next(&mut g);\n\
        let b = next(&mut g);\n\
        out::write_i64((move a).unwrap_or(-1));\n\
        out::write_i64((move b).unwrap_or(-1));\n\
        let @h = move g;\n\
        drop h;\n\
    }\n";
    assert_eq!(run("early_return_completion.lang", text), b"-1-1");
}
#[test]
fn a_completed_counted_loop_releases_its_self_borrow() {
    for count in 0..=3 {
        let resumes = "{ let r = next(&mut frame); drop r; }".repeat(count + 1);
        let source = format!(
            "gen counter() -> i64 {{
                let @a: [i64; 1] = [7];
                let saved = &mut a[0];
                let bound = {count};
                let @i: i64 = 0;
                while (i < bound) {{ *saved += 1; yield *saved; i += 1; }}
             }}
             fn main() -> void {{
                let @frame = counter();
                {resumes}
                let moved = move frame;
                drop moved;
             }}"
        );
        run("completed_counter.lang", &source);
    }
}
