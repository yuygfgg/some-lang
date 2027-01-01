//! The checker proposes a local edit only for a supported, unresolved fact.

#[path = "support/program.rs"]
pub mod program;

use some_lang::{
    analysis::AnalysisLimits,
    diagnostic::{CheckOutcome, Diagnostic, Requirement},
    driver::{analyze_main, compile_source, run_cli, EXIT_SOURCE_REJECTED},
    mir::AssumptionKind,
    source::SourceMap,
};

const PAIR: &str = r#"
fn distinct(i: usize, j: usize) -> bool { i != j }
fn edit(a: &mut [i64], i: usize, j: usize) -> void {
    if (!distinct(i, j)) { return; }
    let x = &mut a[i];
    let y = &mut a[j];
    *x += 3;
    *y += 7;
}
fn main() -> void {
    let @a = [10, 20];
    edit(&mut a[..], 0, 1);
    if (a[0] + a[1] != 40) { abort(); }
}
"#;

const TRIPLE: &str = r#"
fn separate(i: usize, j: usize, k: usize) -> bool { i != k && j != k }
fn edit(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
    if (i == j) { return; }
    if (!separate(i, j, k)) { return; }
    let x = &mut a[i];
    let y = &mut a[j];
    let z = &mut a[k];
    *x += 1;
    *y += 2;
    *z += 4;
}
fn main() -> void {
    let @a = [0, 0, 0];
    edit(&mut a[..], 0, 1, 2);
    if (a[0] != 1 || a[1] != 2 || a[2] != 4) { abort(); }
}
"#;

fn rejected(source: &str, code: &str) -> (SourceMap, Diagnostic) {
    let program = program::compile("claim.lang", source);
    let mut errors = analyze_main(&program, &AnalysisLimits::default()).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = errors.pop().unwrap();
    assert_eq!(error.code.code(), code, "{error:?}");
    (program.sources, error)
}

fn apply_edit(source: &str, error: &Diagnostic) -> String {
    let suggestion = error.suggestion.as_ref().unwrap();
    let mut edited = source.to_owned();
    edited.replace_range(
        suggestion.span.start as usize..suggestion.span.end as usize,
        &suggestion.replacement,
    );
    edited
}

fn selections(first: &str, second: &str) -> String {
    format!(
        "fn distinct(i: usize, j: usize) -> bool {{ i != j }}
         fn select(i: usize, j: usize) -> void {{
            if (!distinct(i, j)) {{ return; }}
            let @a = [3, 7];
            let first = {first};
            let second = {second};
            drop second;
            drop first;
         }}
         fn main() -> void {{ select(0, 1); select(1, 1); }}"
    )
}

#[test]
fn one_element_check_needs_no_name_and_preserves_the_access_mode() {
    for access in ["a[j]", "move a[j]", "move (a[j])", "&a[j]", "&mut a[j]"] {
        let source = selections("move a[i]", access);
        let (sources, error) = rejected(&source, "C007");
        let check = error.evidence.as_deref().unwrap();
        assert_eq!(check.outcome, CheckOutcome::Unproven);
        let Requirement::ElementInitialized {
            previous: Some(index),
        } = check.requirement
        else {
            panic!("{access}: {error:?}");
        };
        assert_eq!(sources.span_text(index), Some("i"));
        let suggestion = error.suggestion.as_ref().unwrap();
        assert_eq!(suggestion.kind, AssumptionKind::Initialized);
        assert_eq!(sources.span_text(suggestion.span), Some(access));
        assert_eq!(
            suggestion.replacement,
            format!("unsafe {{ assume_initialized({access}) }}")
        );
        assert_eq!(suggestion.previews.len(), 1);
        assert!(suggestion.previews[0].bindings.is_empty());
        assert_eq!(suggestion.previews[0].other_failing_operations, 0);
        let plain = error.render_plain(&sources);
        assert!(plain.contains("could not prove that the selected element is initialized"));
        assert!(error
            .related
            .iter()
            .any(|r| sources.span_text(r.span) == Some("move a[i]")));
        assert_eq!(plain.matches("  = preview:").count(), 1);
        assert!(plain.contains(&suggestion.replacement), "{plain}");
        program::run("initialized.lang", &apply_edit(&source, &error));
    }
}

#[test]
fn the_vacancy_witness_follows_the_slice_offset_to_the_earlier_operation() {
    let source = r#"
        fn main() -> void {
            let @a = [3, 5, 7, 11];
            let outer = &mut a[1..];
            let inner = &mut outer[1..];
            TAKE
            drop inner;
            drop outer;
            let x = READ;
        }
    "#;
    for (take, label) in [
        ("drop inner[0];", "value dropped here"),
        ("let old = move inner[0];", "value moved here"),
    ] {
        for (read, code) in [
            ("a[2]", "C007"),
            ("unsafe { assume_initialized(a[2]) }", "C018"),
        ] {
            let input = source.replace("TAKE", take).replace("READ", read);
            let (sources, error) = rejected(&input, code);
            assert!(
                error.related.iter().any(|r| {
                    r.label == label
                        && sources
                            .span_text(r.span)
                            .is_some_and(|s| s.contains("inner[0]"))
                }),
                "{error:?}"
            );
            assert!(error.suggestion.is_none());
        }
    }
}

#[test]
fn a_direct_read_or_move_can_require_separation_without_adding_a_borrow() {
    for access in ["a[j]", "move a[j]"] {
        let source = selections("&mut a[i]", access);
        let (sources, error) = rejected(&source, "C008");
        let suggestion = error.suggestion.as_ref().unwrap();
        assert_eq!(sources.span_text(suggestion.span), Some(access));
        assert_eq!(
            suggestion.replacement,
            format!("unsafe {{ assume_disjoint(first, {access}) }}")
        );
        assert_eq!(suggestion.previews[0].other_failing_operations, 0);
        program::run("disjoint.lang", &apply_edit(&source, &error));
    }
}

#[test]
fn a_preview_must_resolve_both_questions_at_the_same_selection() {
    let source = r#"
        fn distinct(i: usize, j: usize, k: usize) -> bool {
            i != j && j != k && i != k
        }
        fn select(i: usize, j: usize, k: usize) -> void {
            if (!distinct(i, j, k)) { return; }
            let @a = [3, 7, 11];
            let x = &mut a[i];
            let old = unsafe { assume_disjoint(x, move a[j]) };
            let y = ACCESS;
            drop y;
            *x += old;
        }
        fn main() -> void { select(0, 1, 2); }
    "#;
    for access in ["a[k]", "move a[k]", "&a[k]", "&mut a[k]"] {
        let input = source.replace("ACCESS", access);
        let (_, error) = rejected(&input, "C007");
        let edit = error.suggestion.as_ref().unwrap();
        assert_eq!(edit.kind, AssumptionKind::Initialized);
        assert_eq!(edit.additional.len(), 1);
        assert_eq!(edit.additional[0].kind, AssumptionKind::Disjoint);
        assert_eq!(edit.additional[0].bindings[0].name, "x");
        assert_eq!(
            edit.replacement,
            format!("unsafe {{ assume_disjoint(x, assume_initialized({access})) }}")
        );
        assert_eq!(edit.previews[0].other_failing_operations, 0);
        program::run("two_checks.lang", &apply_edit(&input, &error));

        for (outer, inner, code) in [
            ("assume_initialized", "assume_disjoint(x, ", "C008"),
            ("assume_disjoint", "assume_initialized(", "C007"),
        ] {
            let anchor = if outer == "assume_disjoint" {
                "x, "
            } else {
                ""
            };
            let partial =
                source.replace("ACCESS", &format!("unsafe {{ {outer}({anchor}{access}) }}"));
            let (_, error) = rejected(&partial, code);
            let edit = error.suggestion.as_ref().unwrap();
            assert_eq!(edit.replacement, format!("{inner}{access})"));
            program::run("second_claim.lang", &apply_edit(&partial, &error));
        }
    }
    let repeated = source.replace("ACCESS", "a[i]");
    let (_, error) = rejected(&repeated, "C007");
    assert!(error.suggestion.is_none());
}

#[test]
fn a_missing_claim_can_be_inserted_into_a_target_or_separation_call() {
    let source = r#"
        fn distinct(i: usize, j: usize) -> bool { i != j }
        fn edit(v: usize, i: usize, j: usize) -> void {
            let @a = [1, 3, 5]; let @b = [1, 3, 5];
            let views = [&mut a[1..], &mut b[1..]];
            let s = move views[v];
            if (v == 0 && distinct(i, j)) {
                let x = unsafe { assume_target(a, &mut s[i]) };
                let y = unsafe { PARTIAL };
                *x += *y;
                if (*x != 8) { abort(); }
            }
        }
        fn main() -> void { edit(0, 0, 1); edit(1, 0, 1); }
    "#;
    for (outer, code, inner) in [
        (
            "assume_target(a, &mut s[j])",
            "C008",
            "assume_disjoint(x, &mut s[j])",
        ),
        (
            "assume_disjoint(x, &mut s[j])",
            "C001",
            "assume_target(<owner>, &mut s[j])",
        ),
    ] {
        let input = source.replace("PARTIAL", outer);
        let (map, error) = rejected(&input, code);
        let edit = error.suggestion.as_ref().unwrap();
        assert_eq!(map.span_text(edit.span), Some("&mut s[j]"));
        assert_eq!(edit.replacement, inner);
        let complete = apply_edit(&input, &error).replace("<owner>", "a");
        program::run("target_and_separation.lang", &complete);
        let checked = program::checked("target_and_separation.lang", &complete);
        some_lang::lean::compare(&checked, 10_000).unwrap();
    }
}

#[test]
fn edits_do_not_hide_repeated_accesses_or_change_infix_grouping() {
    let source = selections("move a[i]", "a[j] + a[j]");
    let (_, error) = rejected(&source, "C007");
    let suggestion = error.suggestion.as_ref().unwrap();
    assert_eq!(
        suggestion.replacement,
        "(unsafe { assume_initialized(a[j]) })"
    );
    assert_eq!(suggestion.previews[0].other_failing_operations, 1);
    let first_edit = apply_edit(&source, &error);
    let (_, later) = rejected(&first_edit, "C007");
    assert!(later.primary.start > error.primary.start);
    program::run("two_reads.lang", &apply_edit(&first_edit, &later));
}

#[test]
fn no_edit_for_an_invalid_access_or_synthesized_read() {
    for (first, code) in [("move a[i]", "C007"), ("&mut a[i]", "C008")] {
        for access in ["a[i]", "move a[i]"] {
            let (sources, error) = rejected(&selections(first, access), code);
            assert!(error.suggestion.is_none(), "{error:?}");
            assert_eq!(
                error.evidence.as_ref().unwrap().outcome,
                CheckOutcome::Violated
            );
            if code == "C007" {
                assert!(error
                    .render_plain(&sources)
                    .contains("the selected element is uninitialized"));
            }
        }
        let compound =
            selections(first, "a[j]").replace("let second = a[j];", "a[j] += 1; let second = 0;");
        let (_, error) = rejected(&compound, code);
        assert!(error.suggestion.is_none(), "{error:?}");
        assert!(
            error
                .notes
                .iter()
                .any(|n| n.contains("borrow the destination")),
            "{error:?}"
        );
    }
}

#[test]
fn assignments_report_the_missing_selection_without_replacing_the_write() {
    for operator in ["=", "+="] {
        let source = selections("&mut a[i]", "a[j]").replace(
            "let second = a[j];",
            &format!("a[j] {operator} 4; let second = 0;"),
        );
        let (_, error) = rejected(&source, "C008");
        assert!(
            matches!(&error.evidence.as_ref().unwrap().requirement,
            Requirement::Disjoint { anchors } if anchors.len() == 1),
            "{error:?}"
        );
        assert!(error
            .notes
            .iter()
            .any(|n| n.contains("borrow the destination")));
        assert!(error.suggestion.is_none());
        let explicit = source.replace("a[j]", "*unsafe { assume_disjoint(first, &mut a[j]) }");
        program::run("explicit_write.lang", &explicit);

        let source = format!(
            "fn edit(i: usize) -> void {{
                let @a = [1]; let @b = [2];
                let slices = [&mut a[..], &mut b[..]];
                let s = move slices[i];
                if (i == 0) {{ s[0] {operator} 4; }}
             }}
             fn main() -> void {{ edit(0); edit(1); }}"
        );
        let (_, error) = rejected(&source, "C001");
        assert!(
            matches!(&error.evidence.as_ref().unwrap().requirement,
            Requirement::Target { candidates } if candidates.len() == 2),
            "{error:?}"
        );
        assert!(error
            .notes
            .iter()
            .any(|n| n.contains("borrow the destination")));
        assert!(error.suggestion.is_none());
        let explicit = source.replace("s[0]", "*unsafe { assume_target(a, &mut s[0]) }");
        program::run("explicit_target.lang", &explicit);
    }
}

#[test]
fn an_element_suggestion_needs_a_visible_callee_and_an_editable_expression() {
    let source = selections("move a[i]", "a[j]");
    let shadowed = source.replace("let second =", "let assume_initialized = 0; let second =");
    let declared = format!("fn assume_initialized(x: i64) -> i64 {{ x }} {source}");
    let generated = format!(
        "import /meta as m; {}",
        selections("move a[i]", r#"@(|f| m::replace(m::text("a[j]"))) {}"#)
    );
    for input in [shadowed, declared, generated] {
        let (_, error) = rejected(&input, "C007");
        assert!(error.suggestion.is_none(), "{input}: {error:?}");
    }
}

#[test]
fn separation_points_to_the_binding_and_replays_the_exact_edit() {
    let (sources, error) = rejected(PAIR, "C008");
    let evidence = error.evidence.as_deref().unwrap();
    assert_eq!(evidence.outcome, CheckOutcome::Unproven);
    let Requirement::Disjoint { anchors } = &evidence.requirement else {
        panic!("{evidence:?}");
    };
    assert_eq!(anchors.len(), 1);
    assert_eq!(sources.span_text(anchors[0]), Some("x"));
    let suggestion = error.suggestion.as_deref().unwrap();
    assert_eq!(suggestion.kind, AssumptionKind::Disjoint);
    assert_eq!(suggestion.span, error.primary);
    assert_eq!(sources.span_text(suggestion.span), Some("&mut a[j]"));
    assert_eq!(suggestion.previews[0].bindings[0].declaration, anchors[0]);
    assert_eq!(suggestion.previews[0].other_failing_operations, 0);
    assert_eq!(
        suggestion.replacement,
        "unsafe { assume_disjoint(x, &mut a[j]) }"
    );
    let plain = error.render_plain(&sources);
    assert!(plain.contains(&suggestion.replacement), "{plain}");
    assert!(error.render_ariadne(&sources).contains("assume_disjoint"));

    program::run("edited.lang", &apply_edit(PAIR, &error));
    program::run("safe.lang", &PAIR.replace("!distinct(i, j)", "i == j"));
}

#[test]
fn the_third_borrow_needs_one_edit_and_one_replay_for_both_comparisons() {
    let (sources, error) = rejected(TRIPLE, "C008");
    let evidence = error.evidence.as_deref().unwrap();
    assert_eq!(evidence.outcome, CheckOutcome::Unproven);
    let Requirement::Disjoint { anchors } = &evidence.requirement else {
        panic!("{evidence:?}");
    };
    let suggestion = error.suggestion.as_ref().unwrap();
    assert_eq!(suggestion.previews.len(), 1);
    let preview = &suggestion.previews[0];
    assert_eq!(preview.other_failing_operations, 0);
    assert_eq!(preview.bindings.len(), 2);
    assert_eq!(anchors.len(), 2);
    for (i, name) in ["x", "y"].into_iter().enumerate() {
        assert_eq!(sources.span_text(anchors[i]), Some(name));
        assert_eq!(preview.bindings[i].declaration, anchors[i]);
        assert_eq!(preview.bindings[i].name, name);
    }
    assert_eq!(sources.span_text(suggestion.span), Some("&mut a[k]"));
    assert_eq!(
        suggestion.replacement,
        "unsafe { assume_disjoint(x, y, &mut a[k]) }"
    );
    let plain = error.render_plain(&sources);
    assert!(plain.contains(&suggestion.replacement), "{plain}");
    assert_eq!(plain.matches("  = preview:").count(), 1);
    program::run("triple.lang", &apply_edit(TRIPLE, &error));
}

#[test]
fn a_partial_claim_reports_only_the_missing_comparison() {
    for (claimed, missing) in [("x", "y"), ("y", "x")] {
        let partial = format!("unsafe {{ assume_disjoint({claimed}, &mut a[k]) }}");
        let (sources, error) = rejected(&TRIPLE.replace("&mut a[k]", &partial), "C008");
        let Requirement::Disjoint { anchors } = &error.evidence.as_deref().unwrap().requirement
        else {
            panic!("{error:?}");
        };
        assert_eq!(anchors.len(), 1);
        assert_eq!(sources.span_text(anchors[0]), Some(missing));
        assert!(
            error
                .notes
                .iter()
                .any(|note| note.contains(&format!("`{missing}`"))),
            "{error:?}"
        );
        assert!(error.suggestion.is_none(), "{error:?}");
    }
}

#[test]
fn replay_reports_a_later_error_without_suppressing_it() {
    let source = PAIR.replace("*x += 3;", "drop x; *x += 3;");
    let (_, error) = rejected(&source, "C008");
    let suggestion = error.suggestion.unwrap();
    assert_eq!(suggestion.previews[0].other_failing_operations, 1);
    let edited = source.replace("&mut a[j]", &suggestion.replacement);
    let (_, later) = rejected(&edited, "C006");
    assert!(later.suggestion.is_none());
}

#[test]
fn no_suggestion_for_known_overlap_or_an_unusable_holder() {
    let same = PAIR.replace("&mut a[j]", "&mut a[i]");
    let (_, error) = rejected(&same, "C008");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
    assert!(error.suggestion.is_none());

    let known = TRIPLE.replace("&mut a[k]", "&mut a[j]");
    let shadowed = TRIPLE
        .replace(
            "let z = &mut a[k];",
            "{ let y = 4; let z = &mut a[k]; *z += y; }",
        )
        .replace("*z += 4;", "");
    let copied = PAIR
        .replace(
            "let x = &mut a[i];",
            "let x = &a[i]; let other = &a[i]; let copy = other;",
        )
        .replace("*x += 3;", "*y += *x + *other + *copy;");
    for source in [known, shadowed, copied] {
        let (_, error) = rejected(&source, "C008");
        assert!(error.suggestion.is_none(), "{source}: {error:?}");
    }
}

#[test]
fn the_old_shared_borrows_can_overlap_each_other() {
    let source = PAIR
        .replace("let x = &mut a[i];", "let x = &a[i]; let other = &a[i];")
        .replace("*x += 3;", "*y += *x + *other;")
        .replace("!= 40", "!= 57");
    let (_, error) = rejected(&source, "C008");
    assert_eq!(
        error.suggestion.as_ref().unwrap().replacement,
        "unsafe { assume_disjoint(x, other, &mut a[j]) }"
    );
    program::run("shared.lang", &apply_edit(&source, &error));
}

#[test]
fn nine_required_comparisons_still_use_one_replay() {
    let names: Vec<_> = (0..9).map(|n| format!("p{n}")).collect();
    let borrows: String = names
        .iter()
        .map(|name| format!("let {name} = &a[i]; "))
        .collect();
    let drops: String = names.iter().map(|name| format!("drop {name}; ")).collect();
    let source = PAIR
        .replace("let x = &mut a[i];", &borrows)
        .replace("*x += 3;", &drops)
        .replace("*y += 7;", "*y += 10;");
    let (_, error) = rejected(&source, "C008");
    let suggestion = error.suggestion.as_ref().unwrap();
    assert_eq!(suggestion.previews.len(), 1);
    assert_eq!(suggestion.previews[0].bindings.len(), names.len());
    assert_eq!(
        suggestion.replacement,
        format!(
            "unsafe {{ assume_disjoint({}, &mut a[j]) }}",
            names.join(", ")
        )
    );
    program::run("many.lang", &apply_edit(&source, &error));
}

#[test]
fn the_same_element_in_one_loop_iteration_never_gets_a_separation_edit() {
    let source = r#"
        fn increment(x: &mut i64) -> void { *x += 1; }
        fn main() -> void {
            let @rows = [1, 2];
            for (i in 0..len(&rows[..])) {
                let held = &rows[i];
                increment(&mut rows[i]);
                drop held;
            }
        }
    "#;
    let (_, error) = rejected(source, "C008");
    assert!(error.suggestion.is_none(), "{error:?}");
}

#[test]
fn an_open_end_cannot_exclude_a_cell_selected_by_the_other_borrow() {
    for (first, second) in [("..k + 1", "k.."), ("k..", "..k + 1")] {
        let source = format!(
            "fn compare(k: usize) -> void {{
                let @a = [1, 2, 3];
                let first = &mut a[{first}];
                let second = &mut a[{second}];
                drop first;
                drop second;
            }}
            fn main() -> void {{ compare(1); }}"
        );
        let (_, error) = rejected(&source, "C008");
        assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
        assert!(error.suggestion.is_none());
    }
}

#[test]
fn an_empty_range_can_still_be_disjoint_from_an_open_range() {
    let source = r#"
        fn empty(k: usize) -> bool { k == 0 }
        fn compare(a: &mut [i64], k: usize) -> void {
            if (!empty(k)) { return; }
            let prefix = &mut a[..k];
            let all = &mut a[..];
            drop prefix;
            drop all;
        }
        fn main() -> void { let @a = [3, 4]; compare(&mut a[..], 0); }
    "#;
    let (_, error) = rejected(source, "C008");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unproven);
    let suggestion = error.suggestion.unwrap();
    let edited = source.replace(
        "let all = &mut a[..]",
        &format!("let all = {}", suggestion.replacement),
    );
    program::run("empty.lang", &edited);
}

#[test]
fn suggestions_use_the_visible_binding_at_the_access() {
    for input in [
        PAIR.replace("let y =", "{ let x = 0; drop x; } let y ="),
        PAIR.replace("*y += 7;", "*y += 7; { let x = 0; drop x; }"),
        PAIR.replace("let x =", "let x = 1; { let x =")
            .replace("*y += 7;", "*y += 7; } drop x;"),
    ] {
        let (sources, error) = rejected(&input, "C008");
        let edit = error.suggestion.as_ref().unwrap();
        let first = &edit.previews[0].bindings[0];
        assert_eq!(sources.span_text(first.declaration), Some("x"));
        assert_eq!(
            first.declaration.start as usize,
            input.find("x = &mut").unwrap()
        );
        program::run("restored_name.lang", &apply_edit(&input, &error));
    }
}

#[test]
fn ambiguous_names_and_generated_expressions_never_offer_an_edit() {
    let shadowed = PAIR
        .replace(
            "let y = &mut a[j];",
            "{ let x = 3; let y = &mut a[j]; *y += x; }",
        )
        .replace("*y += 7;", "");
    let declared = format!("fn assume_disjoint() -> void {{}} {PAIR}");
    let interface = format!("interface<T> fn assume_disjoint(a: T) -> T; {PAIR}");
    let overloaded = format!(
        "fn assume_disjoint(a: i64) -> i64 = .get {{ a }}
         fn assume_disjoint(b: bool) -> i64 = .get {{ 2 }}
         {PAIR}"
    );
    let generated = format!(
        "import /meta as m; {}",
        PAIR.replace("&mut a[j]", r#"@(|f| m::replace(m::text("&mut a[j]"))) {}"#)
    );
    for source in [shadowed, declared, interface, overloaded, generated] {
        let (_, error) = rejected(&source, "C008");
        assert!(error.suggestion.is_none(), "{source}: {error:?}");
    }
}

#[test]
fn only_unqualified_imports_shadow_a_suggested_callee() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("entry.lang");
    let path = entry.to_str().unwrap();
    std::fs::write(
        dir.path().join("helper.lang"),
        "export fn assume_disjoint() -> void {}",
    )
    .unwrap();
    for (import, available) in [("import ./helper;", false), ("import ./helper as h;", true)] {
        let source = format!("{import} {PAIR}");
        let program = program::compile(path, &source);
        let errors = analyze_main(&program, &AnalysisLimits::default()).unwrap_err();
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].suggestion.is_some(), available, "{errors:?}");
        if available {
            program::run(path, &apply_edit(&source, &errors[0]));
        }
    }
}

#[test]
fn a_suggested_callee_must_not_resolve_to_a_closure_capture() {
    let source = r#"
        fn main() -> void {
            let edit = |a: &mut [i64], i: usize, j: usize| {
                let x = &mut a[i];
                let y = &mut a[j];
                *x += *y;
            };
            let @a = [3, 4];
            edit(&mut a[..], 0, 1);
        }
    "#;
    let outer = source.replace("let edit", "let assume_disjoint = |n: i64| n; let edit");
    let explicit = source.replace("j: usize|", "j: usize| with (assume_disjoint: i64 = 1)");
    for shadowed in [outer, explicit] {
        let (_, error) = rejected(&shadowed, "C008");
        assert!(error.suggestion.is_none(), "{error:?}");
    }

    let unrelated = source.replace("let x =", "{ let assume_disjoint = 0; } let x =");
    let (_, error) = rejected(&unrelated, "C008");
    program::run("closure.lang", &apply_edit(&unrelated, &error));
}

#[test]
fn edits_preserve_adjacent_keywords_and_infix_calls() {
    let generator = r#"
        gen edit(a: &mut [i64], i: usize, j: usize) -> &mut i64 {
            let x = &mut a[i];
            yield&mut a[j];
            *x += 2;
        }
        fn main() -> void {
            let @a = [3, 4];
            let @g = edit(&mut a[..], 0, 1);
            for (v in &mut g) { *v += 2; }
        }
    "#;
    let vacant = r#"
        fn act(vacant p: &mut i64) -> Result<void, void> { *p += 1; Result::Ok(()) }
        fn edit(a: &mut [i64], i: usize, j: usize) -> void {
            let x = &mut a[i];
            let _ = act(vacant&mut a[j]);
            *x += 2;
        }
        fn main() -> void { let @a = [3, 4]; edit(&mut a[..], 0, 1); }
    "#;
    let infix = r#"
        fn act(p: &mut i64, n: i64) -> void { *p += n; }
        fn edit(a: &mut [i64], i: usize, j: usize) -> void {
            let x = &mut a[i];
            &mut a[j] `act` *x;
        }
        fn main() -> void { let @a = [3, 4]; edit(&mut a[..], 0, 1); }
    "#;
    let operator = r#"
        impl add(p: &mut i64, n: i64) -> void { *p += n; }
        fn edit(a: &mut [i64], i: usize, j: usize) -> void {
            let x = &mut a[i];
            &mut a[j] + (*x);
        }
        fn main() -> void { let @a = [3, 4]; edit(&mut a[..], 0, 1); }
    "#;
    for source in [generator, vacant, infix, operator] {
        let (_, error) = rejected(source, "C008");
        program::run("tokens.lang", &apply_edit(source, &error));
    }
}

#[test]
fn even_one_verbatim_splice_can_depend_on_the_original_text() {
    let transform = r#"@(|f| {
        if (len(m::bytes(f)) > 20) { m::replace(m::text("0")) }
        else { m::keep() }
    }) { &mut a[j] }"#;
    let input = format!(
        "import /meta as m; {}",
        PAIR.replace("&mut a[j]", transform)
    );
    let (sources, error) = rejected(&input, "C008");
    assert_eq!(sources.span_text(error.primary), Some("&mut a[j]"));
    assert!(error.suggestion.is_none(), "{error:?}");

    let unrelated = format!(
        "import /meta as m; {}",
        PAIR.replace("i != j", "@(|f| m::keep()) { i != j }")
    );
    let (_, error) = rejected(&unrelated, "C008");
    program::run("unrelated.lang", &apply_edit(&unrelated, &error));
}

#[test]
fn a_copied_expression_cannot_receive_two_incompatible_previews() {
    let transform = r#"@(|f| {
        let @code = m::text("if (j == 0) { ");
        m::emit(&mut code, f);
        m::emit(&mut code, " } else { ");
        m::emit(&mut code, f);
        m::emit(&mut code, " }");
        m::replace(move code)
    }) { &mut a[j] }"#;
    let source = format!(
        "import /meta as m; {}",
        PAIR.replace("&mut a[j]", transform)
    );
    let (sources, error) = rejected(&source, "C008");
    assert_eq!(sources.span_text(error.primary), Some("&mut a[j]"));
    assert!(error.suggestion.is_none(), "{error:?}");
}

#[test]
fn a_contradicted_claim_points_to_the_whole_assumption() {
    let claim = "assume_disjoint(x, &mut a[i])";
    let source = PAIR.replace("&mut a[j]", &format!("unsafe {{ {claim} }}"));
    let (sources, error) = rejected(&source, "C018");
    assert_eq!(sources.span_text(error.primary), Some(claim));
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
    assert!(error.suggestion.is_none());
}

#[test]
fn a_missing_handle_is_not_a_choice_of_target() {
    let (_, error) = rejected(
        "fn main() -> void { let @a = boxed(boxed(1)); let x = &mut *a; drop *x; **x = 3; }",
        "C001",
    );
    assert!(error.suggestion.is_none());
}

const TARGET: &str = r#"
fn update(i: usize) -> void {
    let @a = [3];
    let @b = [7];
    let slices = [&mut a[..], &mut b[..]];
    let s = move slices[i];
    if (i == 0) {
        let z = &mut s[0];
        drop s;
        drop slices;
        b[0] = 22;
        *z = 5;
    }
}
fn main() -> void { update(0); update(1); }
"#;

#[test]
fn a_target_suggestion_preserves_the_subslice_and_its_offset() {
    for access in ["&s[1..]", "&mut s[1..]"] {
        let input = TARGET
            .replace("[3]", "[3, 4]")
            .replace("[7]", "[7, 8]")
            .replace("&mut s[0]", access)
            .replace("b[0] = 22;", "b[1] = 22;")
            .replace("*z = 5;", "if (z[0] != 4) { abort(); }");
        let (sources, error) = rejected(&input, "C001");
        let suggestion = error.suggestion.as_ref().unwrap();
        assert_eq!(sources.span_text(suggestion.span), Some(access));
        assert_eq!(
            suggestion.replacement,
            format!("unsafe {{ assume_target(<owner>, {access}) }}")
        );
        assert_eq!(suggestion.previews.len(), 2);
        let edited = apply_edit(&input, &error).replace("<owner>", "a");
        program::run("target_subslice.lang", &edited);
    }
}

#[test]
fn a_target_preview_never_selects_the_owner_that_makes_the_error_disappear() {
    for (input, remaining) in [
        (TARGET.to_owned(), [0, 1]),
        (TARGET.replace("b[0] = 22", "a[0] = 22"), [1, 0]),
    ] {
        let (sources, error) = rejected(&input, "C001");
        let evidence = error.evidence.as_deref().unwrap();
        assert_eq!(evidence.outcome, CheckOutcome::Unresolved);
        let Requirement::Target { candidates } = &evidence.requirement else {
            panic!("{evidence:?}");
        };
        let names: Vec<_> = candidates
            .iter()
            .map(|&span| sources.span_text(span))
            .collect();
        assert_eq!(names, [Some("a"), Some("b")]);
        let suggestion = error.suggestion.unwrap();
        assert_eq!(suggestion.kind, AssumptionKind::Target);
        assert_eq!(
            suggestion.replacement,
            "unsafe { assume_target(<owner>, &mut s[0]) }"
        );
        assert_eq!(suggestion.previews.len(), 2);
        for (i, preview) in suggestion.previews.iter().enumerate() {
            assert_eq!(preview.bindings.len(), 1);
            assert_eq!(preview.bindings[0].declaration, candidates[i]);
            assert_eq!(preview.other_failing_operations, remaining[i]);
        }
    }
    let edited = TARGET.replace("&mut s[0]", "unsafe { assume_target(a, &mut s[0]) }");
    program::run("target.lang", &edited);
}

#[test]
fn target_edits_require_visible_names_and_an_explicit_source_borrow() {
    let shadowed = TARGET.replace("let z =", "let a = 1; let z =");
    let declared = format!("fn assume_target() -> void {{}} {TARGET}");
    let captured = TARGET
        .replace(
            "fn update(i: usize) -> void {",
            "fn main() -> void { let assume_target = |n: i64| n; let update = |i: usize| {",
        )
        .replace("fn main() -> void { update(0);", "; update(0);");
    let generated = format!(
        "import /meta as m; {}",
        TARGET.replace("&mut s[0]", r#"@(|f| m::replace(m::text("&mut s[0]"))) {}"#)
    );
    for source in [shadowed, declared, captured, generated] {
        let (_, error) = rejected(&source, "C001");
        assert!(
            matches!(
                error.evidence.as_ref().map(|c| &c.requirement),
                Some(Requirement::Target { .. })
            ),
            "{error:?}"
        );
        assert!(error.suggestion.is_none(), "{source}: {error:?}");
    }
}

#[test]
fn unsupported_destructor_effects_have_no_assumption() {
    let source = r#"
        struct G { target: &mut fn() -> void; }
        fn first() -> void {}
        fn second() -> void {}
        drop(g: &mut G) { *(*g).target = second; }
        fn main() -> void {
            let @f: fn() -> void = first;
            let @a = array::<G>();
            push(&mut a, G { target: &mut f });
            clear(&mut a);
            f();
        }
    "#;
    let (sources, error) = rejected(source, "I003");
    let evidence = error.evidence.as_ref().unwrap();
    assert_eq!(evidence.requirement, Requirement::Transfer);
    assert_eq!(evidence.outcome, CheckOutcome::Unsupported);
    assert_eq!(sources.span_text(error.primary), Some("clear(&mut a)"));
    assert!(error.suggestion.is_none());
}

#[test]
fn a_preview_budget_cannot_truncate_the_set_of_possible_owners() {
    let source = r#"
        fn visit(i: usize) -> void {
            let @a = [1]; let @b = [2]; let @c = [3];
            let @d = [4]; let @e = [5]; let @f = [6];
            let @g = [7]; let @h = [8]; let @k = [9];
            let slices = [&mut a[..], &mut b[..], &mut c[..],
                          &mut d[..], &mut e[..], &mut f[..],
                          &mut g[..], &mut h[..], &mut k[..]];
            let s = move slices[i];
            let p = &mut s[0];
            *p += 1;
        }
        fn main() -> void { visit(0); visit(1); }
    "#;
    let (_, error) = rejected(source, "C001");
    assert!(error.suggestion.is_none());
    let Requirement::Target { candidates } = error.evidence.unwrap().requirement else {
        panic!("expected complete candidate evidence");
    };
    assert_eq!(candidates.len(), 9);
    assert!(error.notes.iter().any(|note| note.contains("and 5 more")));
}

#[test]
fn a_saved_destination_reports_the_requirement_before_analysis() {
    let errors = compile_source(
        "saved.lang",
        "fn shift(a: &mut Array<i64>) -> i64 { remove(a, 0) }
         fn main() -> void { let @a = [1, 2]; a[0] = shift(&mut a); }",
    )
    .unwrap_err();
    let error = &errors[0];
    assert_eq!(error.code.code(), "C009");
    assert_eq!(
        error.evidence.as_ref().unwrap().requirement,
        Requirement::AddressStable
    );
    assert!(error.suggestion.is_none());
}

#[test]
fn cli_rejection_includes_the_conditional_edit_and_keeps_exit_status() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("example.lang");
    std::fs::write(&file, PAIR).unwrap();
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check", file.to_str().unwrap()]
            .into_iter()
            .map(str::to_owned),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let rendered = outcome.render(&sources);
    assert_eq!(rendered.matches("error[C008]").count(), 1);
    assert_eq!(rendered.matches("unsafe { assume_disjoint(").count(), 1);
    assert!(rendered.contains("disjoint while both borrows are live"));
    assert!(rendered.contains("does not verify the assumption"));
}
