//! Local claims discharge one question. All subsequent operations still use
//! the ordinary transfer, including cleanups and accesses in the caller.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CheckOutcome, Diagnostic, Requirement};
use some_lang::driver::analyze_main;
use some_lang::mir::AssumptionKind;

fn rejected(source: &str, code: &str) -> Diagnostic {
    let errors = program::capability_rejection("local_claim.lang", source);
    errors
        .iter()
        .find(|e| e.code.code() == code)
        .unwrap_or_else(|| panic!("expected {code} for {source}, got {errors:?}"))
        .clone()
}

const PAIR: &str = r#"
    fn distinct(i: usize, j: usize) -> bool { i != j }
    fn pair<T>(a: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {
        if (!distinct(i, j)) { abort(); }
        let first = &mut a[i];
        let second = unsafe { assume_disjoint(first, &mut a[j]) };
        (move first, move second)
    }
    fn main() -> void {
        let @a = [1, 2, 3];
        let (x, y) = pair(&mut a[1..], 0, 1);
        *x += 10;
        *y += 20;
        if (a[1] != 12 || a[2] != 23) { abort(); }
    }
"#;

#[test]
fn a_safe_caller_inherits_the_loans_but_no_general_separation_fact() {
    program::run("pair.lang", PAIR);
    let inline = PAIR.replace("let @a =", "let @a: [i64; 3] =");
    program::run("inline.lang", &inline);
    for (edit, code) in [
        ("a[1] = 0;", "C008"),
        ("drop a;", "C002"),
        ("push(&mut a, 4);", "C008"),
        ("drop x;", "C006"),
    ] {
        let source = PAIR.replace("*x += 10;", &format!("{edit} *x += 10;"));
        let error = rejected(&source, code);
        assert!(error.suggestion.is_none(), "{error:?}");
    }
    let third = PAIR.replace(
        "(move first, move second)",
        "let third = unsafe { assume_disjoint(second, &mut a[i]) };
         drop third; (move first, move second)",
    );
    rejected(&third, "C008");
}

fn edit(body: &str) -> String {
    format!(
        "fn edit(a: &mut [i64], i: usize, j: usize) -> void {{ {body} }}
             fn main() -> void {{ let @a = [3, 4, 5]; edit(&mut a[..], 0, 1); }}"
    )
}

#[test]
fn the_claim_tracks_the_live_holder_after_operand_evaluation() {
    let moved = edit(
        "let first = &mut a[i]; let next = move first;
         let y = unsafe { assume_disjoint(next, &mut a[j]) };
         *y += *next;",
    );
    program::run("moved.lang", &moved);
    let changed_index = edit(
        "let @k = i; let first = &mut a[k]; k = j;
         let y = unsafe { assume_disjoint(first, &mut a[k]) };
         *y += *first;",
    );
    program::run("changed.lang", &changed_index);
    for invalid in [
        moved.replace("disjoint(next,", "disjoint(first,"),
        edit(
            "let x = &mut a[i]; drop x;
              let y = unsafe { assume_disjoint(x, &mut a[j]) }; *y = 5;",
        ),
        edit(
            "let x = &mut a[i];
              let y = unsafe { assume_disjoint(x, &mut a[{ drop x; j }]) }; *y = 5;",
        ),
        edit(
            "let x = &a[i]; let copy = x;
              let y = unsafe { assume_disjoint(x, &mut a[j]) }; *y += *x + *copy;",
        ),
        edit(
            "let other = [1, 2]; let x = &other[i];
              let y = unsafe { assume_disjoint(x, &mut a[j]) }; *y += *x;",
        ),
    ] {
        let error = rejected(&invalid, "C018");
        assert!(error.suggestion.is_none());
        assert!(matches!(
            error.evidence.as_deref().map(|e| &e.requirement),
            Some(Requirement::Assumption {
                kind: AssumptionKind::Disjoint
            })
        ));
    }
}

#[test]
fn a_claim_only_answers_the_named_comparisons() {
    let source = r#"
        fn distinct(i: usize, j: usize, k: usize) -> bool {
            i != j && i != k && j != k
        }
        fn three<T>(a: &mut [T], i: usize, j: usize, k: usize) -> (&mut T, &mut T, &mut T) {
            if (!distinct(i, j, k)) { abort(); }
            let x = &mut a[i];
            let y = unsafe { assume_disjoint(x, &mut a[j]) };
            let z = unsafe { assume_disjoint(x, y, &mut a[k]) };
            (move x, move y, move z)
        }
        fn main() -> void {
            let @a = [1, 2, 3, 4, 5];
            let (head, tail) = split_at(&mut a[..], 1);
            let (x, y, z) = three(move tail, 2, 0, 1);
            head[0] += *x;
            *x += 1;
            *y += 2;
            *z += 3;
            if (a[0] != 5 || a[1] != 4 || a[2] != 6 || a[3] != 5 || a[4] != 5) { abort(); }
        }
    "#;
    program::run("three.lang", source);
    rejected(&source.replace("head[0] += *x;", "a[2] = 6;"), "C008");
    rejected(
        &source.replace("head[0] += *x;", "drop head; drop a;"),
        "C002",
    );
    let last = "assume_disjoint(x, y, &mut a[k])";
    // A valid first comparison cannot conceal an expired or overlapping
    // second binding. The check resolves every name before granting access.
    let stale = source.replace("let z =", "drop y; let z =");
    let error = rejected(&stale, "C018");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unresolved);
    let conflict = source.replace(last, "assume_disjoint(x, y, &mut a[j])");
    let error = rejected(&conflict, "C018");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
}

#[test]
fn a_sibling_of_the_source_view_does_not_block_its_children() {
    let source = r#"
        fn distinct(i: usize, j: usize) -> bool { i != j }
        fn edit(i: usize, j: usize) -> void {
            if (!distinct(i, j)) { return; }
            let @a = [2, 3, 4, 5];
            let (other, v) = split_at(&mut a[..], 1);
            let x = &mut v[i];
            let y = unsafe { assume_disjoint(x, &mut v[j]) };
            *x += *y;
            other[0] = *x;
            *y += other[0];
            if (a[0] != 7 || a[1] != 7 || a[2] != 11) { abort(); }
        }
        fn main() -> void { edit(0, 1); edit(1, 1); }
    "#;
    for split in [
        "let (other, v) = split_at(&mut a[..], 1);",
        "let other = &mut a[..1]; let v = &mut a[1..];",
        "let (other, tail) = split_at(&mut a[..], 1); let v = &mut tail[..];",
    ] {
        let input = source.replace("let (other, v) = split_at(&mut a[..], 1);", split);
        let plain = input.replace("unsafe { assume_disjoint(x, &mut v[j]) }", "&mut v[j]");
        let diagnostic = rejected(&plain, "C008");
        assert_eq!(
            diagnostic.suggestion.unwrap().kind,
            AssumptionKind::Disjoint
        );
        program::run("nested_claim.lang", &input);
        program::run(
            "nested_proof.lang",
            &plain.replace("!distinct(i, j)", "i == j"),
        );
        // Neither the outer split nor the inner claim authorizes a write
        // through a suspended parent or a competing third loan.
        for access in [
            "a[0] = 5;",
            "v[i] = 5;",
            "let z = unsafe { assume_disjoint(y, &mut v[i]) }; *z = 5;",
        ] {
            let invalid = input.replace("*x += *y;", &format!("{access} *x += *y;"));
            let error = rejected(&invalid, "C008");
            assert!(error.suggestion.is_none());
        }
    }
}

#[test]
fn one_loop_iteration_does_not_exempt_a_later_access() {
    let good = edit(
        "for (k in 0..2) {
            let x = &mut a[i];
            let y = unsafe { assume_disjoint(x, &mut a[j]) };
            *x += *y;
         }",
    );
    program::run("loop.lang", &good);
    let invalid = good.replace("*x += *y;", "*x += *y; a[i] = 0; *x += 1;");
    rejected(&invalid, "C008");
}

#[test]
fn the_loop_backedge_can_supply_a_missing_source() {
    let source = r#"
        fn ready(i: usize) -> bool { i > 0 }
        fn main() -> void {
            let @a = [4];
            let @b = [7];
            let @s = &mut b[..];
            let @i: usize = 0;
            while (i < 2) {
                if (ready(i)) {
                    let r = unsafe { assume_target(a, &mut s[0]) };
                    if (*r != 4) { abort(); }
                }
                s = &mut a[..];
                i += 1;
            }
        }
    "#;
    // The checker cannot see through ready. The first visit knows only
    // about b. The following iteration adds the grant from a.
    for input in [source.to_owned(), source.replace("&mut ", "&")] {
        program::run("revisit.lang", &input);
        let stale = input
            .replace("s = &mut a[..];", "")
            .replace("s = &a[..];", "");
        let error = rejected(&stale, "C018");
        assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unresolved);
    }
}

#[test]
fn non_candidate_owners_fail_even_if_the_callee_has_no_continuation() {
    let wrong = r#"
        fn get(i: usize) -> void {
            let @a = [1]; let @b = [2]; let other = [3];
            let slices = [&mut a[..], &mut b[..]];
            let s = move slices[i];
            let z = unsafe { assume_target(other, &mut s[0]) };
            *z = 4;
            abort();
        }
        fn main() -> void { get(0); }
    "#;
    let error = rejected(wrong, "C018");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unresolved);
    let also_wrong = wrong.replace("abort();", "get(1);");
    rejected(&also_wrong, "C018");
}

#[test]
fn the_named_owner_follows_the_payload_through_a_handle_move() {
    let source = r#"
        fn main() -> void {
            let @a = [3];
            let s = &mut a[..];
            let owner = move a;
            a = [3];
            let z = unsafe { assume_target(owner, &mut s[0]) };
            *z = 7;
            if (owner[0] != 7 || a[0] != 3) { abort(); }
        }
    "#;
    program::run("moved_owner.lang", source);
    rejected(
        &source.replace("assume_target(owner,", "assume_target(a,"),
        "C018",
    );
}

#[test]
fn a_source_claim_cannot_widen_a_projection_or_release_another_grant() {
    let source = r#"
        fn edit(i: usize) -> void {
            let @a = [10, 20]; let @b = [30, 40];
            let slices = [&mut a[1..], &mut b[1..]];
            let s = move slices[i];
            if (i == 0) {
                let z = unsafe { assume_target(a, &mut s[0]) };
                drop s;
                drop slices;
                b[0] = 1;
                *z += 2;
            }
            if (i == 0 && (a[0] != 10 || a[1] != 22)) { abort(); }
        }
        fn main() -> void { edit(0); edit(1); }
    "#;
    program::run("offset.lang", source);
    rejected(&source.replace("b[0] = 1;", "a[1] = 1;"), "C008");
    rejected(&source.replace("b[0] = 1;", "drop a;"), "C002");
    // The other descriptor still covers b[1..]. Its prefix is outside the loan.
    let sibling = source.replace(
        "drop slices;\n                b[0] = 1;",
        "b[0] = 1; drop slices;",
    );
    program::run("outside_sibling.lang", &sibling);
    rejected(&sibling.replace("b[0] = 1;", "b[1] = 1;"), "C008");
    let shared = edit(
        "let v = [1, 2]; let views = [&v[..], &v[1..]];
         let s = move views[i];
         let z = unsafe { assume_target(v, &s[0]) }; let _ = *z;",
    );
    rejected(&shared, "C018");
}

#[test]
fn a_dynamic_vacancy_names_the_previous_evaluated_index() {
    let source = r#"
        fn distinct(i: usize, j: usize) -> bool { i != j }
        fn take(i: usize, j: usize) -> void {
            let values = [4, 3];
            if (distinct(i, j)) {
                let first = move values[i];
                let second = move values[j];
                if (first + second != 7) { abort(); }
            }
        }
        fn main() -> void { take(0, 1); }
    "#;
    for input in [
        source.to_owned(),
        source.replace("move values[j]", "values[j]"),
    ] {
        let compiled = program::compile("members.lang", &input);
        let errors = analyze_main(&compiled, &Default::default()).unwrap_err();
        assert_eq!(errors[0].code.code(), "C007");
        let check = errors[0].evidence.as_deref().unwrap();
        let Requirement::ElementInitialized {
            previous: Some(previous),
        } = check.requirement
        else {
            panic!("{check:?}");
        };
        assert_eq!(compiled.sources.span_text(previous), Some("i"));
        let edit = errors[0].suggestion.as_ref().unwrap();
        assert_eq!(edit.kind, AssumptionKind::Initialized);
        let mut claimed = input.clone();
        claimed.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
        program::run("claimed.lang", &claimed);
        program::run(
            "proved.lang",
            &input.replace("if (distinct(i, j))", "if (i != j)"),
        );
    }
}

fn access(body: &str) -> String {
    format!(
        "fn distinct(i: usize, j: usize) -> bool {{ i != j }}
         fn edit(i: usize, j: usize) -> void {{
            let @a = [10, 20, 30];
            if (!distinct(i, j)) {{ return; }}
            {body}
         }}
         fn main() -> void {{ edit(0, 2); edit(1, 1); }}"
    )
}

#[test]
fn a_local_claim_neither_fills_holes_nor_transfers_permission() {
    for op in ["a[j]", "move a[j]", "&a[j]", "&mut a[j]"] {
        let body = format!(
            "let first = move a[i];
             let second = unsafe {{ assume_initialized({op}) }};
             drop second;"
        );
        let input = access(&body);
        program::run("one_element.lang", &input);
        for next in ["let _ = a[i];", "let _ = &a[..];"] {
            rejected(&access(&format!("{body} {next}")), "C007");
        }
        // Even the same index expression gets a new check on its next use.
        rejected(&access(&format!("{body} let _ = a[j];")), "C007");
        let known = input.replace(op, &op.replace("[j]", "[i]"));
        let error = rejected(&known, "C018");
        assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
    }
    let missing = access(
        "let x = &mut a[i];
         let y = unsafe { assume_initialized(a[j]) };
         *x += y;",
    );
    rejected(&missing, "C008");
    let moved = access("let owner = move a; let y = unsafe { assume_initialized(a[j]) };");
    let errors = program::capability_rejection("missing_owner.lang", &moved);
    assert!(errors.iter().all(|e| e.suggestion.is_none()), "{errors:?}");
}

#[test]
fn only_the_original_evaluation_can_refute_an_initialization_claim() {
    for take in ["let x = move a[k];", "drop a[k];"] {
        let body = format!(
            "let @k = i;
             {take}
             k = j;
             let y = unsafe {{ assume_initialized(a[k]) }};
             if (y != 30) {{ abort(); }}"
        );
        program::run("changed_index.lang", &access(&body));
        rejected(&access(&body.replace("k = j;", "")), "C018");
    }
    // An assignment at a dynamic index can restore the original cell.
    // It does not provide a static guarantee on all paths.
    let possible = access(
        "let old = move a[i];
         a[j] = old;
         let y = a[i];",
    );
    let error = rejected(&possible, "C007");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unproven);
    let conditional = access(
        "let old = move a[i];
         if (j != 0) { a[i] = old; }
         let y = unsafe { assume_initialized(a[i]) };
         if (y != 10) { abort(); }",
    );
    program::run("conditional_restore.lang", &conditional);
}

#[test]
fn a_dynamic_write_changes_a_known_hole_into_a_possible_hole() {
    let source = r#"
        fn zero(i: usize) -> bool { i == 0 }
        fn repair(i: usize) -> void {
            if (!zero(i)) { return; }
            let @a = [1, 2];
            let x = move a[0];
            a[i] = x;
            let value = ACCESS;
            if (READ != 1) { abort(); }
        }
        fn main() -> void { repair(0); repair(1); }
    "#;
    for access in ["a[0]", "move a[0]", "&a[0]", "&mut a[0]"] {
        let input = source.replace("ACCESS", access).replace(
            "READ",
            if access.starts_with('&') {
                "*value"
            } else {
                "value"
            },
        );
        let error = rejected(&input, "C007");
        assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unproven);
        let edit = error.suggestion.unwrap();
        let mut claimed = input;
        claimed.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
        program::run("possible_repair.lang", &claimed);
        if !access.starts_with("move") {
            let later = claimed.replace("!= 1) { abort(); }", "!= 1) { abort(); } let z = a[0];");
            rejected(&later, "C007");
        }
    }
}

#[test]
fn an_element_borrow_checks_its_own_cell_and_keeps_its_grant() {
    for (take, borrow) in [("let x = move a[i];", "&a[j]"), ("drop a[i];", "&mut a[j]")] {
        let code = access(&format!(
            "{take} let item = {borrow}; if (*item != 30) {{ abort(); }}"
        ));
        program::run(
            "proved_element.lang",
            &code.replace("!distinct(i, j)", "i == j"),
        );
        let claimed = code.replace(
            borrow,
            &format!("unsafe {{ assume_initialized({borrow}) }}"),
        );
        program::run("selected_element.lang", &claimed);
        rejected(&claimed.replace("if (*item", "a[j] = 0; if (*item"), "C008");
    }
}

#[test]
fn a_separate_read_or_move_preserves_other_conflicts_and_move_effects() {
    for op in ["a[j]", "move a[j]"] {
        let body = format!(
            "let x = &mut a[i];
             let y = unsafe {{ assume_disjoint(x, {op}) }};
             *x += y;
             if (*x != 40) {{ abort(); }}"
        );
        let input = access(&body);
        program::run("independent_member.lang", &input);
        program::run(
            "proved_disjoint.lang",
            &access(&body.replace(&format!("unsafe {{ assume_disjoint(x, {op}) }}"), op))
                .replace("!distinct(i, j)", "i == j"),
        );
        rejected(&input.replace("a[j]", "a[i]"), "C018");
        let extra = input
            .replace("let y =", "let z = &mut a[2]; let y =")
            .replace("*x += y;", "*x += y; *z = 4;")
            .replace("let x = &mut a[i];", "let x = &mut a[0];");
        rejected(&extra, "C008");
        let later = access(&format!("{body} let _ = a[j];"));
        if op.starts_with("move") {
            rejected(&later, "C007");
        } else {
            program::run("copied.lang", &later);
        }
    }
}

#[test]
fn target_can_select_two_nonoverlapping_parts_of_the_same_slice() {
    let input = r#"
        fn edit(i: usize) -> void {
            let @a = [2, 4, 6];
            let @b = [3, 5, 7];
            let views = [&mut a[1..], &mut b[1..]];
            let s = move views[i];
            if (i == 0) {
                let x = unsafe { assume_target(a, &mut s[0]) };
                let rest = unsafe { assume_target(a, &mut s[1..]) };
                *x += 1;
                rest[0] += 2;
            }
            drop s;
            drop views;
            if (i == 0 && (a[0] != 2 || a[1] != 5 || a[2] != 8)) { abort(); }
        }
        fn main() -> void { edit(0); edit(1); }
    "#;
    for source in [input.to_owned(), input.replace("let s =", "let @s =")] {
        program::run("two_parts.lang", &source);
        rejected(&source.replace("s[1..]", "s[0..]"), "C008");
    }
}

#[test]
fn a_scalar_read_needs_no_owner_choice_when_every_candidate_is_readable() {
    let source = r#"
        fn read(i: usize) -> i64 {
            let @a = [2, 4];
            let @b = [6, 8];
            let views = [&mut a[1..], &mut b[..1]];
            let current = move views[i];
            current[0]
        }
        fn main() -> void {
            if (read(0) != 4 || read(1) != 6) { abort(); }
        }
    "#;
    program::run("read_both.lang", source);
    for conflict in ["a[1] = 7;", "b[0] = 1;"] {
        let input = source.replace("current[0]", &format!("drop views; {conflict} current[0]"));
        rejected(&input, "C008");
    }
    let child = source.replace(
        "current[0]",
        "if (i == 0) {
            let active = unsafe { assume_target(a, &mut current[0]) };
            let result = current[0];
            *active += result;
         }
         current[0]",
    );
    let errors = program::capability_rejection("suspended.lang", &child);
    assert!(
        errors.iter().all(|error| error.suggestion.is_none()),
        "{errors:?}"
    );
}

#[test]
fn a_writable_binding_can_still_have_one_stable_slice_origin() {
    let source = edit(
        "if (!distinct(i, j)) { return; }
         let x = &mut a[i];
         *unsafe { assume_disjoint(x, &mut a[j]) } = 9;
         *x += 1;",
    )
    .replace("edit(a:", "edit(@a:");
    let source = format!("fn distinct(i: usize, j: usize) -> bool {{ i != j }} {source}");
    program::run("single_definition.lang", &source);
    program::run(
        "guarded.lang",
        &source
            .replace("!distinct(i, j)", "i == j")
            .replace("*unsafe { assume_disjoint(x, &mut a[j]) }", "a[j]"),
    );
}

#[test]
fn a_known_slice_offset_can_refute_presence_in_the_owner() {
    let source = r#"
        fn main() -> void {
            let @a = [1, 2, 3, 4];
            let outer = &mut a[1..];
            let inner = &mut outer[1..3];
            drop inner[0];
            drop inner;
            drop outer;
            let z = a[2];
        }
    "#;
    let error = rejected(source, "C007");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Violated);
    assert!(error.suggestion.is_none());
    rejected(
        &source.replace("a[2]", "unsafe { assume_initialized(a[2]) }"),
        "C018",
    );
    let filled = source.replace("let z =", "a[2] = 7; let z =");
    program::run("returned_cell.lang", &filled);
}

#[test]
fn an_inline_array_retains_only_its_remaining_elements() {
    for first in ["drop a[0];", "if (i == 0) { drop a[0]; }"] {
        for selected in ["a[j]", "move a[j]", "&a[j]", "&mut a[j]"] {
            let input = access(&format!(
                "{first}
                 let x = unsafe {{ assume_initialized({selected}) }};
                 drop x;"
            ))
            .replace("let @a =", "let @a: [i64; 3] =");
            program::run("partial_inline.lang", &input);
            let whole = input.replace("drop x;", "drop x; let s = &a[..];");
            rejected(&whole, "C007");
            let missing = input.replace("drop x;", "drop x; let absent = a[0];");
            rejected(&missing, "C007");
        }
    }
}

#[test]
fn ending_an_element_loan_does_not_require_full_siblings() {
    for body in [
        "drop a[i];
         let item = unsafe { assume_initialized(&mut a[2]) };
         if (*item != 30) { abort(); }",
        "let item = &mut a[0];
         let old = unsafe { assume_disjoint(item, move a[j]) };
         if (*item + old != 40) { abort(); }",
    ] {
        program::run("end_element_loan.lang", &access(body));
    }
    let unfilled = access(
        "let item = &mut a[0];
         let old = move *item;
         drop item;",
    );
    program::capability_rejection("unrestored.lang", &unfilled);
}

#[test]
fn a_borrow_of_a_complete_record_permits_a_field_read() {
    let source = r#"
        struct R { x: i64; y: i64; }
        fn edit(i: usize, j: usize) -> void {
            let @a = [R { x: 2, y: 3 }, R { x: 5, y: 7 }];
            let old = move a[i];
            let item = unsafe { assume_initialized(&mut a[j]) };
            if ((*item).x != 5) { abort(); }
        }
        fn main() -> void { edit(0, 1); }
    "#;
    program::run("selected_field.lang", source);
    program::run("shared_field.lang", &source.replace("&mut ", "&"));
}

#[test]
fn a_read_inside_a_selected_box_or_array_uses_the_inner_coordinates() {
    for (values, read) in [
        ("[boxed(3), boxed(7)]", "**item"),
        ("[[3, 4], [7, 8]]", "(*item)[0]"),
    ] {
        for mode in ["&", "&mut "] {
            let source = format!(
                "fn edit(i: usize, j: usize) -> void {{
                    let @a = {values};
                    let old = move a[i];
                    let item = unsafe {{ assume_initialized({mode}a[j]) }};
                    if ({read} != 7) {{ abort(); }}
                 }}
                 fn main() -> void {{ edit(0, 1); }}"
            );
            program::run("nested_selection.lang", &source);
            if mode == "&mut " {
                let moved = source.replace("if (", &format!("let other = move {read}; if ("));
                program::capability_rejection("moved_inner_cell.lang", &moved);
            }
        }
    }
}

#[test]
fn a_scalar_update_through_a_selected_element_keeps_other_vacancies() {
    for (values, field) in [
        ("[boxed(3), boxed(7)]", "**item"),
        ("[[3, 4], [7, 8]]", "(*item)[0]"),
        ("[R { value: 3 }, R { value: 7 }]", "(*item).value"),
    ] {
        for write in ["= 9", "+= 2"] {
            let source = format!(
                "struct R {{ value: i64; }}
                 fn distinct(i: usize, j: usize) -> bool {{ i != j }}
                 fn edit(i: usize, j: usize) -> void {{
                    if (!distinct(i, j)) {{ return; }}
                    let @a = {values};
                    let old = move a[i];
                    let item = unsafe {{ assume_initialized(&mut a[j]) }};
                    {field} {write};
                    if ({field} != 9) {{ abort(); }}
                 }}
                 fn main() -> void {{ edit(0, 1); }}"
            );
            program::run("nested_write.lang", &source);
            let missing = source.replace("{ abort(); }", "{ abort(); } let x = move a[i];");
            rejected(&missing, "C007");
        }
    }
}

#[test]
fn replacing_an_inner_cell_cannot_fill_an_outer_row() {
    let source = r#"
        fn edit(consume: bool, j: usize) -> void {
            let @a = [[3, 4], [7, 8]];
            if (consume) { drop a[0]; }
            let item = unsafe { assume_initialized(&mut a[j]) };
            (*item)[0] = 9;
            let missing = a[0][0];
        }
        fn main() -> void { edit(true, 1); }
    "#;
    let error = rejected(source, "C007");
    assert_eq!(
        error.evidence.unwrap().requirement,
        Requirement::Initialized
    );
    assert!(error.suggestion.is_none());
    let valid = source.replace(
        "let missing = a[0][0];",
        "if ((*item)[0] != 9) { abort(); }",
    );
    program::run("inner_only.lang", &valid);
}

#[test]
fn a_grant_does_not_outlive_a_drop_of_the_selected_field() {
    for (data, field) in [
        ("[R { x: 1 }, R { x: 3 }]", "(*item).x"),
        ("[(1, 2), (3, 4)]", "(*item).0"),
        ("[boxed(R { x: 1 }), boxed(R { x: 3 })]", "(**item).x"),
    ] {
        for grant in ["&mut a[j]", "unsafe { assume_initialized(&mut a[j]) }"] {
            let source = format!(
                "struct R {{ x: i64; }}
                 fn edit(i: usize, j: usize) -> void {{
                    let @a = {data};
                    if (i == j) {{ return; }}
                    let old = move a[i];
                    let item = {grant};
                    {field} = 9;
                    drop {field};
                    let missing = {field};
                 }}
                 fn main() -> void {{ edit(0, 1); }}"
            );
            let errors = program::capability_rejection("dropped_field.lang", &source);
            assert!(errors.iter().all(|e| e.suggestion.is_none()));
        }
    }
}

#[test]
fn a_conditional_field_vacancy_through_a_claimed_element_needs_repair() {
    let source = r#"
        struct R { x: i64; y: i64; }
        fn edit(i: usize) -> void {
            let @a = [
                [R { x: 7, y: 9 }, R { x: 11, y: 13 }],
                [R { x: 7, y: 9 }, R { x: 11, y: 13 }],
            ];
            let old = move a[i];
            let item = unsafe { assume_initialized(&mut a[1]) };
            BODY
        }
        fn main() -> void { edit(0); }
    "#;
    let error = rejected(
        &source.replace(
            "BODY",
            "if (i == 0) { drop (*item)[0].x; } let value = (*item)[0].x;",
        ),
        "C007",
    );
    assert_eq!(
        error.evidence.unwrap().requirement,
        Requirement::Initialized
    );
    let repaired = source.replace(
        "BODY",
        r#"
            if (i == 0) {
                let taken = move (*item)[0].x;
                (*item)[0].x = taken;
            }
            if ((*item)[0].x != 7 || (*item)[0].y != 9) { abort(); }
        "#,
    );
    program::run("claimed_conditional_field.lang", &repaired);
}

#[test]
fn initialization_cannot_create_the_dependencies_of_a_stored_reference() {
    let source = r#"
        fn pick(i: usize, j: usize) -> void {
            let x = 1; let y = 2;
            let refs = [&x, &y];
            let first = move refs[i];
            let second = unsafe { assume_initialized(move refs[j]) };
            let sum = *first + *second;
        }
        fn main() -> void { pick(0, 1); }
    "#;
    let error = rejected(source, "C018");
    assert_eq!(error.evidence.unwrap().outcome, CheckOutcome::Unsupported);
    let plain = source.replace(
        "unsafe { assume_initialized(move refs[j]) }",
        "move refs[j]",
    );
    assert!(rejected(&plain, "C007").suggestion.is_none());
}
