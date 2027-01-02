//! Boolean guards share the same continuations as nested conditional branches.

#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::compile_source;
use some_lang::mir::TerminatorKind;

#[test]
fn compound_condition_branches_once_per_evaluated_operand() {
    let program = program::compile(
        "branch_targets.lang",
        "fn choose(a: bool, b: bool, c: bool) -> i64 {
             if (!(a && b) || c) { 1 } else { 2 }
         }",
    );
    let id = program::body_id(&program, "choose");
    let body = program.bodies.iter().find(|body| body.id == id).unwrap();
    let arms = |block| {
        let TerminatorKind::Branch {
            then_block,
            else_block,
            ..
        } = body.blocks[block].terminator.kind
        else {
            panic!("expected a direct conditional branch");
        };
        (then_block, else_block)
    };
    let (test_b, yes) = arms(body.entry);
    let (test_c, skipped_c) = arms(test_b);
    let (c_true, no) = arms(test_c);
    assert_eq!(skipped_c, yes);
    assert_eq!(c_true, yes);
    assert_ne!(yes, no);
}

#[test]
fn short_circuit_and_nested_guards_cover_the_same_initialization_paths() {
    for statement in [
        "if (i < j && j < k) { x = 1; }",
        "if (i < j) { if (j < k) { x = 1; } }",
    ] {
        let source = format!(
            "fn classify(i: usize, j: usize, k: usize) -> i64 {{
                 if (i < j) {{}}
                 if (i < j) {{}}
                 if (i < j) {{}}
                 if (i < j) {{}}
                 let @x: i64;
                 {statement}
                 if (i >= j) {{ x = 2; }}
                 if (j >= k) {{ x = 3; }}
                 x
             }}
             fn main() -> void {{
                 if (classify(0, 1, 2) != 1) {{ abort(); }}
                 if (classify(1, 1, 2) != 2) {{ abort(); }}
                 if (classify(0, 2, 2) != 3) {{ abort(); }}
             }}"
        );
        program::run("covered.lang", &source);
        let gap = source.replace("j >= k", "j > k");
        let errors = program::capability_rejection("gap.lang", &gap);
        assert_eq!(errors[0].code.code(), "C004");
    }
}

#[test]
fn an_independent_boolean_cannot_bypass_an_earlier_overflow() {
    for test in ["b", "b == true", "!b", "b || false", "b && true"] {
        let source = format!(
            "fn f(i: u8, b: bool) -> void {{
                 let @x: i64;
                 if (i == 255) {{
                     let _ = i + 1;
                     if ({test}) {{ let _ = x; }}
                 }}
             }}
             fn main() -> void {{ f(255, true); f(255, false); }}"
        );
        let compiled = program::checked("overflow.lang", &source);
        assert!(compiled.report.analysis.may_abort);
        let reachable = source.replace("255", "254");
        let errors = program::capability_rejection("reachable.lang", &reachable);
        assert_eq!(errors[0].code.code(), "C004");
    }
}

#[test]
fn an_effect_between_two_tests_invalidates_only_the_borrowed_index() {
    let edit = "let x = &mut a[i]; let y = &mut a[j]; *x += *y;";
    for body in [
        format!("if (i != j && set(&mut other, j)) {{ {edit} }}"),
        format!("if (i != j) {{ if (set(&mut other, j)) {{ {edit} }} }}"),
        format!("if (i != j) {{ let _ = set(&mut other, j); {edit} }}"),
    ] {
        let source = format!(
            "fn set(p: &mut usize, v: usize) -> bool {{ *p = v; true }}
             fn edit(a: &mut [i64], @i: usize, j: usize) -> void {{
                 let @other = i;
                 {body}
             }}
             fn main() -> void {{
                 let @a = [1, 2];
                 edit(&mut a[..], 0, 1);
                 if (a[0] != 3) {{ abort(); }}
             }}"
        );
        program::run("unrelated.lang", &source);
        let conflict = source.replace("&mut other", "&mut i");
        let errors = program::capability_rejection("changed.lang", &conflict);
        assert_eq!(errors[0].code.code(), "C008");
    }
}

#[test]
fn only_evaluated_operands_have_effects_and_their_scopes_end_in_order() {
    let source = r#"
        import /fmt/raw as out;
        struct Token { id: i64; }
        drop(token: &mut Token) { out::write_i64((*token).id); }
        fn mark(id: i64, result: bool) -> bool {
            out::write_i64(id);
            result
        }
        fn main() -> void {
            let v = if (!mark(1, true) && mark(2, true)
                    || ({ let t = Token { id: 4 }; mark(3, true) } && mark(5, true))) {
                6
            } else { 0 };
            out::write_i64(v);
            if (false && abort()) { abort(); }
            if (!(true || abort())) { abort(); }
            let b = mark(7, false) || mark(8, true);
            if (!b) { abort(); }
        }
    "#;
    let checked = program::checked("effects.lang", source);
    native::expect(&checked, &[false, true], 0, b"1345678");
}

#[test]
fn continue_restarts_the_whole_condition() {
    let source = r#"
        import /fmt/raw as out;
        fn test(i: i64) -> bool { out::write_i64(i); true }
        fn main() -> void {
            let @i = 0;
            while (i < 3 && test(i) && !(i < 0 || false)) {
                i += 1;
                if (i == 1) { continue; }
                out::write_i64(9);
            }
            out::write_i64(i);
        }
    "#;
    let checked = program::checked("back_edge.lang", source);
    native::expect(&checked, &[false, true], 0, b"019293");
}

#[test]
fn unreachable_operands_still_require_boolean_types() {
    for condition in ["false && 1", "true || !1", "abort() && 1"] {
        let source = format!("fn main() -> void {{ if ({condition}) {{}} }}");
        let errors = compile_source("invalid_operand.lang", &source).expect_err(condition);
        assert!(
            errors
                .iter()
                .any(|d| matches!(d.code, DiagnosticCode::Type(_))),
            "{errors:?}"
        );
        assert!(!errors
            .iter()
            .any(|d| matches!(d.code, DiagnosticCode::Internal(_))));
    }
}

#[test]
fn the_false_continuation_of_a_disjunction_keeps_its_loan() {
    for (write, read) in [
        ("i >= j || i == 1", "i < j && i != 1"),
        ("i == j || i == 2", "i != j && i != 2"),
    ] {
        let source = format!(
            "fn choose(i: usize, j: usize) -> void {{
                 let @x = 1;
                 let r = &x;
                 if ({write}) {{ x = 2; }}
                 if ({read}) {{ let _ = *r; }}
             }}
             fn main() -> void {{ choose(0, 1); choose(1, 2); choose(2, 0); }}"
        );
        program::run("disjunction.lang", &source);
        let overlap = source.replace(read, "true");
        let errors = program::capability_rejection("overlap.lang", &overlap);
        assert_eq!(errors[0].code.code(), "C008");
    }
}

#[test]
fn a_short_circuited_first_read_keeps_its_identity_in_each_iteration() {
    let source = "fn f(a: usize, b: usize) -> i64 {
        let @total = 0;
        for (i in 0..2) {
            let @x: i64;
            if (a > 0 && b > 0) { x = 1; }
            if (a == 0 || b == 0) { x = 2; }
            total += x;
        }
        total
    }
    fn main() -> void {
        if (f(1, 1) != 2 || f(0, 1) != 4 || f(1, 0) != 4) { abort(); }
    }";
    program::run("iteration.lang", source);
    let gap = source.replace("b == 0", "b == 1");
    let errors = program::capability_rejection("gap.lang", &gap);
    assert_eq!(errors[0].code.code(), "C004");
}
