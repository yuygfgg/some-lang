//! Final frontend/type/lowering regressions for void values, referent writes,
//! and diverging right-hand-side blocks.
//!
//! Accepted programs compile, check, and execute. Owned mutation through an
//! immutable binding, mutable descriptor reassignment, and exclusive borrows of
//! owned storage remain rejected.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{AbortReasonKind, ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn run(name: &str, source: &str) -> Vec<u8> {
    match execute_checked(&checked(name, source), ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    match compile_mir_test_source(name, source) {
        Err(diagnostics) => diagnostics,
        Ok(program) => check_main(program, &AnalysisLimits::default())
            .expect_err(&format!("expected `{name}` to be rejected")),
    }
}

#[test]
fn blocks_conditionals_and_loops_pass_their_unit_results_to_calls() {
    let source = r#"
        fn consume(x: void) -> void { print("b"); }
        fn main() -> void {
            consume({ print("a"); });
            consume(if (true) { () } else { () });
            consume(if (false) { print("x"); });
            consume(match (true) { true => {}, false => (), });
            consume(while (false) {});
        }
    "#;
    assert_eq!(run("unit_arguments.lang", source), b"abbbbb");
}

#[test]
fn an_if_statement_with_only_returning_arms_has_no_fallthrough() {
    let source = r#"
        fn choose(n: i64) -> i64 {
            if (n == 0) { return 1; }
            else if (n == 1) { return 2; }
            else { return 3; };
        }
        fn main() -> void {
            for (i in 0..3) { print_i64(choose(i)); }
        }
    "#;
    assert_eq!(run("return_from_every_arm.lang", source), b"123");
}

#[test]
fn an_index_is_checked_before_later_effects_or_a_wildcard_match() {
    for statement in [
        "let @items: [i64; 1] = [0]; items[index()] = value();",
        "let _ = a[index()][value()];",
        "match (&a[index()]) { _ => print(\"r\"), }",
    ] {
        let source = format!(
            "fn index() -> usize {{ print(\"i\"); 2 }}
             fn value() -> i64 {{ print(\"r\"); 0 }}
             fn main() -> void {{ let @a: [[i64; 1]; 1] = [[0]]; {statement} }}"
        );
        let program = checked("indexed_place_order.lang", &source);
        match execute_checked(&program, ExecutionLimits::unlimited()) {
            ExecutionOutcome::Aborted { reason, output, .. } => {
                assert_eq!(reason.kind, AbortReasonKind::BoundsFailure);
                assert_eq!(output, b"i", "{statement}");
            }
            other => panic!("expected a bounds failure at {statement}, got {other:?}"),
        }
    }
}

#[test]
fn void_values_can_be_bound_and_stored() {
    assert_eq!(
        run(
            "C1_void_block.lang",
            "fn main() -> void { let x: void = { }; print(\"ok\\n\"); }\n",
        ),
        b"ok\n"
    );
    assert_eq!(
        run(
            "C1_void_call.lang",
            "fn main() -> void { let x: void = print(\"a\"); print(\"b\\n\"); }\n",
        ),
        b"ab\n"
    );
    assert_eq!(
        run(
            "C1_void_if.lang",
            "fn main() -> void { let x: void = if (true) { } else { }; print(\"ok\\n\"); }\n",
        ),
        b"ok\n"
    );
}

#[test]
fn immutable_descriptors_can_write_through_their_referents() {
    assert_eq!(
        run(
            "immutable_reference_field.lang",
            "struct P { r: &mut i64; }\n\
             fn main() -> void {\n\
                 let @x = 1;\n\
                 let p = P { r: &mut x };\n\
                 let q = move p;\n\
                 *q.r = 2;\n\
                 print_i64(*q.r);\n\
             }\n",
        ),
        b"2"
    );
    assert_eq!(
        run(
            "immutable_boxed_reference.lang",
            "fn main() -> void {\n\
                 let @x = 1;\n\
                 let b = boxed(&mut x);\n\
                 let c = move b;\n\
                 *(*c) = 8;\n\
                 print_i64(*(*c));\n\
             }\n",
        ),
        b"8"
    );
    assert_eq!(
        run(
            "immutable_slice_reference.lang",
            "fn main() -> void {\n\
                 let @a: [i64; 4] = [1, 2, 3, 4];\n\
                 let (l, r) = split_at(&mut a[..], 2);\n\
                 l[1] = 9;\n\
                 print_i64(l[1]);\n\
                 drop r;\n\
             }\n",
        ),
        b"9"
    );
}

#[test]
fn abort_inside_a_let_rhs_terminates_instead_of_leaving_unresolved_types() {
    let checked = checked(
        "abort_inside_rhs.lang",
        "fn main() -> void {\n\
             let @x = boxed(1);\n\
             let y = { let z = move x; abort(); };\n\
         }\n",
    );
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort)
        }
        other => panic!("expected `abort_inside_rhs.lang` to abort, got {other:?}"),
    }
}

#[test]
fn owned_mutation_and_descriptor_reassignment_stay_rejected() {
    let cases = [
        (
            "immutable_field.lang",
            "struct P { a: i64; }\n\
             fn main() -> void { let p = P { a: 1 }; p.a = 2; }\n",
        ),
        (
            "immutable_inline_index.lang",
            "fn main() -> void { let a: [i64; 2] = [1, 2]; a[0] = 3; }\n",
        ),
        (
            "immutable_box_payload.lang",
            "fn main() -> void { let b: Box<i64> = boxed(1); *b = 2; }\n",
        ),
        (
            "immutable_push.lang",
            "fn main() -> void { let a: Array<i64> = [1]; push(&mut a, 2); }\n",
        ),
        (
            "immutable_field_borrow.lang",
            "struct P { a: i64; }\n\
             fn main() -> void { let p = P { a: 1 }; let r = &mut p.a; *r = 2; }\n",
        ),
        (
            "immutable_descriptor.lang",
            "fn main() -> void { let @x = 1; let @y = 2; let r = &mut x; r = &mut y; }\n",
        ),
        (
            "immutable_nested_push.lang",
            "struct S { a: Array<i64>; }\n\
             fn main() -> void { let s = S { a: [1] }; push(&mut s.a, 2); }\n",
        ),
    ];
    for (name, source) in cases {
        let diagnostics = rejects(name, source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("immutable binding")),
            "expected `{name}` to mention an immutable binding, got {diagnostics:?}"
        );
    }
}
