//! Final adversarial regressions for type, lowering, and finalization fixes.
//!
//! Each accepted case is compiled, checked, and executed. Invalid cases still
//! have to be rejected at the stage that owns the violation.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source).unwrap_or_else(|diagnostics| {
        panic!("expected `{name}` to compile, got {diagnostics:?}");
    })
}

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn run(name: &str, source: &str) -> Vec<u8> {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn check_rejects(name: &str, source: &str) {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability check to reject the program");
    assert!(
        !diagnostics.is_empty(),
        "expected at least one diagnostic for `{name}`"
    );
}

#[test]
fn nested_generic_arguments_keep_structural_copyability() {
    assert_eq!(
        run(
            "copy_nested_option.lang",
            "fn main() -> void {\n\
                 let x: Option<Option<bool>> = Option::Some(Option::Some(true));\n\
                 let y = x;\n\
                 let z = x;\n\
                 match (y) { Option::Some(_) => { print_i64(1); }, Option::None => { print_i64(2); } }\n\
                 match (z) { Option::Some(_) => { print_i64(3); }, Option::None => { print_i64(4); } }\n\
             }\n",
        ),
        b"13"
    );
    assert_eq!(
        run(
            "copy_nested_option_i64.lang",
            "fn main() -> void {\n\
                 let x: Option<Option<i64>> = Option::Some(Option::Some(1));\n\
                 let y = x;\n\
                 let z = x;\n\
                 match (y) { Option::Some(Option::Some(v)) => { print_i64(v); }, _ => { print_i64(0); } }\n\
                 match (z) { Option::Some(Option::Some(v)) => { print_i64(v); }, _ => { print_i64(0); } }\n\
             }\n",
        ),
        b"11"
    );
}

#[test]
fn aggregate_initializers_consume_owned_place_fields() {
    assert_eq!(
        run(
            "aggregate_field_consume.lang",
            "struct Pair<A, B> { left: A; right: B; }\n\
             fn identity<T>(@x: T) -> T { move x }\n\
             fn wrap<T>(@x: T) -> T { identity::<T>(move x) }\n\
             fn pair_swap<A, B>(p: Pair<A, B>) -> Pair<B, A> {\n\
                 let Pair { left, right } = move p;\n\
                 Pair { left: move right, right: move left }\n\
             }\n\
             fn main() -> void {\n\
                 let p = Pair { left: 1, right: true };\n\
                 let q = wrap::<Pair<i64, bool>>(move p);\n\
                 let r = pair_swap::<i64, bool>(move q);\n\
                 let s = wrap::<Pair<bool, i64>>(move r);\n\
                 let Pair { left, right } = move s;\n\
                 if (left) { print_i64(1); } else { print_i64(0); }\n\
                 print_i64(right);\n\
             }\n",
        ),
        b"11"
    );
    // Reusing one owned field twice is still a double move and must fail.
    check_rejects(
        "aggregate_double_move.lang",
        "fn dup<T>(x: T) -> (T, T) { (move x, move x) }\n\
         fn main() -> void { let _a = dup(5); }\n",
    );
}

#[test]
fn never_calls_terminate_enclosing_blocks() {
    let program = compile(
        "never_terminates.lang",
        "fn stop() -> never { abort() }\n\
         fn f() -> i64 { abort(); }\n\
         fn g() -> i64 { stop() }\n\
         fn main() -> void { }\n",
    );
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected never tail to check, got {diagnostics:?}"));

    assert_eq!(
        run(
            "layout_fail_keeps_compact.lang",
            "fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (prefix, rest) = split_rows(move v, 3);\n\
                 drop rest;\n\
                 let @compact = match (try_row_layout(move prefix, RowLayout { first: 0, count: 3, step: 1 })) {\n\
                     Result::Ok(c) => move c,\n\
                     Result::Err((o, e)) => { drop e; move o },\n\
                 };\n\
                 let @kept = match (try_row_layout(move compact, RowLayout { first: 0, count: 2, step: 1 })) {\n\
                     Result::Ok(c) => { drop c; abort(); },\n\
                     Result::Err((o, e)) => { drop e; move o },\n\
                 };\n\
                 let cell = element_mut(&mut kept, 1, 0);\n\
                 print_i64(*cell);\n\
                 drop cell;\n\
                 drop kept;\n\
                 drop m;\n\
             }\n",
        ),
        b"2"
    );
}

#[test]
fn discarded_value_statements_evaluate_and_clean_up() {
    assert_eq!(
        run(
            "discard_value_statements.lang",
            "fn make_array() -> Array<i64> { [1, 2] }\n\
             fn make_result() -> Result<i64, i64> { Result::Ok(1) }\n\
             fn main() -> void {\n\
                 make_array();\n\
                 make_result();\n\
                 let x = 1;\n\
                 x + 1;\n\
                 print_i64(7);\n\
             }\n",
        ),
        b"7"
    );
}

#[test]
fn reference_parameters_reborrow_for_calls_and_intrinsics() {
    assert_eq!(
        run(
            "parameter_reborrow.lang",
            "struct S { a: i64; b: i64; }\n\
             fn set<T>(slot: &mut T, @val: T) -> void { *slot = move val; }\n\
             fn wrap<T>(slot: &mut T, @val: T) -> void { set(slot, move val); }\n\
             fn main() -> void {\n\
                 let @s = S { a: 1, b: 2 };\n\
                 let @t = S { a: 3, b: 4 };\n\
                 wrap(&mut s, move t);\n\
                 print_i64(s.a);\n\
             }\n",
        ),
        b"3"
    );
    assert_eq!(
        run(
            "helper_recombine.lang",
            "fn rebuild<T>(m: &mut Matrix<T>) -> RowView<T> {\n\
                 let v = matrix_rows(m);\n\
                 let (a, b) = split_rows(move v, 1);\n\
                 recombine_rows(move a, move b)\n\
             }\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                 let @whole = rebuild(&mut m);\n\
                 drop whole;\n\
                 drop m;\n\
             }\n",
        ),
        b""
    );
}

#[test]
fn callable_array_literals_infer_a_common_function_shape() {
    assert_eq!(
        run(
            "callable_array_inline.lang",
            "fn main() -> void {\n\
                 let k: i64 = 3;\n\
                 let fs = [|v: i64| v + k, |v: i64| v - k];\n\
                 print_i64(fs[0](4));\n\
             }\n",
        ),
        b"7"
    );
    assert_eq!(
        run(
            "callable_array_paths.lang",
            "fn main() -> void {\n\
                 let k: i64 = 3;\n\
                 let a = |v: i64| v + k;\n\
                 let b = |v: i64| v - k;\n\
                 let fs = [a, b];\n\
                 print_i64(fs[0](4));\n\
             }\n",
        ),
        b"7"
    );
}

#[test]
fn try_consumes_its_operand() {
    assert_eq!(
        run(
            "try_owned_operand.lang",
            "fn make() -> Result<Array<i64>, i64> { Result::Ok([1, 2]) }\n\
             fn run() -> Result<i64, i64> {\n\
                 let r = make();\n\
                 let x = (move r)?;\n\
                 Result::Ok(len(&x[..]) as i64)\n\
             }\n\
             fn main() -> void {\n\
                 match (run()) {\n\
                     Result::Ok(v) => { print_i64(v); },\n\
                     Result::Err(_) => { print_i64(-1); },\n\
                 }\n\
             }\n",
        ),
        b"2"
    );
}

#[test]
fn missing_move_and_wrong_source_recombination_stay_rejected() {
    let missing_move = compile_mir_test_source(
        "missing_move.lang",
        "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             set(r, 5);\n\
         }\n",
    )
    .expect_err("an implicit exclusive-reference read still needs `move`");
    assert!(missing_move
        .iter()
        .any(|diagnostic| diagnostic.message.contains("move required")));

    check_rejects(
        "wrong_source_recombine.lang",
        "fn join_row_parts<T>(a: RowView<T>, b: RowView<T>) -> RowView<T> {\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
             abort();\n\
         }\n\
         fn main() -> void {\n\
             let @left: Matrix<i64> = matrix_from_values(1, 1, [1]);\n\
             let @right: Matrix<i64> = matrix_from_values(1, 1, [2]);\n\
             let a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             join_row_parts(move a, move b);\n\
         }\n",
    );
}
