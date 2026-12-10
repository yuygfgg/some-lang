#![cfg(feature = "native")]

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
#[path = "support/native.rs"]
mod native;

fn expect(source: &str, status: i32, stdout: &[u8]) {
    let compiled = compile_mir_test_source("values.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    let (interpreted_status, interpreted_stdout) =
        match execute_checked(&checked, ExecutionLimits::with_instruction_limit(10_000)) {
            ExecutionOutcome::Returned { output, .. } => (0, output),
            ExecutionOutcome::Aborted { output, .. } => (3, output),
            other => panic!("unexpected interpreter outcome for {source}: {other:?}"),
        };
    assert_eq!(
        (interpreted_status, interpreted_stdout.as_slice()),
        (status, stdout),
        "{source}"
    );
    let result = native::run(&checked, true).unwrap();
    assert_eq!(
        result.status.code(),
        Some(status),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, stdout);
}

fn expect_abort(expression: &str) {
    let source =
        format!(r#"fn main() -> void {{ print("x"); let n = {expression}; print("y"); }}"#);
    expect(&source, 3, b"x");
}

#[test]
fn explicit_maximum_slice_bound_is_checked() {
    expect(
        r#"
        fn main() -> void {
            let text = "a";
            print(&text[..]);
            print(&text[..18446744073709551615]);
        }
    "#,
        3,
        b"a",
    );
}

#[test]
fn decimal_parse_handles_signed_limits_and_bad_bytes() {
    expect(
        r#"
        fn show(text: &[u8]) -> void {
            match (parse_i64(text)) {
                Result::Ok(n) => { print_i64(n); },
                Result::Err(e) => { drop e; print("?"); },
            }
            print(" ");
        }
        fn main() -> void {
            show("-9223372036854775808");
            show("+9223372036854775807");
            show("9223372036854775808");
            show("-9223372036854775809");
            show("+");
            show("12x");
        }
    "#,
        0,
        b"-9223372036854775808 9223372036854775807 ? ? ? ? ",
    );
}

#[test]
fn invalid_row_layout_returns_the_view_and_its_error_category() {
    expect(
        r#"
        fn main() -> void {
            let @m: Matrix<i64> = matrix_from_values(3, 1, [7, 8, 9]);
            let rows = matrix_rows(&mut m);
            let restored = match (try_row_layout(move rows, RowLayout { first: 0, count: 2, step: 1 })) {
                Result::Ok(v) => { drop v; abort(); },
                Result::Err((v, e)) => {
                    match (e) {
                        LayoutError::IncompleteCoverage => {},
                        LayoutError::LayoutMismatch => { abort(); },
                        LayoutError::SourceMismatch => { abort(); },
                    }
                    move v
                },
            };
            match (try_row_layout(move restored, RowLayout { first: 0, count: 2, step: 0 })) {
                Result::Ok(v) => { drop v; abort(); },
                Result::Err((v, e)) => {
                    match (e) {
                        LayoutError::IncompleteCoverage => { abort(); },
                        LayoutError::LayoutMismatch => {},
                        LayoutError::SourceMismatch => { abort(); },
                    }
                    print_i64(row_count(&v) as i64);
                },
            }
        }
    "#,
        0,
        b"3",
    );
}

#[test]
fn checked_integer_arithmetic_aborts_after_its_operands() {
    for expression in [
        "(127 as i8) + 1",
        "(0 as u64) - 1",
        "(~(0 as u64)) * (~(0 as u64))",
        "((-127 as i8) - 1) / -1",
        "((-127 as i8) - 1) % -1",
        "-((-127 as i8) - 1)",
        "(1 as i32) / 0",
    ] {
        expect_abort(expression);
    }
}

#[test]
fn integer_shifts_check_the_count_and_result() {
    expect(
        r#"
        fn main() -> void {
            print_i64((((-3) as i8) >> 1) as i64);
            print(" ");
            print_i64(((128 as u8) >> 1) as i64);
            print(" ");
            print_i64((((-1) as i8) << 7) as i64);
        }
    "#,
        0,
        b"-2 64 -128",
    );
    for expression in ["(1 as u8) << 8", "(1 as i8) >> -1", "(1 as i8) << 7"] {
        expect_abort(expression);
    }
}

#[test]
fn float_casts_check_the_truncated_integer() {
    expect(
        r#"
        fn main() -> void {
            print_i64((127.75 as i8) as i64);
            print(" ");
            print_i64(((-128.75) as i8) as i64);
            print(" ");
            print_i64((((-0.5) as f32) as u8) as i64);
            print(" ");
            print_i64((-9223372036854775808.0) as i64);
            let almost = 18446744073709549568.0 as u64;
            print(" ");
            print_i64(((almost >> 63) as i64));
        }
    "#,
        0,
        b"127 -128 0 -9223372036854775808 1",
    );
    for expression in [
        "(-1.0) as u64",
        "(-9223372036854777856.0) as i64",
        "128.0 as i8",
        "(-129.0) as i8",
        "18446744073709551616.0 as u64",
        "9223372036854775808.0 as i64",
        "(0.0 / 0.0) as i64",
        "(1.0 / 0.0) as u32",
    ] {
        expect_abort(expression);
    }
}

#[test]
fn nan_is_unordered_at_both_float_widths() {
    for ty in ["f32", "f64"] {
        expect(
            &format!(
                r#"
            fn bit(b: bool) -> void {{ if (b) {{ print("1"); }} else {{ print("0"); }} }}
            fn main() -> void {{
                let zero: {ty} = 0.0;
                let nan = zero / zero;
                bit(nan == nan);
                bit(nan != nan);
                bit(nan < zero);
                bit(nan <= zero);
                bit(zero > nan);
                bit(zero >= nan);
                bit(-zero == zero);
            }}
        "#
            ),
            0,
            b"0100001",
        );
    }
}

#[test]
fn unsigned_64_bit_float_conversions_round_once_at_the_target_width() {
    expect(
        r#"
        fn main() -> void {
            let max = ~(0 as u64);
            if ((max as f32) == 18446744073709551616.0) { print("F"); }
            if ((max as f64) == 18446744073709551616.0) { print("D"); }
            let tie: u64 = 9007199254740993;
            print_i64((tie as f64) as i64);
        }
        "#,
        0,
        b"FD9007199254740992",
    );
}
