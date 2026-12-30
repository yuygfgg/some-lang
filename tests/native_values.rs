use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
#[path = "support/native.rs"]
mod native;

fn expect(source: &str, status: i32, stdout: &[u8]) {
    let compiled = compile_source("values.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    native::expect(&checked, &[true], status, stdout);
}

fn expect_abort(expression: &str) {
    let source = format!(
        r#"import /fmt/raw as out; fn main() -> void {{ out::write_bytes("x"); let n = {expression}; out::write_bytes("y"); }}"#
    );
    expect(&source, 3, b"x");
}

#[test]
fn explicit_maximum_slice_bound_is_checked() {
    expect(
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let text = "a";
            out::write_bytes(&text[..]);
            out::write_bytes(&text[..18446744073709551615]);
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
        import /fmt/raw as out;
        fn show(text: &[u8]) -> void {
            match (parse_i64(text)) {
                Result::Ok(n) => { out::write_i64(n); },
                Result::Err(e) => { drop e; out::write_bytes("?"); },
            }
            out::write_bytes(" ");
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
        import /fmt/raw as out;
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
                    out::write_i64(row_count(&v) as i64);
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
        import /fmt/raw as out;
        fn main() -> void {
            out::write_i64((((-3) as i8) >> 1) as i64);
            out::write_bytes(" ");
            out::write_i64(((128 as u8) >> 1) as i64);
            out::write_bytes(" ");
            out::write_i64((((-1) as i8) << 7) as i64);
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
        import /fmt/raw as out;
        fn main() -> void {
            out::write_i64((127.75 as i8) as i64);
            out::write_bytes(" ");
            out::write_i64(((-128.75) as i8) as i64);
            out::write_bytes(" ");
            out::write_i64((((-0.5) as f32) as u8) as i64);
            out::write_bytes(" ");
            out::write_i64((-9223372036854775808.0) as i64);
            let almost = 18446744073709549568.0 as u64;
            out::write_bytes(" ");
            out::write_i64(((almost >> 63) as i64));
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
            import /fmt/raw as out;
            fn bit(b: bool) -> void {{ if (b) {{ out::write_bytes("1"); }} else {{ out::write_bytes("0"); }} }}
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
fn decimal_literals_round_once_at_the_inferred_width() {
    // The first two magnitudes lie just above and below consecutive f32
    // midpoints. Parsing them as f64 loses that distinction.
    expect(
        r#"
        fn main() -> void {
            let above: f32 = 1.000_000_059_604_644_775_390_626;
            let below = -1.000000178813934326171874;
            if (bit_cast::<f32, u32>(above) != 0x3f800001) { abort(); }
            if (bit_cast::<f32, u32>(below) != 0xbf800001) { abort(); }

            let tiny: f32 = 7.0064923216240854e-46;
            if (bit_cast::<f32, u32>(tiny) != 1) { abort(); }
            let underflow: f32 = -7.0064923216240853e-46;
            if (bit_cast::<f32, u32>(underflow) != 0x80000000) { abort(); }

            let wide = 1.000000059604644775390626;
            if (bit_cast::<f64, u64>(wide) != 0x3ff0000010000000) { abort(); }
            if ((wide as f32) != 1.0) { abort(); }
        }
        "#,
        0,
        b"",
    );
}

#[test]
fn unsigned_64_bit_float_conversions_round_once_at_the_target_width() {
    expect(
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let max = ~(0 as u64);
            if ((max as f32) == 18446744073709551616.0) { out::write_bytes("F"); }
            if ((max as f64) == 18446744073709551616.0) { out::write_bytes("D"); }
            let tie: u64 = 9007199254740993;
            out::write_i64((tie as f64) as i64);
        }
        "#,
        0,
        b"FD9007199254740992",
    );
}
