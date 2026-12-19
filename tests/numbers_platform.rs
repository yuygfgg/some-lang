#[path = "support/native.rs"]
mod native;

fn check(source: &str) {
    native::for_each_command(source, &[false, true], |_, mut command| {
        let output = native::run_command(&mut command).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"ok\n");
    });
}

#[test]
fn libm_functions_keep_the_input_precision_and_special_values() {
    check(include_str!("fixtures/libm.lang"));
}

#[test]
fn clamp_rejects_reversed_or_unordered_bounds() {
    for args in ["0, 2, 1", "0.0, m::nan(), 1.0", "0.0, -1.0, m::nan()"] {
        let source =
            format!("import /math as m; fn main() -> void {{ let _ = m::clamp({args}); }}");
        native::for_each_command(&source, &[true], |backend, mut command| {
            let output = native::run_command(&mut command).unwrap();
            assert_eq!(
                output.status.code(),
                Some(some_lang::driver::EXIT_SOURCE_ABORT),
                "{backend:?} clamp({args}): {output:?}"
            );
        });
    }
}

#[test]
fn numeric_ranges_radices_and_decimal_rounding() {
    check(include_str!("fixtures/num.lang"));
}

#[test]
fn strict_byte_encodings_and_uuid_layout() {
    check(include_str!("fixtures/encoding_uuid.lang"));
}

#[test]
fn seeded_random_stream_ranges_and_shuffle() {
    check(include_str!("fixtures/random.lang"));
}
