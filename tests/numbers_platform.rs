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
fn fractions_and_steps_keep_their_endpoints_and_origin() {
    check(include_str!("fixtures/math_steps.lang"));
}

#[test]
fn math_rejects_invalid_intervals_and_steps() {
    for call in [
        "m::clamp(0, 2, 1)",
        "m::clamp(0.0, m::nan(), 1.0)",
        "m::clamp(0.0, -1.0, m::nan())",
        "m::unit_fraction(0.0, 1.0, 0.0)",
        "m::unit_fraction(0.0, 0.0, m::infinity())",
        "m::nearest_step(m::StepRange { minimum: 1, maximum: 0, origin: 0, step: 1 }, 0.0)",
        "m::nearest_step(m::StepRange { minimum: 0, maximum: 2, origin: 0, step: -1 }, 0.0)",
        "m::advance_steps(m::StepRange { minimum: 0, maximum: 2, origin: 0, step: 0 }, 1, 2)",
    ] {
        let source = format!("import /math as m; fn main() -> void {{ let _ = {call}; }}");
        native::for_each_command(&source, &[true], |backend, mut command| {
            let output = native::run_command(&mut command).unwrap();
            assert_eq!(
                output.status.code(),
                Some(some_lang::driver::EXIT_SOURCE_ABORT),
                "{backend:?} {call}: {output:?}"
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
