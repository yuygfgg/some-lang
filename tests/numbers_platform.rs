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
