#[path = "support/native.rs"]
mod native;

fn expect_http(source: &str, expected: &[u8]) {
    native::for_each_command(source, &[false, true], |_, mut command| {
        let output = native::run_command(&mut command).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, expected);
    });
}

#[test]
fn message_boundaries_and_validation() {
    expect_http(
        include_str!("fixtures/http.lang"),
        b"messages\nchunks\nboundaries\ninvalid input\nok\n",
    );
}

#[test]
fn limits_and_transport_errors_stop_the_reader() {
    expect_http(include_str!("fixtures/http_limits.lang"), b"ok\n");
}
