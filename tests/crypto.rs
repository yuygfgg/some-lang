#[path = "support/native.rs"]
mod native;

#[test]
fn sha2_hmac_hkdf_and_random_bytes() {
    native::for_each_command(
        include_str!("fixtures/crypto.lang"),
        &[false, true],
        |_, mut command| {
            let output = native::run_command(&mut command).unwrap();
            assert!(output.status.success(), "{output:?}");
            assert_eq!(output.stdout, b"ok\n");
        },
    );
}

#[test]
fn finish_consumes_the_hmac_state() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.lang");
    std::fs::write(
        &file,
        r#"
        import /crypto;
        import /unwrap;
        fn main() -> void {
            let @mac = new_hmac(Hash::Sha256, "test key").unwrap();
            let _ = (move mac).finish().unwrap();
            mac.update("too late").unwrap();
        }
    "#,
    )
    .unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .arg("check")
        .arg(file)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && errors.contains("C005"),
        "{errors}"
    );
}
