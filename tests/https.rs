#[path = "support/native.rs"]
mod native;

#[test]
fn two_posts_share_one_authenticated_connection() {
    native::for_each_command(
        include_str!("../examples/https_digest.lang"),
        &[true],
        |_, mut command| {
            let output = native::run_command(
                command
                    .current_dir(env!("CARGO_MANIFEST_DIR"))
                    .env("SOME_WORKERS", "1"),
            )
            .unwrap();
            assert!(output.status.success(), "{output:?}");
            assert_eq!(
                output.stdout,
                b"Verified two SHA-256 responses on one HTTPS connection.\n"
            );
        },
    );
}

// Query CMake's codemodel so this also works with generators that have no link.txt.
#[test]
fn crypto_and_tls_link_botan_once() {
    use std::fs;
    use std::process::Command;

    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    fs::write(
        dir.join("CMakeLists.txt"),
        include_str!("../src/native/link.cmake"),
    )
    .unwrap();
    fs::write(
        dir.join("inputs.cmake"),
        r#"
        add_subdirectory("${STD}/crypto" crypto)
        add_subdirectory("${STD}/tls" tls)
        file(WRITE "${CMAKE_BINARY_DIR}/main.cpp" "")
        target_sources(some_program PRIVATE "${CMAKE_BINARY_DIR}/main.cpp")
        target_link_libraries(some_program PRIVATE some_crypto some_tls)
        "#,
    )
    .unwrap();
    let api = dir.join("build/.cmake/api/v1");
    fs::create_dir_all(api.join("query")).unwrap();
    fs::write(api.join("query/codemodel-v2"), "").unwrap();
    let output = Command::new("cmake")
        .current_dir(dir)
        .args(["-S", ".", "-B", "build"])
        .arg(concat!("-DSTD=", env!("CARGO_MANIFEST_DIR"), "/std"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let mut found = false;
    for entry in fs::read_dir(api.join("reply")).unwrap() {
        let file = entry.unwrap();
        if file
            .file_name()
            .to_string_lossy()
            .starts_with("target-some_program-")
        {
            let target = fs::read_to_string(file.path()).unwrap();
            assert_eq!(target.matches("libbotan-3.").count(), 1, "{target}");
            found = true;
        }
    }
    assert!(found, "CMake did not report the program target");
}
