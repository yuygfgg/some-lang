use std::path::Path;
use std::process::Command;

#[allow(dead_code)]
#[path = "support/native.rs"]
mod native;

fn compiler(action: &str) -> Command {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    command
        .current_dir(root)
        .args([action, "--std-root", "std"]);
    command
}

#[test]
fn tcp_and_udp_loopback_share_one_worker() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("net");
    std::fs::write(
        dir.path().join("main.lang"),
        include_str!("fixtures/net.lang"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("some.toml"),
        r#"
        manifest_version = 1
        [package]
        name = "network_test"
        kind = "project"
        [project.entries]
        net = "main.lang"
    "#,
    )
    .unwrap();
    let mir = native::run_command(
        Command::new(env!("CARGO_BIN_EXE_some-lang"))
            .current_dir(dir.path())
            .arg("run")
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert!(
        mir.status.success(),
        "{}",
        String::from_utf8_lossy(&mir.stderr)
    );
    assert_eq!(mir.stdout, b"ok\n");
    if !cfg!(feature = "native") {
        return;
    }
    let mut local_sdk = compiler("build");
    local_sdk.arg(dir.path().join("main.lang"));
    let mut bundled_sdk = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    bundled_sdk.current_dir(dir.path()).arg("build");
    for (mut compiler, level) in [(local_sdk, "-O0"), (bundled_sdk, "-O2")] {
        let build = compiler.args([level, "-o"]).arg(&exe).output().unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let run = native::run_command(Command::new(&exe).env("SOME_WORKERS", "1")).unwrap();
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, b"ok\n");
    }
}

#[test]
fn a_stream_cannot_close_while_its_descriptor_is_in_use() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.lang");
    std::fs::write(
        &file,
        r#"
        import /io as io;
        import /net as net;
        fn trial() -> Result<void, io::IoError> {
            let addr = net::address("127.0.0.1", 1)?;
            let stream = net::connect(&addr)?;
            let fd = net::descriptor(&stream);
            net::close(move stream)?;
            io::write_all(fd, "x")
        }
        fn main() -> void { trial(); }
    "#,
    )
    .unwrap();
    let output = compiler("check").arg(file).output().unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && errors.contains("conflicting borrow"),
        "{errors}"
    );
}
