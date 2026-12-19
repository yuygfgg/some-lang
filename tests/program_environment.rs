//! Program arguments are separate from compiler flags and C host parameters.

#![cfg(unix)]

use std::os::unix::ffi::OsStrExt;
use std::process::Command;

#[path = "support/native.rs"]
mod native;

const SOURCE: &str = r#"
import /fmt/raw as out;
import /bytes as bytes;
import /env as env;
import /io as io;
import /os as os;
import /unwrap;

fn main() -> void {
    let args = env::args();
    for (a in &args[..]) {
        io::write_all(io::stdout(), &a[..]).unwrap();
        out::write_bytes("\n");
    }
    let here = env::current_dir().unwrap();
    let expected = env::var("SOME_TEST_CWD").unwrap().unwrap();
    if (!bytes::equal(&here[..], &expected[..])) { abort(); }
    let empty = env::var("SOME_TEST_EMPTY").unwrap().unwrap();
    if (len(&empty[..]) != 0) { abort(); }
    let raw = env::var("SOME_TEST_BYTES").unwrap().unwrap();
    if (len(&raw[..]) != 1 || raw[0] != 255) { abort(); }
    match (env::var("SOME_TEST_MISSING").unwrap()) {
        Option::None => {},
        Option::Some(_) => abort(),
    }
    let _ = env::var("").unwrap_err();
    let _ = env::var("bad=key").unwrap_err();
    let _ = env::var("a\0b").unwrap_err();
    if (os::pid() == 0 || os::cpu_count() == 0) { abort(); }
    out::write_bytes(os::name());
}
"#;

#[test]
fn program_bytes_and_process_queries_agree_across_backends() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let raw = std::ffi::OsStr::from_bytes(&[255]);
    let system: &[u8] = if cfg!(target_os = "macos") {
        b"darwin"
    } else {
        b"linux"
    };
    native::for_each_command(SOURCE, &[false, true], |backend, mut cmd| {
        cmd.current_dir(&root)
            .env("SOME_TEST_CWD", &root)
            .env("SOME_TEST_EMPTY", "")
            .env("SOME_TEST_BYTES", raw)
            .env_remove("SOME_TEST_MISSING");
        let empty = native::run_command(&mut cmd).unwrap();
        assert!(empty.status.success(), "{empty:?}");
        assert_eq!(empty.stdout, system);
        if backend == native::Backend::Interpreter {
            cmd.arg("--");
        }
        cmd.args(["--help", "two words", "", "--"]).arg(raw);
        let output = native::run_command(&mut cmd).unwrap();
        assert!(output.status.success(), "{output:?}");
        let mut expected = b"--help\ntwo words\n\n--\n\xff\n".to_vec();
        expected.extend_from_slice(system);
        assert_eq!(output.stdout, expected);
    });
}

#[test]
fn only_run_accepts_a_program_argument_list() {
    for command in ["check", "build", "dump"] {
        let mut compiler = Command::new(env!("CARGO_BIN_EXE_some-lang"));
        compiler.arg(command);
        if command == "dump" {
            compiler.arg("mir");
        }
        let output = compiler
            .args(["unused.lang", "--", "--help"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&output.stderr).contains("only run"));
    }
}
