#![cfg(feature = "native")]

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const CLI: &str = env!("CARGO_BIN_EXE_some-lang");

fn build(dir: &Path, args: &[&str]) -> Output {
    Command::new(CLI)
        .current_dir(dir)
        .arg("build")
        .args(args)
        .output()
        .unwrap()
}

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn llvm_dump_uses_the_checked_multifile_program() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("lib.lang"), "export fn value() -> i64 { 42 }").unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./lib as lib; fn main() -> void { print_i64(lib::value()); }",
    )
    .unwrap();
    success(build(dir, &["main.lang", "--emit-llvm", "-g"]));
    let module = fs::read_to_string(dir.join("main.ll")).unwrap();
    for marker in [
        "target datalayout",
        "define",
        "@main(",
        "lib.lang",
        "main.lang",
        "!DILocation",
    ] {
        assert!(module.contains(marker), "missing {marker}");
    }
    let result = build(dir, &["main.lang", "-o", "lib.lang"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("overwrite source file"));
    assert_eq!(
        fs::read_to_string(dir.join("lib.lang")).unwrap(),
        "export fn value() -> i64 { 42 }"
    );
}

#[test]
fn failed_check_or_link_preserves_the_executable() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.lang"), "fn main() -> void { print_i64(5); }").unwrap();
    success(build(dir, &["main.lang"]));
    let exe = dir.join("main");
    let binary = fs::read(&exe).unwrap();
    let bad_link = Command::new(CLI)
        .current_dir(dir)
        .env("SOME_LANG_CLANG", dir.join("missing-clang"))
        .args(["build", "main.lang"])
        .output()
        .unwrap();
    assert!(!bad_link.status.success());
    assert_eq!(fs::read(&exe).unwrap(), binary);
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { let x: i64 = true; }",
    )
    .unwrap();
    assert_eq!(build(dir, &["main.lang"]).status.code(), Some(1));
    assert_eq!(success(Command::new(&exe).output().unwrap()), b"5");
}

#[cfg(target_os = "macos")]
#[test]
fn debug_rebuild_updates_the_dsym_and_preserves_imported_source_lines() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let dump = std::env::var_os("LLVM_SYS_231_PREFIX")
        .map(|prefix| Path::new(&prefix).join("bin/llvm-dwarfdump"))
        .unwrap_or_else(|| "llvm-dwarfdump".into());
    fs::write(
        dir.join("main.lang"),
        "import ./lib as lib;\nfn main() -> void { lib::show(); }",
    )
    .unwrap();
    for value in [17, 29] {
        fs::write(
            dir.join("lib.lang"),
            format!("export fn show() -> void {{\n    print_i64({value});\n}}"),
        )
        .unwrap();
        success(build(dir, &["main.lang", "-g", "-o", "sample"]));
        assert_eq!(
            success(Command::new(dir.join("sample")).output().unwrap()),
            value.to_string().as_bytes()
        );
        let dwarf = "sample.dSYM/Contents/Resources/DWARF/sample";
        let inspect = |flag: &str, file: &str| {
            String::from_utf8(success(
                Command::new(&dump)
                    .current_dir(dir)
                    .args([flag, file])
                    .output()
                    .unwrap(),
            ))
            .unwrap()
        };
        inspect("--verify", dwarf);
        let uuid = |s: String| s.split_whitespace().nth(1).unwrap().to_owned();
        assert_eq!(
            uuid(inspect("--uuid", "sample")),
            uuid(inspect("--uuid", dwarf))
        );
        let lines = inspect("--debug-line", dwarf);
        for name in ["lib.lang", "main.lang"] {
            assert!(lines.contains(name), "{lines}");
        }
    }
}
