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
fn llvm_output_checks_c_shims_without_a_c_extension() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("main.lang"), "fn main() -> void {}").unwrap();
    fs::write(dir.path().join("shim"), "#error invalid shim\n").unwrap();
    let result = build(
        dir.path(),
        &["main.lang", "--emit-llvm", "--c-shim", "shim"],
    );
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("error: invalid shim"));
    assert!(!dir.path().join("main.ll").exists());
}

#[cfg(unix)]
#[test]
fn symlinked_shim_resolves_headers_relative_to_its_input_path() {
    let dir = tempfile::tempdir().unwrap();
    let common = dir.path().join("common");
    fs::create_dir(&common).unwrap();
    fs::write(common.join("config.h"), "#define VALUE 23\n").unwrap();
    fs::write(
        common.join("binding.c"),
        "#include \"config.h\"\nint32_t configured(void) { return VALUE; }\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(common.join("binding.c"), dir.path().join("shim.c")).unwrap();
    fs::write(dir.path().join("config.h"), "#define VALUE 17\n").unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"import /fmt/raw as out;
           extern "C" fn configured() -> i32 model { model_unknown() }
           fn main() -> void { out::write_i64(unsafe { configured() } as i64); }"#,
    )
    .unwrap();
    success(build(dir.path(), &["main.lang", "--c-shim", "shim.c"]));
    assert_eq!(
        success(Command::new(dir.path().join("main")).output().unwrap()),
        b"17"
    );
}

#[test]
fn debug_locations_do_not_cross_from_scalar_code_to_a_cell_function() {
    let dir = tempfile::tempdir().unwrap();
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/regression/valid/reuse2.lang");
    let ir = dir.path().join("reuse2.ll");
    success(build(
        dir.path(),
        &[
            "--emit-llvm",
            "-g",
            "-O0",
            source.to_str().unwrap(),
            "-o",
            ir.to_str().unwrap(),
        ],
    ));
    let ir = fs::read_to_string(ir).unwrap();
    assert!(ir.contains("!DILocation"));
}

#[test]
fn unborrowed_scalar_fields_do_not_allocate_aggregate_storage() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        struct Point { x: i64; y: i64; }
        fn measure(x: i64) -> i64 {
            let p = Point { x: x, y: x + 1 };
            let copy = p;
            let coords = (copy.y, p.x);
            coords.0 * coords.1
        }
        fn main() -> void { if (measure(3) != 12) { abort(); } }
    "#,
    )
    .unwrap();
    success(build(dir.path(), &["main.lang", "--emit-llvm", "-O0"]));
    let ir = fs::read_to_string(dir.path().join("main.ll")).unwrap();
    let bodies = ir
        .split("\ndefine ")
        .filter_map(|f| {
            let (sig, rest) = f.split_once('\n')?;
            sig.contains("@sl_")
                .then(|| rest.split_once("\n}").unwrap().0)
        })
        .collect::<Vec<_>>();
    assert!(!bodies.is_empty());
    for body in bodies {
        assert!(!body.contains("call void @rt_agg("), "{body}");
    }
    success(build(dir.path(), &["main.lang", "-O2"]));
    assert_eq!(
        success(Command::new(dir.path().join("main")).output().unwrap()),
        b""
    );
}

#[test]
fn returned_records_and_field_borrows_keep_their_storage_identity() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /fmt/raw as out;
        struct Point { x: i64; y: i64; }
        fn point(n: i64) -> Point { Point { x: n, y: n + 1 } }
        fn field(p: &mut Point) -> &mut i64 { &mut (*p).y }
        fn main() -> void {
            let @p = point(4);
            { let r = field(&mut p); *r += 3; }
            out::write_i64(p.y);
        }
    "#,
    )
    .unwrap();
    success(build(dir.path(), &["main.lang", "-O2"]));
    assert_eq!(
        success(Command::new(dir.path().join("main")).output().unwrap()),
        b"8"
    );
}

#[test]
fn llvm_dump_uses_the_checked_multifile_program() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("lib.lang"), "export fn value() -> i64 { 42 }").unwrap();
    fs::write(
        dir.join("main.lang"),
        "import /fmt/raw as out; import ./lib as lib; fn main() -> void { out::write_i64(lib::value()); }",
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
    fs::write(
        dir.join("main.lang"),
        "import /fmt/raw as out; fn main() -> void { out::write_i64(5); }",
    )
    .unwrap();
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

#[test]
fn debug_rebuild_preserves_imported_source_lines() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let dump = Path::new(env!("SOME_LANG_LLC")).with_file_name("llvm-dwarfdump");
    fs::write(
        dir.join("main.lang"),
        "import ./lib as lib;\nfn main() -> void { lib::show(); }",
    )
    .unwrap();
    for value in [17, 29] {
        fs::write(
            dir.join("lib.lang"),
            format!("import /fmt/raw as out; export fn show() -> void {{\n    out::write_i64({value});\n}}"),
        )
        .unwrap();
        success(build(dir, &["main.lang", "-g", "-o", "sample"]));
        assert_eq!(
            success(Command::new(dir.join("sample")).output().unwrap()),
            value.to_string().as_bytes()
        );
        let dwarf = if cfg!(target_os = "macos") {
            "sample.dSYM/Contents/Resources/DWARF/sample"
        } else {
            "sample"
        };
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
        if cfg!(target_os = "macos") {
            let uuid = |s: String| s.split_whitespace().nth(1).unwrap().to_owned();
            assert_eq!(
                uuid(inspect("--uuid", "sample")),
                uuid(inspect("--uuid", dwarf))
            );
        }
        let lines = inspect("--debug-line", dwarf);
        for name in ["lib.lang", "main.lang"] {
            assert!(lines.contains(name), "{lines}");
        }
    }
}

#[test]
fn explicit_abort_reports_its_source_without_debug_symbols() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("stop.lang"),
        "export fn stop() -> void {\n    abort();\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./stop as lib;\nfn main() -> void {\n    lib::stop();\n}\n",
    )
    .unwrap();
    success(build(dir, &["main.lang", "-O2"]));
    let native = Command::new(dir.join("main")).output().unwrap();
    assert_eq!(native.status.code(), Some(3));
    let trace = String::from_utf8(native.stderr).unwrap();
    assert!(trace.contains("stop.lang:2:5"), "{trace}");
    assert!(
        trace.contains("backtrace:\n  0: stop.lang::stop\n"),
        "{trace}"
    );
    assert!(
        trace.contains("  1: main.lang::main\n") && trace.contains("main.lang:3:5"),
        "{trace}"
    );
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let status = Command::new(dir.join("main"))
        .stderr(writer)
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(3));

    let interpreted = Command::new(CLI)
        .current_dir(dir)
        .args(["run", "main.lang"])
        .output()
        .unwrap();
    assert_eq!(interpreted.status.code(), Some(3));
    let trace = String::from_utf8(interpreted.stderr).unwrap();
    assert!(trace.contains("stop.lang:2:5"), "{trace}");
    assert!(
        trace.contains("called at") && trace.contains("main.lang:3:5"),
        "{trace}"
    );
}

#[test]
fn standalone_executable_prints_checked_abort_frames_in_call_order() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("math.lang"),
        "export fn divide(n: i64) -> i64 {\n    99 / n\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./math as math;\nfn main() -> void {\n    let ans = math::divide(0);\n}\n",
    )
    .unwrap();
    let install = tempfile::tempdir().unwrap();
    for flags in [&["-O0"][..], &["-O2"][..], &["-O2", "-g"][..]] {
        let args = [&["main.lang"][..], flags].concat();
        success(build(dir, &args));
        let binary = install.path().join("renamed program");
        fs::copy(dir.join("main"), &binary).unwrap();
        let result = Command::new(&binary)
            .current_dir(install.path())
            .env("PATH", "")
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(3));
        assert!(result.stdout.is_empty());
        let trace = String::from_utf8(result.stderr).unwrap();
        let lines: Vec<_> = trace.lines().collect();
        assert_eq!(lines.len(), 6, "{trace}");
        assert_eq!(lines[0], "program aborted: division by zero");
        assert_eq!(lines[1], "backtrace:");
        assert_eq!(lines[2], "  0: math.lang::divide");
        assert!(lines[3].ends_with("math.lang:2:8"), "{trace}");
        assert_eq!(lines[4], "  1: main.lang::main");
        assert!(lines[5].ends_with("main.lang:3:15"), "{trace}");
    }
}

#[test]
fn backtrace_reaches_main_across_recursive_task_stack_segments() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        "import /fmt as fmt;
fn walk(n: i64) -> void {
    if (n == 0) { abort(); }
    walk(n - 1);
    @(fmt::println) { n };
}
fn main() -> void {
    walk(160);
}
",
    )
    .unwrap();
    for level in ["-O0", "-O2"] {
        success(build(dir, &["main.lang", level]));
        let result = Command::new(dir.join("main")).output().unwrap();
        assert_eq!(result.status.code(), Some(3));
        let trace = String::from_utf8(result.stderr).unwrap();
        assert!(trace.contains("  0: main.lang::walk\n"), "{trace}");
        assert_eq!(trace.matches("main.lang:4:5\n").count(), 160, "{trace}");
        assert!(trace.contains("  161: main.lang::main\n"), "{trace}");
        assert!(trace.ends_with("main.lang:8:5\n"), "{trace}");
    }
}

#[test]
fn stripped_scalar_executable_prints_the_inline_call_chain() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("inline.lang"),
        "\
fn half(n: i64) -> i64 {
    7 / n
}
fn relay(n: i64) -> i64 {
    half(n)
}
fn main() -> void {
    let value = relay(0);
}
",
    )
    .unwrap();
    success(build(dir, &["inline.lang", "-O2"]));
    let binary = dir.join("inline");
    success(Command::new("strip").arg(&binary).output().unwrap());
    let result = Command::new(binary).output().unwrap();
    assert_eq!(result.status.code(), Some(3));
    let trace = String::from_utf8(result.stderr).unwrap();
    let file = dir.join("inline.lang").canonicalize().unwrap();
    let file = file.display();
    assert_eq!(trace, format!(
        "program aborted: division by zero\nbacktrace:\n  0: half\n     at {file}:2:7\n  1: relay\n     at {file}:5:5\n  2: main\n     at {file}:8:17\n"
    ));
}
