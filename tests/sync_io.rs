use some_lang::driver::{
    check_main, compile_file, compile_mir_test_source, compile_source, execute_checked,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, UnsupportedFeature};
use some_lang::source::SourceMap;
use std::path::Path;

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

fn check(source: &str) -> Result<some_lang::driver::CheckedProgram, String> {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(&entry, source).unwrap();
    let mut map = SourceMap::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    compile_file(&mut map, &entry, Some(&root))
        .and_then(|p| check_main(p, &Default::default()))
        .map_err(|errors| {
            errors
                .iter()
                .map(|e| e.render_plain(&map))
                .collect::<Vec<_>>()
                .join("\n")
        })
}

#[test]
fn only_mir_fixtures_can_emit_observations() {
    let source = r#"fn main() -> void { test_emit("fixture"); }"#;
    assert!(compile_source("main.lang", source).is_err());
    let fixture = check_main(
        compile_mir_test_source("main.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    assert!(
        matches!(execute_checked(&fixture, ExecutionLimits::unlimited()), ExecutionOutcome::Returned { output, .. } if output == b"fixture")
    );
    let ordinary = check(r#"fn main() -> void { print("real"); }"#).unwrap();
    assert!(
        matches!(execute_checked(&ordinary, ExecutionLimits::unlimited()), ExecutionOutcome::Unsupported { feature: UnsupportedFeature::ForeignCall, output, .. } if output.is_empty())
    );
}

#[test]
fn a_descriptor_keeps_its_file_borrowed_and_its_number_private() {
    for body in [
        "let copy = io::descriptor(&file); io::close(move file); io::write_all(copy, text);",
        "let forged = io::File { raw: 1 };",
        "let raw = file.raw;",
        "let io::File { raw: n } = move file;",
        "let first = io::stdout(); let raw = first.raw;",
    ] {
        let source = format!(
            r#"import /io as io;
            fn trial(file: io::File, text: &[u8]) -> void {{ {body} }}
            fn main() -> void {{
                match (io::create("example")) {{
                    Result::Ok(file) => trial(move file, "x"), Result::Err(_) => abort(),
                }}
            }}"#
        );
        assert!(check(&source).is_err(), "accepted {body}");
    }
}

#[test]
fn short_writes_retry_the_unwritten_suffix() {
    let program = check(
        r#"
        import /io/bytes as bytes;
        import /io/error;
        fn partial(src: &[u8]) -> Result<usize, IoError> {
            if (len(src) == 3 && src[0] == 97) { return Result::Ok(2); }
            if (len(src) == 1 && src[0] == 99) { return Result::Ok(1); }
            abort()
        }
        fn stuck(src: &[u8]) -> Result<usize, IoError> { Result::Ok(0) }
        fn broken(src: &[u8]) -> Result<usize, IoError> { Result::Err(IoError::Os(9)) }
        fn main() -> void {
            match (bytes::write_all_with("abc", partial)) {
                Result::Ok(()) => {}, _ => abort(),
            }
            match (bytes::write_all_with("", broken)) {
                Result::Ok(()) => {}, _ => abort(),
            }
            match (bytes::write_all_with("a", stuck)) {
                Result::Err(IoError::WriteZero) => {}, _ => abort(),
            }
            match (bytes::write_all_with("a", broken)) {
                Result::Err(IoError::Os(9)) => {}, _ => abort(),
            }
        }
    "#,
    )
    .unwrap();
    assert!(matches!(
        execute_checked(&program, ExecutionLimits::unlimited()),
        ExecutionOutcome::Returned { .. }
    ));
}

#[cfg(feature = "native")]
#[test]
fn native_files_streams_and_formatters() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("output");
    let source = r#"
        import /io as io;
        import /fmt as fmt;
        struct Distance { value: i64; }
        impl fmt::format(v: &Distance, out: &mut fmt::Formatter) {
            fmt::format(&(*v).value, out);
            fmt::write_bytes(out, "m");
        }
        fn exercise() -> Result<void, io::IoError> {
            let path = "FILE_PATH";
            let file = io::create(path)?;
            {
                let @out = fmt::formatter(io::descriptor(&file));
                let distance = Distance { value: -8 };
                let n: f64 = 1e-6;
                fmt::write_fmt(&mut out, "{} {}", &[&distance, &n])?;
            }
            io::close(move file)?;
            {
                let added = io::append(path)?;
                io::write_all(io::descriptor(&added), "!")?;
            }
            let input = io::open_read(path)?;
            let @buf: [u8; 10] = [99,99,99,99,99,99,99,99,99,99];
            let n = io::read(io::descriptor(&input), &mut buf[..])?;
            if (n != 9 || buf[9] != 99) { abort(); }
            io::write_all(io::stdout(), &buf[..n])?;
            if (io::read(io::descriptor(&input), &mut buf[..])? != 0) { abort(); }
            let @bad = fmt::formatter(io::descriptor(&input));
            match (fmt::write_fmt(&mut bad, "x", &[])) {
                Result::Ok(()) => abort(), Result::Err(_) => {},
            }
            match (fmt::write_fmt(&mut bad, "", &[])) {
                Result::Ok(()) => abort(), Result::Err(_) => {},
            }
            fmt::eprintln("done", &[])
        }
        fn main() -> void {
            match (exercise()) { Result::Ok(()) => {}, Result::Err(_) => abort(), }
        }"#
    .replace("FILE_PATH", path.to_str().unwrap());
    let program = check(&source).unwrap();
    for optimized in [false, true] {
        let output = native::run(&program, optimized).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"-8m 1e-6!");
        assert_eq!(output.stderr, b"done\n");
        assert_eq!(std::fs::read(&path).unwrap(), output.stdout);
    }
}

#[cfg(feature = "native")]
#[test]
fn closed_stdout_pipe_returns_epipe_for_write_and_write_all() {
    let program = check(&format!(
        r#"import /io as io;
        fn check_writes() -> void {{
            match (io::write(io::stdout(), "a")) {{
                Result::Err(io::IoError::Os({epipe})) => {{}}, _ => abort(),
            }}
            match (io::write_all(io::stdout(), "b")) {{
                Result::Err(io::IoError::Os({epipe})) => {{}}, _ => abort(),
            }}
        }}
        fn main() -> void {{
            let a = spawn(|| check_writes());
            let b = spawn(|| check_writes());
            check_writes();
            join(move a);
            join(move b);
        }}"#,
        epipe = libc::EPIPE,
    ))
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("broken_pipe");
    some_lang::native::build(&program, &exe, Default::default()).unwrap();
    for workers in ["1", "2", "4"] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let output = std::process::Command::new(&exe)
            .env("SOME_WORKERS", workers)
            .stdout(writer)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}

#[cfg(feature = "native")]
fn io_fixture(inputs: &[&str]) {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("fixture");
    let target = some_lang::native::NativeTarget::from_env().unwrap();
    let clang = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let result = std::process::Command::new(clang)
        .args(["-target", target.triple()])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-std=c11", "-pthread", "src/native/io.c"])
        .args(inputs)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let output =
        native::run_command(std::process::Command::new(&exe).current_dir(dir.path())).unwrap();
    assert!(output.status.success(), "{output:?}");
}

#[cfg(feature = "native")]
#[test]
fn write_preserves_host_sigpipe_policy() {
    io_fixture(&["tests/support/native/native_sigpipe.c"]);
}

#[cfg(feature = "native")]
#[test]
fn concurrent_io_preserves_descriptor_state_and_short_counts() {
    let target = some_lang::native::NativeTarget::from_env().unwrap();
    let backend = if target.is_darwin() {
        "src/native/io_darwin.c"
    } else {
        "src/native/io_linux.c"
    };
    io_fixture(&[
        "tests/support/native/native_async_io.c",
        "src/native/io_async.c",
        backend,
        "-lutil",
    ]);
}

#[cfg(feature = "native")]
#[test]
fn native_stdin_and_invalid_paths() {
    let program = check(
        r#"
        import /io as io;
        fn copy() -> Result<void, io::IoError> {
            let @buf: [u8; 3] = [0,0,0];
            while (true) {
                let n = io::read(io::stdin(), &mut buf[..])?;
                if (n == 0) { break; }
                io::write_all(io::stdout(), &buf[..n])?;
            }
            match (io::open_read("")) {
                Result::Err(io::IoError::Os(n)) => { if (n <= 0) { abort(); } },
                _ => abort(),
            }
            let bad: [u8; 3] = [97,0,98];
            match (io::open_read(&bad[..])) {
                Result::Err(io::IoError::Os(n)) => { if (n <= 0) { abort(); } },
                _ => abort(),
            }
            Result::Ok(())
        }
        fn main() -> void {
            match (copy()) { Result::Ok(()) => {}, Result::Err(_) => abort(), }
        }
    "#,
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("copy");
    let input = dir.path().join("input");
    let bytes = [0, 1, 255, 2, 0];
    std::fs::write(&input, bytes).unwrap();
    some_lang::native::build(&program, &exe, Default::default()).unwrap();
    let output = std::process::Command::new(exe)
        .stdin(std::fs::File::open(input).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, bytes);
}

#[cfg(feature = "native")]
#[test]
fn a_parked_pipe_reader_releases_its_only_worker_to_the_writer() {
    let program = check(
        r#"
        import /io as io;
        fn main() -> void {
            let producer = spawn(|| io::write_all(io::stdout(), "ok"));
            let @data: [u8; 2] = [0, 0];
            match (io::read_exact(io::stdin(), &mut data[..])) {
                Result::Ok(()) => {}, _ => abort(),
            }
            match (join(move producer)) { Result::Ok(()) => {}, _ => abort(), }
            if (data[0] != 111 || data[1] != 107) { abort(); }
        }"#,
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("pipe");
    for optimize in [false, true] {
        some_lang::native::build(
            &program,
            &exe,
            some_lang::native::BuildOptions {
                optimize,
                ..Default::default()
            },
        )
        .unwrap();
        let (reader, writer) = std::io::pipe().unwrap();
        let child = std::process::Command::new(&exe)
            .env("SOME_WORKERS", "1")
            .stdin(reader)
            .stdout(writer)
            .spawn()
            .unwrap();
        assert!(native::finish(child).unwrap().success());
    }
}

#[cfg(feature = "native")]
#[test]
fn io_helpers_handle_short_buffers_empty_files_and_early_eof() {
    let program = check(
        r#"
        import /io as io;
        fn check_files() -> Result<void, io::IoError> {
            let @buf: [u8; 2] = [0, 0];
            io::write_file("source", "abcdef")?;
            let src = io::open_read("source")?;
            let dst = io::create("copy")?;
            match (io::copy(io::descriptor(&src), io::descriptor(&dst), &mut buf[0..0])) {
                Result::Err(io::IoError::EmptyBuffer) => {}, _ => abort(),
            }
            let count = io::copy(io::descriptor(&src), io::descriptor(&dst), &mut buf[..])?;
            io::close(move dst)?;
            if (count != 6) { abort(); }
            io::read_exact(io::descriptor(&src), &mut buf[0..0])?;
            match (io::read_exact(io::descriptor(&src), &mut buf[..])) {
                Result::Err(io::IoError::UnexpectedEof) => {}, _ => abort(),
            }
            let data = io::read_file("copy", &mut buf[..])?;
            if (len(&data[..]) != 6 || data[5] != 102) { abort(); }
            io::write_file("copy", "")?;
            let empty = io::read_file("copy", &mut buf[..])?;
            if (len(&empty[..]) != 0) { abort(); }
            io::close(move src)
        }
        fn main() -> void { match (check_files()) { Result::Ok(()) => {}, _ => abort(), } }
    "#,
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("helpers");
    some_lang::native::build(&program, &exe, Default::default()).unwrap();
    let output = native::run_command(
        std::process::Command::new(exe)
            .current_dir(dir.path())
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert!(output.status.success(), "{output:?}");
}
