use some_lang::driver::{check_main, compile_file, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;
use std::path::Path;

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
fn checked_stdout_uses_the_io_library() {
    let ordinary =
        check(r#"import /fmt/raw as out; fn main() -> void { out::write_bytes("real"); }"#)
            .unwrap();
    assert!(
        matches!(execute_checked(&ordinary, ExecutionLimits::unlimited()), ExecutionOutcome::Returned {output,..} if output==b"real")
    );
}

#[test]
fn a_descriptor_keeps_its_file_borrowed_and_its_number_private() {
    for body in [
        "let copy = io::descriptor(&file); io::close(move file).unwrap(); io::write_all(copy, text).unwrap();",
        "let forged = io::File { raw: 1 };",
        "let raw = file.raw;",
        "let io::File { raw: n } = move file;",
        "let first = io::stdout(); let raw = first.raw;",
    ] {
        let source = format!(
            r#"import /io as io;
            import /unwrap;
            fn trial(file: io::File, text: &[u8]) -> void {{ {body} }}
            fn main() -> void {{
                trial(io::create("example").unwrap(), "x");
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
        import /unwrap;
        fn partial(src: &[u8]) -> Result<usize, IoError> {
            if (len(src) == 3 && src[0] == 97) { return Result::Ok(2); }
            if (len(src) == 1 && src[0] == 99) { return Result::Ok(1); }
            abort()
        }
        fn stuck(src: &[u8]) -> Result<usize, IoError> { Result::Ok(0) }
        fn broken(src: &[u8]) -> Result<usize, IoError> { Result::Err(IoError::Os(9)) }
        fn main() -> void {
            bytes::write_all_with("abc", partial).unwrap();
            bytes::write_all_with("", broken).unwrap();
            match (bytes::write_all_with("a", stuck).unwrap_err()) {
                IoError::WriteZero => {}, _ => abort(),
            }
            match (bytes::write_all_with("a", broken).unwrap_err()) {
                IoError::Os(9) => {}, _ => abort(),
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

#[test]
fn files_streams_and_formatters() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("output");
    let source = r#"
        import /io as io;
        import /fmt as fmt;
        import /unwrap;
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
                @(fmt::write_fmt) { &mut out, "{} {}", distance, n }?;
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
            let _ = @(fmt::write_fmt) { &mut bad, "x" }.unwrap_err();
            let _ = @(fmt::write_fmt) { &mut bad, "" }.unwrap_err();
            let message = "done";
            @(fmt::try_eprintln) { message }
        }
        fn main() -> void { exercise().unwrap(); }"#
        .replace("FILE_PATH", path.to_str().unwrap());
    native::for_each_command(&source, &[false, true], |_, mut command| {
        let output = native::run_command(&mut command).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"-8m 1e-6!");
        assert_eq!(output.stderr, b"done\n");
        assert_eq!(std::fs::read(&path).unwrap(), output.stdout);
        std::fs::remove_file(&path).unwrap();
    });
}

#[test]
fn a_fallible_line_write_requires_its_result_to_be_used() {
    let error = check(
        r#"import /fmt as fmt;
           fn main() -> void { @(fmt::try_println) { "unchecked" }; }"#,
    )
    .unwrap_err();
    assert!(
        error.contains("discards a value of type `Result<void,"),
        "{error}"
    );
    assert!(error.contains("let _ ="), "{error}");
}

#[test]
fn closed_pipe_line_writes_return_an_error_or_abort() {
    for (name, other) in [("println", "stderr"), ("eprintln", "stdout")] {
        let source = format!(
            r#"import /io as io;
            import /fmt as fmt;
            import /unwrap;
            fn main() -> void {{
                let error = @(fmt::try_{name}) {{ "" }}.unwrap_err();
                match (error) {{
                    io::IoError::Os({epipe}) => io::write_all(io::{other}(), "caught\n").unwrap(),
                    _ => abort(),
                }}
                @(fmt::{name}) {{ "unwritable" }};
            }}"#,
            epipe = libc::EPIPE,
        );
        native::for_each_command(&source, &[false, true], |_, mut command| {
            let (reader, writer) = std::io::pipe().unwrap();
            drop(reader);
            let output = if name == "println" {
                command.stdout(writer).output().unwrap()
            } else {
                command.stderr(writer).output().unwrap()
            };
            let marker = if name == "println" {
                &output.stderr
            } else {
                &output.stdout
            };
            assert!(marker.starts_with(b"caught\n"), "{name}: {output:?}");
            assert_eq!(
                output.status.code(),
                Some(some_lang::driver::EXIT_SOURCE_ABORT)
            );
        });
    }
}

#[test]
fn closed_stdout_pipe_returns_epipe_for_write_and_write_all() {
    let source = format!(
        r#"import /io as io;
        import /unwrap;
        fn check_writes() -> void {{
            match (io::write(io::stdout(), "a").unwrap_err()) {{
                io::IoError::Os({epipe}) => {{}}, _ => abort(),
            }}
            match (io::write_all(io::stdout(), "b").unwrap_err()) {{
                io::IoError::Os({epipe}) => {{}}, _ => abort(),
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
    );
    native::for_each_command(&source, &[false], |_, mut command| {
        for workers in ["1", "2", "4"] {
            let (reader, writer) = std::io::pipe().unwrap();
            drop(reader);
            let output = command
                .env("SOME_WORKERS", workers)
                .stdout(writer)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
        }
    });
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

#[test]
fn stdin_and_invalid_paths() {
    let source = r#"
        import /io as io;
        import /unwrap;
        fn copy() -> Result<void, io::IoError> {
            let @buf: [u8; 3] = [0,0,0];
            while (true) {
                let n = io::read(io::stdin(), &mut buf[..])?;
                if (n == 0) { break; }
                io::write_all(io::stdout(), &buf[..n])?;
            }
            match (io::open_read("").unwrap_err()) {
                io::IoError::Os(n) => { if (n <= 0) { abort(); } },
                _ => abort(),
            }
            let bad: [u8; 3] = [97,0,98];
            match (io::open_read(&bad[..]).unwrap_err()) {
                io::IoError::Os(n) => { if (n <= 0) { abort(); } },
                _ => abort(),
            }
            Result::Ok(())
        }
        fn main() -> void { copy().unwrap(); }
    "#;
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input");
    let bytes = [0, 1, 255, 2, 0];
    std::fs::write(&input, bytes).unwrap();
    native::for_each_command(source, &[false], |_, mut command| {
        let output = command
            .stdin(std::fs::File::open(&input).unwrap())
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, bytes);
    });
}

#[test]
fn a_parked_pipe_reader_releases_its_only_worker_to_the_writer() {
    let source = r#"
        import /io as io;
        import /unwrap;
        fn read_and_write() -> void {
            let producer = spawn(|| io::write_all(io::stdout(), "ok"));
            let @data: [u8; 2] = [0, 0];
            io::read_exact(io::stdin(), &mut data[..]).unwrap();
            join(move producer).unwrap();
            if (data[0] != 111 || data[1] != 107) { abort(); }
        }
        fn main() -> void { join(spawn(|| read_and_write())); }"#;
    native::for_each_command(source, &[false, true], |_, mut command| {
        let (reader, writer) = std::io::pipe().unwrap();
        let child = command
            .env("SOME_WORKERS", "1")
            .stdin(reader)
            .stdout(writer)
            .spawn()
            .unwrap();
        assert!(native::finish(child).unwrap().success());
    });
}

#[test]
fn io_helpers_handle_short_buffers_empty_files_and_early_eof() {
    let source = r#"
        import /io as io;
        import /unwrap;
        fn check_files() -> Result<void, io::IoError> {
            let @buf: [u8; 2] = [0, 0];
            io::write_file("source", "abcdef")?;
            let src = io::open_read("source")?;
            let dst = io::create("copy")?;
            match (io::copy(io::descriptor(&src), io::descriptor(&dst), &mut buf[0..0]).unwrap_err()) {
                io::IoError::EmptyBuffer => {}, _ => abort(),
            }
            let count = io::copy(io::descriptor(&src), io::descriptor(&dst), &mut buf[..])?;
            io::close(move dst)?;
            if (count != 6) { abort(); }
            io::read_exact(io::descriptor(&src), &mut buf[0..0])?;
            match (io::read_exact(io::descriptor(&src), &mut buf[..]).unwrap_err()) {
                io::IoError::UnexpectedEof => {}, _ => abort(),
            }
            let data = io::read_file("copy", &mut buf[..])?;
            if (len(&data[..]) != 6 || data[5] != 102) { abort(); }
            io::write_file("copy", "")?;
            let empty = io::read_file("copy", &mut buf[..])?;
            if (len(&empty[..]) != 0) { abort(); }
            io::close(move src)
        }
        fn main() -> void { check_files().unwrap(); }
    "#;
    native::for_each_command(source, &[false], |_, mut command| {
        let dir = tempfile::tempdir().unwrap();
        let output =
            native::run_command(command.current_dir(dir.path()).env("SOME_WORKERS", "1")).unwrap();
        assert!(output.status.success(), "{output:?}");
    });
}
