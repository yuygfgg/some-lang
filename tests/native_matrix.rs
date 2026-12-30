#[path = "support/native.rs"]
mod native;

#[test]
fn indexed_and_strided_views_transfer_the_same_rows() {
    let source = include_str!("support/native/row_views.lang");
    let program = some_lang::driver::compile_source("row_views.lang", source).unwrap();
    let checked = some_lang::driver::check_main(program, &Default::default()).unwrap();
    native::expect(&checked, &[false, true], 0, b"");
}

// The interpreter materializes the initial row table and limits its size.
// The native runtime can represent this entire zero-column domain directly.
#[cfg(feature = "native")]
#[test]
fn compact_views_never_compute_an_unused_row_past_the_end() {
    let source = r#"
        import /unwrap;
        fn main() -> void {
            let n: usize = 18446744073709551615;
            let @m: Matrix<i64> = matrix_from_values(n, 0, []);
            let v = matrix_rows(&mut m);
            let layout = RowLayout { first: 0, count: n, step: 1 };
            let whole = try_row_layout(move v, layout).unwrap();
            let (prefix, last) = split_rows(move whole, n - 1);
            let single = RowLayout { first: n - 1, count: 1, step: n };
            let @tail = try_row_layout(move last, single).unwrap();
            let row = take_row(&mut tail).unwrap();
            let empty = RowLayout { first: n, count: 0, step: n };
            tail = try_row_layout(move tail, empty).unwrap();
            append_rows(&mut tail, move row);
            let all = recombine_rows(move tail, move prefix);
            if (row_count(&all) != n) { abort(); }
        }
    "#;
    let program = some_lang::driver::compile_source("large_rows.lang", source).unwrap();
    let checked = some_lang::driver::check_main(program, &Default::default()).unwrap();
    for optimize in [false, true] {
        let output = native::run(&checked, optimize).unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}

#[cfg(feature = "native")]
#[test]
fn native_row_storage_tracks_the_live_layout() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("rows");
    let target = some_lang::native::NativeTarget::from_env().unwrap();
    let build = std::process::Command::new(env!("SOME_LANG_BITCODE_CLANG"))
        .args(["-target", target.triple(), "-std=c11", "-pthread", "-O2"])
        .args(["-Isrc/native", "tests/support/native/native_matrix.c", "-o"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let output = native::run_binary(&binary).unwrap();
    assert!(output.status.success(), "{output:?}");
    for (mode, error) in [
        ("append", "overlapping row views"),
        ("recombine", "overlapping row views"),
        ("incomplete", "incomplete row coverage"),
        ("source", "incompatible row views"),
    ] {
        let output = native::run_command(std::process::Command::new(&binary).arg(mode)).unwrap();
        assert_eq!(output.status.code(), Some(3), "{output:?}");
        assert_eq!(String::from_utf8_lossy(&output.stderr).trim(), error);
    }
}
