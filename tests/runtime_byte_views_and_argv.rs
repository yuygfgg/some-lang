//! Runtime/CLI audit fixes for slice-backed byte intrinsics, non-UTF-8 argv,
//! partial aggregate initialization, loop temporary destinations, and runtime
//! authority over generator/matrix resource invariants.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    build_runtime_program, check_main, compile_source, execute_checked, run_cli, CheckedProgram,
    CompiledProgram, EXIT_SOURCE_REJECTED, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::ids::BodyId;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};
use some_lang::source::SourceMap;

fn compile(text: &str) -> CompiledProgram {
    compile_source("audit2_runtime_cli.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn output_of(outcome: ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn run_checked(text: &str) -> Vec<u8> {
    output_of(execute_checked(
        &checked(text),
        ExecutionLimits::unlimited(),
    ))
}

fn main_body(program: &CompiledProgram) -> BodyId {
    let definition = program.entry_main().expect("main").def_id;
    *program.body_of.get(&definition).expect("main body")
}

/// Execute the compiled main without asking the static checker. This isolates
/// concrete runtime behavior for programs whose analysis disposition is owned
/// by another subsystem.
fn run_unchecked(text: &str) -> ExecutionOutcome {
    let program = compile(text);
    let main = main_body(&program);
    let runtime = build_runtime_program(&program);
    Machine::new(&runtime, ExecutionLimits::unlimited()).execute(main)
}

fn assert_resource_violation(text: &str) {
    let diagnostics = check_main(compile(text), &AnalysisLimits::default())
        .expect_err("the capability checker must reject this operation");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            some_lang::diagnostic::DiagnosticCode::Capability(_)
        )),
        "{diagnostics:?}"
    );
    let outcome = run_unchecked(text);
    assert!(
        matches!(outcome, ExecutionOutcome::ResourceViolation { .. }),
        "{outcome:?}"
    );
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-audit2-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

#[test]
fn shared_reborrow_keeps_its_shared_parent_readable() {
    assert_eq!(
        run_checked(
            r#"
            import /fmt/raw as out;
            struct Decl { tree: &[u8]; text: &[u8]; }
            fn source(d: &Decl) -> &[u8] { &(*d).text[0..1] }
            fn read(d: &Decl) -> void {
                let name = source(d);
                out::write_bytes((*d).tree);
                out::write_bytes((*d).text);
                out::write_bytes(name);
            }
            fn main() -> void {
                let d = Decl { tree: "a", text: "bc" };
                read(&d);
            }
            "#,
        ),
        b"abcb"
    );
}

#[test]
fn an_exclusive_parent_can_read_alongside_shared_children() {
    assert_eq!(
        run_checked(
            r#"
            import /fmt/raw as out;
            struct Cursor { data: Array<u8>; pos: usize; }
            fn at(data: &[u8], pos: usize) -> u8 { data[pos] }
            fn read(c: &mut Cursor) -> u8 {
                at(&(*c).data[..], (*c).pos)
            }
            fn main() -> void {
                let @cursor = Cursor { data: [7, 8], pos: 1 };
                out::write_i64(read(&mut cursor) as i64);
                let @x = 5;
                let parent = &mut x;
                let child = &*parent;
                out::write_i64(*parent + *child);
                drop child;
                *parent = 3;
                drop parent;
                out::write_i64(x);
            }
            "#,
        ),
        b"8103"
    );
}

#[test]
fn shared_reborrows_do_not_grant_write_or_override_exclusive_authority() {
    for conflict in [
        "let r = &x; let c = &mut *r;",
        "let r = &x; let c = &*r; *r = 2;",
        "let r = &mut x; let c = &*r; *r = 2;",
        "let r = &mut x; let c = &mut *r; let v = *r;",
    ] {
        assert_resource_violation(&format!(
            "fn main() -> void {{ let @x: i64 = 1; {conflict} drop c; drop r; }}"
        ));
    }
}

#[test]
fn print_and_parse_accept_array_inline_and_subslice_byte_views() {
    assert_eq!(
        run_checked("import /fmt/raw as out; fn main() -> void { let a: Array<u8> = [65, 66]; out::write_bytes(&a[..]); }\n"),
        b"AB"
    );
    assert_eq!(
        run_checked("import /fmt/raw as out; fn main() -> void { let a: [u8; 3] = [65, 66, 67]; out::write_bytes(&a[..]); }\n"),
        b"ABC"
    );
    assert_eq!(
        run_checked("import /fmt/raw as out; fn main() -> void { let a: Array<u8> = [65, 66, 67]; out::write_bytes(&a[1..3]); }\n"),
        b"BC"
    );
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             import /unwrap;\n\
             fn main() -> void {\n\
                 let a: Array<u8> = [52, 50];\n\
                 out::write_i64(parse_i64(&a[..]).unwrap_or(-1));\n\
             }\n"
        ),
        b"42"
    );
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             import /unwrap;\n\
             fn main() -> void {\n\
                 let a: [u8; 3] = [45, 52, 50];\n\
                 out::write_i64(parse_i64(&a[..]).unwrap_or(-1));\n\
             }\n"
        ),
        b"-42"
    );
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             import /unwrap;\n\
             fn main() -> void {\n\
                 let a: Array<u8> = [52, 50];\n\
                 let s = &a[..];\n\
                 out::write_i64(parse_i64(&s[..]).unwrap_or(-1));\n\
             }\n"
        ),
        b"42"
    );
}

#[test]
fn print_consumes_both_split_half_shared_views() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: Array<u8> = [65, 66, 67];\n\
        let (l, r) = split_at(&mut a[..], 1);\n\
        out::write_bytes(&*l);\n\
        out::write_bytes(&*r);\n\
    }\n";
    assert_eq!(run_checked(source), b"ABC");
}

#[test]
fn shared_array_literals_evaluate_once_and_drop_call_owners_on_return() {
    let source = r#"
        import /fmt/raw as out;
        fn log(x: i64) -> i64 { out::write_i64(x); x }
        fn pair(a: &[i64], b: &[i64]) -> void { out::write_i64(a[0] + b[0]); }
        fn count(xs: &[i64]) -> i64 { len(xs) as i64 }
        fn read(xs: &[&i64]) -> void { out::write_i64(*xs[0]); }
        fn main() -> void {
            pair(&[log(1)], &[log(2)]);
            out::write_i64(count(&[]));
            out::write_bytes(&[65, 66]);
            let @x = 4;
            read(&[&x]);
            x = 5;
            out::write_i64(x);
        }
    "#;
    assert_eq!(run_checked(source), b"1230AB45");
}

#[test]
fn call_cannot_return_a_slice_backed_by_its_argument_temporary() {
    let source = r#"
        import /fmt/raw as out;
        fn id(xs: &[i64]) -> &[i64] { xs }
        fn main() -> void { let xs = id(&[1, 2]); out::write_i64(xs[0]); }
    "#;
    assert_resource_violation(source);
}

#[test]
fn borrowed_literal_argument_does_not_shorten_another_argument_loan() {
    let source = r#"
        import /fmt/raw as out;
        struct Counter { n: i64; }
        fn counter() -> Counter { Counter { n: 6 } }
        fn first(n: &i64, bytes: &[u8]) -> &i64 { out::write_bytes(bytes); n }
        fn main() -> void {
            let r = first(&counter().n, &[65]);
            out::write_i64(*r);
        }
    "#;
    assert_eq!(run_checked(source), b"A6");
}

#[test]
fn non_utf8_argv_is_a_structured_exit_two_without_panicking() {
    #[cfg(unix)]
    {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;
        use std::process::Command;

        let argument = OsString::from_vec(b"run\xff".to_vec());
        let output = Command::new(env!("CARGO_BIN_EXE_some-lang"))
            .arg(argument)
            .output()
            .expect("spawn some-lang with non-UTF-8 argument");
        assert_eq!(output.status.code(), Some(EXIT_USAGE_IO_RESOURCE_LIMIT));
        assert!(output.stdout.is_empty());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("not valid UTF-8"), "{stderr}");
    }
}

#[test]
fn componentwise_initialization_runs_and_partial_drop_skips_vacant_components() {
    let full = "struct R { a: i64; b: i64; }\n\
        fn main() -> void {\n\
            let @r: R;\n\
            r.a = 1;\n\
            r.b = 2;\n\
            drop r;\n\
        }\n";
    assert!(matches!(
        run_unchecked(full),
        ExecutionOutcome::Returned { .. }
    ));

    let partial = "struct R { a: Box<i64>; b: Box<i64>; }\n\
        fn main() -> void {\n\
            let @r: R;\n\
            r.a = boxed(1);\n\
            drop r;\n\
        }\n";
    assert!(matches!(
        run_unchecked(partial),
        ExecutionOutcome::Returned { .. }
    ));

    let inline = "fn main() -> void {\n\
            let @a: [Box<i64>; 2];\n\
            a[0] = boxed(1);\n\
            a[1] = boxed(2);\n\
            drop a;\n\
        }\n";
    assert!(matches!(
        run_unchecked(inline),
        ExecutionOutcome::Returned { .. }
    ));

    let inline_partial = "fn main() -> void {\n\
            let @a: [Box<i64>; 2];\n\
            a[0] = boxed(1);\n\
            drop a;\n\
        }\n";
    assert!(matches!(
        run_unchecked(inline_partial),
        ExecutionOutcome::Returned { .. }
    ));
}

#[test]
fn reused_compiler_temporary_call_destinations_are_cleared_in_loops() {
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             fn id(x: i64) -> i64 { x }\n\
             fn main() -> void {\n\
                 let @sum: i64 = 0;\n\
                 for (i in 0..2) { sum += id(i); }\n\
                 out::write_i64(sum);\n\
             }\n"
        ),
        b"1"
    );
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             fn idb(x: bool) -> bool { x }\n\
             fn main() -> void {\n\
                 let @sum: i64 = 0;\n\
                 for (i in 0..3) { if (idb(i < 2)) { sum += 1; } }\n\
                 out::write_i64(sum);\n\
             }\n"
        ),
        b"2"
    );
    assert_eq!(
        run_checked(
            "import /fmt/raw as out;\n\
             fn increment(@x: &mut i64) -> i64 { *x += 1; *x }\n\
             fn main() -> void {\n\
                 let @i: i64 = 0;\n\
                 let @sum: i64 = 0;\n\
                 while (increment(&mut i) < 3) { sum += 1; }\n\
                 out::write_i64(sum);\n\
                 out::write_i64(i);\n\
             }\n"
        ),
        b"23"
    );
}

#[test]
fn dropping_a_generator_frame_with_a_live_yielded_item_is_blocked_at_runtime() {
    let source = "gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {\n\
        let @i: usize = 0;\n\
        while (i < 3) { yield &mut (*xs)[i]; i += 1; }\n\
    }\n\
    fn main() -> void {\n\
        let @xs: [i64; 3] = [1, 2, 3];\n\
        let @g = each_mut(&mut xs);\n\
        let a = next(&mut g);\n\
        drop g;\n\
        drop a;\n\
    }\n";
    assert_resource_violation(source);
}

#[test]
fn box_matrix_unbox_with_a_live_view_remains_a_runtime_error() {
    let source = "fn main() -> void {\n\
        let @b = boxed(matrix_from_values(2, 1, [1,2]));\n\
        let @v = matrix_rows(&mut *b);\n\
        let @m = unbox(move b);\n\
        drop v; drop m;\n\
    }\n";
    assert_resource_violation(source);
}

#[test]
fn cross_domain_matrix_append_remains_a_runtime_error() {
    let source = "fn make() -> Matrix<i64> { matrix_from_values(2, 1, [1,2]) }\n\
        fn main() -> void {\n\
            let @a = make();\n\
            let @b = make();\n\
            let @va = matrix_rows(&mut a);\n\
            let @vb = matrix_rows(&mut b);\n\
            let (@ea, @ra) = split_rows(move va, 1);\n\
            append_rows(&mut vb, move ra);\n\
            drop ea; drop vb;\n\
        }\n";
    assert_resource_violation(source);
}

#[test]
fn stale_partial_coverage_recombine_remains_a_runtime_error() {
    let source = "fn main() -> void {\n\
        let @m = matrix_from_values(3, 1, [10,20,30]);\n\
        let @v = matrix_rows(&mut m);\n\
        let (@a, @r) = split_rows(move v, 0);\n\
        match (take_row(&mut r)) { Option::Some(@x) => { append_rows(&mut a, move x); }, Option::None => { abort(); }, }\n\
        match (take_row(&mut r)) { Option::Some(@x) => { drop x; }, Option::None => { abort(); }, }\n\
        match (take_row(&mut r)) { Option::Some(@x) => { append_rows(&mut a, move x); }, Option::None => { abort(); }, }\n\
        let @w = recombine_rows(move a, move r);\n\
        drop w; drop m;\n\
    }\n";
    assert_resource_violation(source);
}

#[test]
fn dump_mode_labels_and_usage_failures_are_structured() {
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["dump".to_owned(), "trace".to_owned(), "A".to_owned()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert!(outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("unknown dump mode")));
    assert!(outcome.output.is_empty());

    let source = TempSource::new("fn main() -> void { let x: i64 = true; }\n");
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        [
            "dump".to_owned(),
            "analysis".to_owned(),
            source.path.to_string_lossy().into_owned(),
        ]
        .into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(outcome.output, b"analysis rejected\n");
}
