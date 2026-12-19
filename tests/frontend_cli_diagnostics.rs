//! Adversarial frontend/CLI regressions.
//!
//! Every case here is a minimal reproduction of a parser, source
//! classification, or dump-mode defect. The tests use the library driver so
//! they also prove the process is never aborted by a deep parse.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::diagnostic::{DiagnosticCode, InternalCode, ResourceLimitCode, TypeCode};
use some_lang::driver::{
    run_cli, CliOutcome, EXIT_SOURCE_REJECTED, EXIT_SUCCESS, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::source::SourceMap;

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-adversarial-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn run(args: &[&str]) -> (CliOutcome, SourceMap) {
    let mut sources = SourceMap::new();
    let owned = args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>();
    let outcome = run_cli(owned.into_iter(), &mut sources);
    (outcome, sources)
}

fn check(contents: &str) -> (CliOutcome, SourceMap) {
    let source = TempSource::new(contents);
    let path = source.display();
    run(&["check", &path])
}

fn dump(mode: &str, contents: &str) -> CliOutcome {
    let source = TempSource::new(contents);
    let path = source.display();
    run(&["dump", mode, &path]).0
}

fn has_code(outcome: &CliOutcome, code: DiagnosticCode) -> bool {
    outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.code == code)
}

fn has_internal_cascade(outcome: &CliOutcome) -> bool {
    outcome.diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::Internal(InternalCode::NotImplemented)
                | DiagnosticCode::Internal(InternalCode::InvariantViolation)
        )
    })
}

#[test]
fn if_statement_boundary_allows_a_following_parenthesized_assignment() {
    let (outcome, sources) = check(
        "import /fmt/raw as out;\n\
         fn g(x: i64) -> i64 { x }\n\
         fn f(flag: bool) -> void {\n\
             let @x: i64 = 1;\n\
             if (flag) { return; }\n\
             (x) = 5;\n\
             out::write_i64(x);\n\
         }\n\
         fn main() -> void { f(false); }\n",
    );
    assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
}

#[test]
fn if_statement_boundary_allows_a_following_whole_deref_assignment() {
    let (outcome, sources) = check(
        "import /fmt/raw as out;\n\
         fn f(r: &mut i64, flag: bool) -> i64 {\n\
             let v = *r;\n\
             if (flag) { return v; }\n\
             *r = v + 1;\n\
             v\n\
         }\n\
         fn main() -> void {\n\
             let @x = 1;\n\
             out::write_i64(f(&mut x, true));\n\
         }\n",
    );
    assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
}

#[test]
fn deep_parentheses_report_a_structured_resource_limit() {
    let depth = 300;
    let source = format!(
        "fn main() -> void {{ let x: i64 = {}1{}; }}\n",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let (outcome, sources) = check(&source);
    assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert!(has_code(
        &outcome,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    ));
    assert!(outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("parser recursion depth limit")));
    assert!(!has_internal_cascade(&outcome));
    assert!(!outcome.render(&sources).contains("overflowed its stack"));
}

#[test]
fn unresolved_drop_assign_and_deref_are_source_t002_only() {
    for source in [
        "fn main() -> void { drop missing; }\n",
        "fn main() -> void { missing = 1; }\n",
        "fn main() -> void { *missing = 1; }\n",
    ] {
        let (outcome, sources) = check(source);
        assert_eq!(
            outcome.code,
            EXIT_SOURCE_REJECTED,
            "{}",
            outcome.render(&sources)
        );
        assert!(has_code(
            &outcome,
            DiagnosticCode::Type(TypeCode::UnknownName)
        ));
        assert!(
            !has_internal_cascade(&outcome),
            "{}",
            outcome.render(&sources)
        );
    }
}

#[test]
fn dereference_of_a_non_reference_is_t001_before_mir() {
    let (outcome, sources) = check("fn main() -> void { let x: i64 = 1; let y: i64 = *x; }\n");
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(has_code(&outcome, DiagnosticCode::Type(TypeCode::Mismatch)));
    assert!(!has_internal_cascade(&outcome));
}

#[test]
fn borrow_of_a_literal_and_assignment_to_a_literal_are_source_errors() {
    for source in [
        "fn main() -> void { let p = &1; let x: i64 = *p; }\n",
        "fn main() -> void { 1 = 2; }\n",
    ] {
        let (outcome, sources) = check(source);
        assert_eq!(
            outcome.code,
            EXIT_SOURCE_REJECTED,
            "{}",
            outcome.render(&sources)
        );
        assert!(has_code(&outcome, DiagnosticCode::Type(TypeCode::Mismatch)));
        assert!(!has_internal_cascade(&outcome));
    }
}

#[test]
fn duplicate_pattern_binding_stops_before_invalid_mir() {
    let (outcome, sources) = check(
        "import /fmt/raw as out;\n\
         struct P { x: i64; y: i64; }\n\
         fn main() -> void {\n\
             let p = P { x: 1, y: 2 };\n\
             let P { x: a, y: a } = move p;\n\
             out::write_i64(a);\n\
         }\n",
    );
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(has_code(&outcome, DiagnosticCode::Type(TypeCode::Mismatch)));
    assert!(!has_internal_cascade(&outcome));
    assert!(!outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("has no MIR local")));
}

#[test]
fn generic_main_is_a_source_rejection() {
    let (outcome, sources) = check("fn main<T>() -> void {}\n");
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(has_code(&outcome, DiagnosticCode::Type(TypeCode::Mismatch)));
    assert!(!has_internal_cascade(&outcome));
    assert!(outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("must not be generic")));
}

#[test]
fn schema_dump_rejects_inline_recursive_layouts() {
    let outcome = dump(
        "schema",
        "struct Node { value: i64; next: Node; }\nfn main() -> void { }\n",
    );
    assert_ne!(outcome.code, EXIT_SUCCESS);
    assert_eq!(outcome.output, b"schema dump incomplete\n");
    assert!(!String::from_utf8_lossy(&outcome.output).contains("some-lang dump schema"));
    assert!(has_code(&outcome, DiagnosticCode::Type(TypeCode::Mismatch)));
}

#[test]
fn schema_dump_rejects_expanding_specialization() {
    let outcome = dump(
        "schema",
        "fn f<T>(x: T) -> void {\n\
             let @a = array();\n\
             push(&mut a, move x);\n\
             f(move a);\n\
         }\n\
         fn main() -> void { f(1); }\n",
    );
    assert_ne!(outcome.code, EXIT_SUCCESS);
    assert_eq!(outcome.output, b"schema dump incomplete\n");
    assert!(!String::from_utf8_lossy(&outcome.output).contains("some-lang dump schema"));
    assert!(outcome
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("specialization is not finite")));
}

#[test]
fn analysis_dump_labels_compile_stage_failures() {
    let parse_failure = dump("analysis", "fn main() -> void { let x = ; }\n");
    assert_eq!(parse_failure.code, EXIT_SOURCE_REJECTED);
    assert_eq!(parse_failure.output, b"analysis rejected\n");
    assert!(!String::from_utf8_lossy(&parse_failure.output).contains("some-lang dump analysis"));

    let depth = 300;
    let source = format!(
        "fn main() -> void {{ let x: i64 = {}1{}; }}\n",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let incomplete = dump("analysis", &source);
    assert_eq!(incomplete.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(incomplete.output, b"analysis incomplete\n");
    assert!(!String::from_utf8_lossy(&incomplete.output).contains("some-lang dump analysis"));

    let duplicate = dump(
        "analysis",
        "import /fmt/raw as out; fn main() -> void { let (x, x) = (1, 2); out::write_i64(x); }\n",
    );
    assert_eq!(duplicate.code, EXIT_SOURCE_REJECTED);
    assert_eq!(duplicate.output, b"analysis rejected\n");
    assert!(!String::from_utf8_lossy(&duplicate.output).contains("some-lang dump analysis"));
}

#[test]
fn overflowing_float_literal_is_rejected() {
    let (outcome, sources) = check(
        r#"import /fmt/raw as out;
fn main() -> void {
    let x: f32 = 1.0e400;
    let y: f64 = 1.0e400;
    if (x > 3.0e38) { out::write_bytes("xbig "); }
    if (y > 1.0e308) { out::write_bytes("ybig"); }
    out::write_bytes("\n");
}"#,
    );
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(outcome
        .diagnostics
        .iter()
        .any(|d| matches!(d.code, DiagnosticCode::Type(_))));
}

#[test]
fn destructuring_a_nonregular_recursive_type_reports_a_type_error() {
    let (outcome, sources) = check(
        r#"struct Node { value: i64; next: Option<Node>; }
fn sum(n: Node) -> i64 { match (move n) { Node { value, next } => { let _ = move next; value } } }
fn main() -> void { }"#,
    );
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(outcome
        .diagnostics
        .iter()
        .any(|d| matches!(d.code, DiagnosticCode::Type(_))));
}

#[test]
fn source_errors_stop_before_mir_verification() {
    let programs = [
        "fn main() -> void { let a = [1, 2]; let r = &a; let rr = &r; let x = rr[0]; }",
        "fn main() -> void { let a = [1, 2]; let r = &a; let rr = &r; let x = &rr[..]; }",
        "fn main() -> void { let x = 1; let y = -x; let z: u8 = y; }",
        "fn main() -> void { let Missing { x } = 0; let _ = x; }",
        "enum E { V(i64), } fn main() -> void { let e = E::V(1); match (e) { V(x) => { drop x; }, } }",
        "struct S { a: i64; } fn main() -> void { let S { missing } = S { a: 1 }; drop missing; }",
        "enum E { V(i64), } fn main() -> void { let E::V(x,y) = E::V(1); drop y; }",
    ];
    for program in programs {
        let (outcome, sources) = check(program);
        assert_eq!(
            outcome.code,
            EXIT_SOURCE_REJECTED,
            "{}",
            outcome.render(&sources)
        );
        assert!(
            !has_internal_cascade(&outcome),
            "{}",
            outcome.render(&sources)
        );
        assert!(outcome
            .diagnostics
            .iter()
            .any(|d| matches!(d.code, DiagnosticCode::Type(_))));
    }
}

#[test]
fn postfix_try_binds_inside_move() {
    let program = "fn f(r: Result<i64, void>) -> Result<i64, void> { let x = move r?; Result::Ok(x) } fn main() -> void {}";
    let (outcome, sources) = check(program);
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(outcome.render(&sources).contains("move requires a place"));
    assert_eq!(
        check(&program.replace("move r?", "(move r)?")).0.code,
        EXIT_SUCCESS
    );
}

#[test]
fn bom_vertical_tab_and_cr_line_endings_preserve_locations() {
    let program = "\u{feff}fn\u{000b}main() -> void {\r// comment\rlet _ = 1;\r}";
    assert_eq!(check(program).0.code, EXIT_SUCCESS);
    let (outcome, sources) = check(&program.replace("let _ = 1", "drop missing"));
    let diag = &outcome.diagnostics[0];
    assert_eq!(
        sources
            .line_col(diag.primary.file, diag.primary.start)
            .unwrap()
            .line,
        2
    );
    assert!(!outcome.render(&sources).contains('\r'));
}

#[test]
fn long_diagnostics_bound_the_excerpt_and_the_number_shown() {
    let (outcome, sources) = check(&format!(
        "fn main() -> void {{ {} }}",
        "let = 1; ".repeat(100)
    ));
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let rendered = outcome.render(&sources);
    assert!(rendered.contains("additional diagnostics omitted"));
    assert!(rendered.lines().all(|line| line.len() < 300));
}

#[test]
fn zero_length_array_ends_inline_layout_expansion() {
    let source = TempSource::new("import /fmt/raw as out; struct B { y: [B; 0]; n: i64; } fn main() -> void { let b = B { y: [], n: 5 }; out::write_i64(b.n); }");
    let (outcome, sources) = run(&["run", &source.display()]);
    assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
    assert_eq!(outcome.output, b"5");
}

#[test]
fn nested_inline_arrays_share_the_preparation_element_budget() {
    let (outcome, sources) = check(
        r#"fn consume(x: [[[[[[[[[[[[[[[[u8; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]; 2]) -> void {
}
fn main() -> void {
}"#,
    );
    assert_eq!(
        outcome.code,
        EXIT_USAGE_IO_RESOURCE_LIMIT,
        "{}",
        outcome.render(&sources)
    );
    assert!(outcome
        .diagnostics
        .iter()
        .any(|d| matches!(d.code, DiagnosticCode::ResourceLimit(_))));
}
