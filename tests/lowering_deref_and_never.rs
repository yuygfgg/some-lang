use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_source, execute_checked, run_cli, CheckedProgram, CliOutcome,
    CompiledProgram, EXIT_SOURCE_ABORT, EXIT_SOURCE_REJECTED,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;

fn compile(text: &str) -> CompiledProgram {
    compile_source("fix2_lower.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn run_main(text: &str) -> Vec<u8> {
    match execute_checked(&checked(text), ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn diagnostics_of(text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    match compile_source("fix2_lower.lang", text) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics,
    }
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-fix2-lower-{}-{ordinal}.lang",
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

fn cli(command: &str, text: &str) -> CliOutcome {
    let temp = TempSource::new(text);
    let mut sources = SourceMap::new();
    let args = vec![command.to_owned(), temp.display()];
    run_cli(args.into_iter(), &mut sources)
}

fn rendered(outcome: &CliOutcome) -> String {
    let mut sources = SourceMap::new();
    sources
        .add_file("fix2_lower.lang", "")
        .expect("synthetic source map");
    String::from_utf8_lossy(&outcome.output).into_owned() + &format!("{:?}", outcome.diagnostics)
}

fn assert_rejected_without_invalid_mir(text: &str) {
    let outcome = cli("check", text);
    assert_eq!(
        outcome.code, EXIT_SOURCE_REJECTED,
        "{:?}",
        outcome.diagnostics
    );
    let rendered = rendered(&outcome);
    assert!(
        !rendered.contains("I004") && !rendered.contains("invalid MIR"),
        "source rejection must not cascade into an invalid-MIR defect: {rendered}"
    );
}

#[test]
fn deref_field_array_index_reads_and_writes_through_reference() {
    let read = r#"
import /fmt/raw as out;
struct H { r: &mut Array<i64>; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let @h = H { r: &mut a };
    out::write_i64(h.r[0]);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(read), b"10\n");

    let write = r#"
import /fmt/raw as out;
struct H { r: &mut Array<i64>; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let @h = H { r: &mut a };
    h.r[1] = 99;
    out::write_i64(h.r[1]);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(write), b"99\n");
}

#[test]
fn deref_tuple_field_array_index_reads_through_reference() {
    let source = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let t = (&mut a,);
    let x: i64 = t.0[0];
    out::write_i64(x);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(source), b"10\n");
}

#[test]
fn deref_field_slice_write_still_accepts_f5() {
    let source = r#"
import /fmt/raw as out;
struct S { r: &mut [i64]; }
fn bump(p: &mut i64) -> void { *p = *p + 1; }
fn main() -> void {
    let @a: [i64; 2] = [1, 2];
    let s = S { r: &mut a[..] };
    s.r[0] = 9;
    bump(&mut s.r[1]);
    out::write_i64(s.r[0]);
    out::write_i64(s.r[1]);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(source), b"93\n");
}

#[test]
fn match_expected_never_rejects_concrete_arms() {
    let source = r#"
import /fmt/raw as out;
fn value() -> i64 { 41 }
fn main() -> void {
    let x: never = match (true) { true => value(), false => abort() };
    out::write_i64(1);
    out::write_bytes("\n");
}
"#;
    let diagnostics = diagnostics_of(source);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("must diverge")),
        "{diagnostics:?}"
    );
    assert_rejected_without_invalid_mir(source);
}

#[test]
fn diverging_match_arm_still_accepts() {
    let source = r#"
import /fmt/raw as out;
fn f() -> i64 {
    match (true) { true => 7, false => abort() }
}
fn main() -> void { out::write_i64(f()); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(source), b"7\n");
}

#[test]
fn unsigned_negation_is_rejected_in_lowered_forms() {
    let cases = [
        r#"import /fmt/raw as out; struct S { x: u8; } fn main() -> void { let s = S { x: 5 }; let y: u8 = -s.x; out::write_i64(y as i64); }"#,
        r#"import /fmt/raw as out; fn main() -> void { let x: u8 = 5; let y: u8 = -{ x }; out::write_i64(y as i64); }"#,
        r#"import /fmt/raw as out; fn main() -> void { let x: u8 = 5; let p: &u8 = &x; let y: u8 = -*p; out::write_i64(y as i64); }"#,
        r#"import /fmt/raw as out; fn id<T>(x: T) -> T { move x } fn main() -> void { let y: u8 = -id::<u8>(5); out::write_i64(y as i64); }"#,
        r#"import /fmt/raw as out; struct S { x: u8; } fn main() -> void { let f: fn(S) -> u8 = |s| -s.x; out::write_i64(f(S { x: 5 }) as i64); }"#,
        r#"import /fmt/raw as out; fn main() -> void { let a: [u8; 1] = [5]; let y: u8 = -a[0]; out::write_i64(y as i64); }"#,
    ];
    for source in cases {
        let diagnostics = diagnostics_of(source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message == "cannot negate an unsigned integer"),
            "expected unsigned negation rejection, got {diagnostics:?}"
        );
    }
}

#[test]
fn signed_and_float_negation_remain_valid() {
    let source = r#"
import /fmt/raw as out;
fn main() -> void {
    let x: i64 = 5;
    let y: i64 = -x;
    out::write_i64(y);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(source), b"-5\n");

    let source = r#"
import /fmt/raw as out;
fn main() -> void {
    let x: f64 = 1.5;
    let y: f64 = -x;
    out::write_i64(1);
    out::write_bytes("\n");
}
"#;
    assert_eq!(run_main(source), b"1\n");
}

#[test]
fn never_index_and_bound_operands_never_reach_invalid_mir() {
    let index = r#"
import /fmt/raw as out;
fn main() -> void {
    let a: [i64; 2] = [1, 2];
    out::write_i64(a[abort()]);
}
"#;
    let outcome = cli("run", index);
    assert_eq!(outcome.code, EXIT_SOURCE_ABORT, "{:?}", outcome.diagnostics);

    for source in [
        r#"import /fmt/raw as out; fn main() -> void { let a: [i64; 2] = [1, 2]; out::write_i64(len(&a[abort()..1]) as i64); }"#,
        r#"import /fmt/raw as out; fn main() -> void { let a: [i64; 2] = [1, 2]; out::write_i64(len(&a[0..abort()]) as i64); }"#,
    ] {
        let outcome = cli("check", source);
        assert_ne!(outcome.code, 4, "{:?}", outcome.diagnostics);
        let rendered = rendered(&outcome);
        assert!(
            !rendered.contains("I004") && !rendered.contains("invalid MIR"),
            "never slice bound must not emit a non-integer index: {rendered}"
        );
    }
}

#[test]
fn generic_callable_source_error_stays_a_source_rejection() {
    let source = r#"
fn some<T>(x: T) -> Option<T> { Option::Some(x) }
fn main() -> void {
    let o: Option<fn(i64) -> i64> = some(|x: i64| x + 1);
}
"#;
    let outcome = cli("check", source);
    assert_eq!(
        outcome.code, EXIT_SOURCE_REJECTED,
        "{:?}",
        outcome.diagnostics
    );
    let rendered = rendered(&outcome);
    assert!(
        !rendered.contains("I004") && !rendered.contains("invalid MIR"),
        "type diagnostics must not cascade into an invalid Store: {rendered}"
    );
}

#[test]
fn if_with_one_diverging_branch_keeps_the_other_arm_concrete() {
    let simple = r#"
import /fmt/raw as out;
fn f(b: bool) -> i64 {
    let x = if (b) { 1 } else { return 0; };
    x
}
fn main() -> void { out::write_i64(f(true)); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(simple), b"1\n");

    let nested = r#"
import /fmt/raw as out;
fn f(b: bool, c: bool) -> i64 {
    let x = if (b) { 1 } else if (c) { 2 } else { return 0; };
    x
}
fn main() -> void { out::write_i64(f(true, false)); out::write_i64(f(false, true)); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(nested), b"12\n");

    let match_arm = r#"
import /fmt/raw as out;
fn f(b: bool) -> i64 {
    let x = match (b) { true => 3, false => { return 0; } };
    x
}
fn main() -> void { out::write_i64(f(true)); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(match_arm), b"3\n");
}

#[test]
fn string_literals_escape_through_returns_and_aggregates() {
    let direct = r#"import /fmt/raw as out; fn make() -> &[u8] { "ab" } fn main() -> void { out::write_bytes(make()); out::write_bytes("\n"); }"#;
    assert_eq!(run_main(direct), b"ab\n");

    let tuple = r#"import /fmt/raw as out; fn make() -> (&[u8],) { let s: &[u8] = "ab"; (s,) } fn main() -> void { let x = make(); out::write_bytes(x.0); out::write_bytes("\n"); }"#;
    assert_eq!(run_main(tuple), b"ab\n");

    let record = r#"import /fmt/raw as out; struct R { s: &[u8]; } fn make() -> R { let s: &[u8] = "ab"; R { s: s } } fn main() -> void { let x = make(); out::write_bytes(x.s); out::write_bytes("\n"); }"#;
    assert_eq!(run_main(record), b"ab\n");

    let array = r#"import /fmt/raw as out; fn make() -> [&[u8]; 1] { ["ab"] } fn main() -> void { let x = make(); out::write_bytes(x[0]); out::write_bytes("\n"); }"#;
    assert_eq!(run_main(array), b"ab\n");

    let conditional = r#"import /fmt/raw as out; fn make(b: bool) -> &[u8] { if (b) { "ab" } else { "cd" } } fn main() -> void { out::write_bytes(make(true)); out::write_bytes("\n"); }"#;
    assert_eq!(run_main(conditional), b"ab\n");
}

#[test]
fn string_literals_remain_indexable_through_control_flow_results() {
    let call_arg = r#"
import /fmt/raw as out;
fn first(s: &[u8]) -> u8 { s[0] }
fn main() -> void { out::write_i64(first("abc") as i64); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(call_arg), b"97\n");

    let if_result = r#"
import /fmt/raw as out;
fn main() -> void { let s: &[u8] = if (true) { "abc" } else { "xyz" }; out::write_i64(s[1] as i64); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(if_result), b"98\n");

    let match_result = r#"
import /fmt/raw as out;
fn main() -> void { let s: &[u8] = match (true) { true => "abc", false => "xyz", }; out::write_i64(s[2] as i64); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(match_result), b"99\n");

    let closure_result = r#"
import /fmt/raw as out;
fn main() -> void { let f = || "abc"; let t = f(); out::write_i64(t[0] as i64); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(closure_result), b"97\n");

    let block_result = r#"
import /fmt/raw as out;
fn main() -> void { let s: &[u8] = { "abc" }; out::write_i64(s[0] as i64); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(block_result), b"97\n");
}

#[test]
fn abort_in_try_is_bottom_not_a_result_requirement() {
    let source = r#"
import /fmt/raw as out;
enum E { Bad }
fn f() -> Result<i64, E> {
    let x: i64 = abort()?;
    Result::Ok(x)
}
fn main() -> void { out::write_i64(1); out::write_bytes("\n"); }
"#;
    assert_eq!(run_main(source), b"1\n");
}

#[test]
fn generator_resume_inside_a_block_keeps_a_valid_cleanup_region() {
    let source = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = { next(&mut g) };
    drop a;
    drop g;
}
"#;
    assert_eq!(run_main(source), b"");
}
