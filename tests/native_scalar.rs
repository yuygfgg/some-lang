#![cfg(feature = "native")]

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
use some_lang::native::{build, BuildOptions};
#[path = "support/native.rs"]
mod native;

#[test]
fn optimized_loop_computes_the_checked_integer_result() {
    let source = include_str!("support/scalar_loop.lang");
    let checked = check_main(
        compile_source("scalar_loop.lang", source).unwrap(),
        &AnalysisLimits::default(),
    )
    .unwrap();
    let output = native::run(&checked, true).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"111912599");
}

#[test]
fn unused_pure_calls_leave_no_runtime_work_in_main() {
    let source = include_str!("cases/regression/valid/direct_calls_nested.lang");
    let checked = check_main(
        compile_source("pure.lang", source).unwrap(),
        &AnalysisLimits::default(),
    )
    .unwrap();
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("pure.ll");
    build(
        &checked,
        &path,
        BuildOptions {
            emit_llvm: true,
            optimize: true,
            debug: false,
            ..Default::default()
        },
    )
    .unwrap();
    let ir = std::fs::read_to_string(path).unwrap();
    let body = ir
        .split_once(" @main()")
        .unwrap()
        .1
        .split_once('{')
        .unwrap()
        .1
        .split_once('}')
        .unwrap()
        .0;
    let instructions: Vec<_> = body
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.ends_with(':'))
        .collect();
    assert_eq!(instructions, ["ret i32 0"]);
}

#[test]
fn scalar_abi_passes_floats_booleans_and_recursive_results() {
    let source = r#"
        fn odd(n: i32) -> bool { if (n == 0) { false } else { even(n - 1) } }
        fn even(n: i32) -> bool { if (n == 0) { true } else { odd(n - 1) } }
        fn sum(x: f32, n: i32) -> f64 {
            let @i: i32 = 0;
            let @total: f64 = 0.0;
            while (i < n) {
                if (odd(i)) { total = total + (x as f64); }
                i = i + 1;
            }
            total
        }
        fn main() -> void { print_i64(sum(2.5, 8) as i64); }
    "#;
    let checked = check_main(
        compile_source("abi.lang", source).unwrap(),
        &AnalysisLimits::default(),
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    for optimize in [false, true] {
        let output = native::run(&checked, optimize).unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"10");
        let path = dir.path().join("abi.ll");
        build(
            &checked,
            &path,
            BuildOptions {
                emit_llvm: true,
                debug: true,
                optimize,
                ..Default::default()
            },
        )
        .unwrap();
        let ir = std::fs::read_to_string(path).unwrap();
        if !optimize {
            let scalar = ir
                .split("define internal double @sl_scalar_")
                .nth(1)
                .expect("scalar sum");
            let (header, body) = scalar.split_once('{').unwrap();
            assert!(
                header.contains("(float ") && header.contains(", i32 "),
                "{header}"
            );
            let body = body.split_once("\n}").unwrap().0;
            assert!(body.contains("call i1 @sl_scalar_"));
            assert!(!body.contains("%struct.rt_cell"), "{body}");
        }
    }
}

#[test]
fn scalar_functions_keep_checked_overflow_and_nan_semantics() {
    let source = r#"
        fn unordered(x: f64) -> bool { let nan = x / x; nan != nan }
        fn increment(n: i8) -> i8 { n + 1 }
        fn main() -> void {
            if (unordered(0.0)) { print("nan"); }
            print_i64(increment(126) as i64);
            print_i64(increment(127) as i64);
        }
    "#;
    let checked = check_main(
        compile_source("overflow.lang", source).unwrap(),
        &AnalysisLimits::default(),
    )
    .unwrap();
    for optimize in [false, true] {
        let output = native::run(&checked, optimize).unwrap();
        assert_eq!(
            output.status.code(),
            Some(3),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"nan127");
    }
}

#[test]
fn mixed_body_scalarizes_independent_record_copies_and_calls_the_scalar_entry() {
    let source = r#"
        struct Pair { x: i64; y: i64; }
        fn inc(n: i64) -> i64 { n + 1 }
        fn read(p: &Pair) -> i64 { (*p).x + (*p).y }
        fn measure(n: i64) -> i64 {
            let a = Pair { x: n, y: 2 };
            let b = a;
            let local = Pair { x: n, y: inc(n) };
            let copy = local;
            read(&b) + copy.x + local.y
        }
        fn main() -> void { print_i64(measure(7)); }
    "#;
    let checked = check_main(
        compile_source("mixed.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    let id = |name| {
        checked.program.body_of[&checked.program.definitions.value(name).unwrap().def_id].index()
    };
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("mixed.ll");
    build(
        &checked,
        &path,
        BuildOptions {
            emit_llvm: true,
            optimize: false,
            ..Default::default()
        },
    )
    .unwrap();
    let ir = std::fs::read_to_string(path).unwrap();
    let name = format!("@sl_body_{}_", id("measure"));
    let body = ir
        .split("\ndefine ")
        .find(|f| f.lines().next().unwrap_or("").contains(&name))
        .unwrap()
        .split_once("\n}")
        .unwrap()
        .0;
    assert_eq!(body.matches("call void @rt_agg(").count(), 1, "{body}");
    assert!(
        body.contains(&format!("call i64 @sl_scalar_{}(", id("inc"))),
        "{body}"
    );
    for optimized in [false, true] {
        let output = native::run(&checked, optimized).unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"24");
    }
}
