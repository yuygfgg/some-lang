use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::native::{build, BuildOptions, LinkInputs};
use std::collections::BTreeMap;
use std::process::Command;
#[path = "support/native.rs"]
mod native;

fn run_both(
    source: &str,
    program: &CheckedProgram,
    expected: &[u8],
    worker_joins: usize,
    check_stats: impl Fn(&BTreeMap<&str, usize>),
) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_some-lang"));
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(&entry, source).unwrap();
    let interpreted =
        native::run_command(command.arg("run").arg(&entry).env("SOME_WORKERS", "1")).unwrap();
    assert!(interpreted.status.success(), "{interpreted:?}");
    assert_eq!(interpreted.stdout, expected);
    if !cfg!(feature = "native") {
        return;
    }
    let bin = dir.path().join("program");
    for optimize in [false, true] {
        build(
            program,
            &bin,
            BuildOptions {
                optimize,
                ..Default::default()
            },
        )
        .unwrap();
        let output = native::run_command(
            Command::new(&bin)
                .env("SOME_WORKERS", "1")
                .env("SOME_SCHEDULER_STATS", "1"),
        )
        .unwrap();
        let stats = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stats}");
        assert_eq!(output.stdout, expected);
        let counts: BTreeMap<_, _> = stats
            .split_whitespace()
            .filter_map(|field| {
                let (name, count) = field.split_once('=')?;
                Some((name, count.parse::<usize>().unwrap()))
            })
            .collect();
        assert_eq!(counts["parks"], counts["wakes"], "{stats}");
        assert_eq!(
            counts["parks"],
            counts["join_parks"] + counts["event_parks"],
            "{stats}"
        );
        // Nested joins on the sole worker must park. The entry thread
        // can reach its outer join before or after that worker finishes.
        assert!(
            (worker_joins..=worker_joins + 1).contains(&counts["join_parks"]),
            "{stats}"
        );
        check_stats(&counts);
    }
}

#[test]
fn retry_uses_one_native_body_for_both_callback_effects() {
    let source = include_str!("support/parking_callbacks.lang");
    let program = check_main(
        compile_source("callbacks.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    if cfg!(feature = "native") {
        let retry = program.program.body_of[&program.program.entry_value("retry").unwrap().def_id];
        let prefix = format!("@sl_body_{}_", retry.index());
        let dir = tempfile::tempdir().unwrap();
        for optimize in [false, true] {
            let ir = dir.path().join("program.ll");
            build(
                &program,
                &ir,
                BuildOptions {
                    emit_llvm: true,
                    optimize,
                    ..Default::default()
                },
            )
            .unwrap();
            let ir = std::fs::read_to_string(ir).unwrap();
            let uses: Vec<_> = ir.lines().filter(|line| line.contains(&prefix)).collect();
            assert_eq!(
                uses.iter()
                    .filter(|line| line.starts_with("define "))
                    .count(),
                1,
                "{uses:?}"
            );
            assert!(
                uses.iter()
                    .any(|line| line.contains("@sl_on_worker_stack(")),
                "{uses:?}"
            );
            assert!(
                uses.iter()
                    .any(|line| line.contains("@sl_call_on_stacklet(")),
                "{uses:?}"
            );
        }
    }
    run_both(source, &program, b"82|41", 1, |stats| {
        assert!(stats["worker_calls"] > 0, "{stats:?}");
    });
}

#[test]
fn dropping_a_container_parks_and_resumes_each_destructor_in_order() {
    let source = r#"
        import /fmt/raw as out;
        struct Guard { id: i64; }
        drop(g: &mut Guard) {
            let task = spawn(|| 3);
            out::write_i64((*g).id + join(move task));
        }
        fn clean() -> void { let a = [Guard { id: 4 }, Guard { id: 6 }]; }
        fn main() -> void { join(spawn(|| clean())); out::write_bytes("|"); }
    "#;
    let program = check_main(
        compile_source("cleanup.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    run_both(source, &program, b"79|", 2, |_| {});
}

#[test]
fn recursive_indirect_calls_preserve_each_live_borrow_across_a_deep_join() {
    let source = include_str!("support/parking_recursion.lang");
    let program = check_main(
        compile_source("recursion.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    run_both(source, &program, b"1183", 1, |stats| {
        assert!(stats["growths"] >= 3, "{stats:?}");
    });
}

#[test]
fn synchronous_callbacks_return_through_default_and_no_park_c_bindings() {
    let source = r#"
        import /fmt/raw as out;
        extern "C" fn opaque(f: fn(i64) -> i64) -> i64 model { f(6) }
        extern "C" fn direct(f: fn(i64) -> i64) -> i64 no_park model { f(6) }
        fn square(n: i64) -> i64 { n * n }
        fn main() -> void {
            let a = unsafe { opaque(square) };
            let b = unsafe { direct(square) };
            out::write_i64(a + b);
        }
    "#;
    let program = check_main(
        compile_source("callbacks.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let shim = dir.path().join("callbacks.c");
    std::fs::write(
        &shim,
        r#"
        int64_t opaque(int64_t (*f)(void *, int64_t), void *context) { return f(context, 6); }
        int64_t direct(int64_t (*f)(void *, int64_t), void *context) { return f(context, 6); }
    "#,
    )
    .unwrap();
    let inputs = LinkInputs {
        c_shims: vec![shim],
        ..Default::default()
    };
    if cfg!(feature = "native") {
        let ir_path = dir.path().join("program.ll");
        build(
            &program,
            &ir_path,
            BuildOptions {
                emit_llvm: true,
                ..Default::default()
            },
        )
        .unwrap();
        let ir = std::fs::read_to_string(ir_path).unwrap();
        for (name, gate) in [
            ("opaque", "sl_call_on_stacklet"),
            ("direct", "sl_on_worker_stack"),
        ] {
            let body = program.program.body_of[&program.program.entry_value(name).unwrap().def_id];
            let target = format!("@sl_ffi_adapter_{})", body.index());
            assert!(
                ir.lines()
                    .any(|line| line.contains(gate) && line.contains(&target)),
                "{name}: {gate}"
            );
        }
    }
    native::expect_with_inputs(&program, &inputs, &[false, true], 0, b"72");
}

#[test]
fn dead_calls_do_not_require_a_synchronous_callback_proof_or_a_c_symbol() {
    let source = r#"
        import /fmt/raw as out;
        extern "C" fn invoke(f: fn() -> i64) -> i64 model { f() }
        extern "C" fn missing(f: fn() -> i64) -> i64 model { f() }
        fn identity(n: i64) -> i64 { n }
        fn callback() -> i64 { if (false) { identity(9) } else { 1 } }
        fn choose(flag: bool) -> i64 { if (flag) { identity(8) } else { callback() } }
        fn stop() -> void { abort(); unsafe { let _ = missing(|| 2); } }
        struct Guard {}
        drop(g: &mut Guard) { if (false) { unsafe { let _ = missing(|| 4); } } }
        fn main() -> void {
            if (false) { unsafe { let _ = missing(|| 3); } }
            { let guard = [Guard {}]; }
            out::write_i64(choose(true));
            out::write_i64(choose(false));
            out::write_i64(unsafe { invoke(callback) });
            stop();
        }
    "#;
    let checked = check_main(
        compile_source("dead.lang", source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let shim = dir.path().join("invoke.c");
    std::fs::write(
        &shim,
        "int64_t invoke(int64_t (*f)(void *), void *ctx) { return f(ctx); }",
    )
    .unwrap();
    let inputs = LinkInputs {
        c_shims: vec![shim],
        ..Default::default()
    };
    native::expect_with_inputs(&checked, &inputs, &[false, true], 3, b"811");
}

#[test]
fn synchronous_c_callback_cannot_park_with_a_live_c_frame() {
    for (qualifier, callback) in [
        ("", "let child = spawn(|| 1); join(move child)"),
        ("no_park", "unsafe { read_one() }"),
        ("no_park", "out::write_bytes(\"from C\"); 1"),
        ("no_park", "let guard = Guard {}; 1"),
        (
            "no_affinity",
            "let group = task_group(); join_group(move group); 1",
        ),
    ] {
        let source = format!(
            r#"
        import /fmt/raw as out;
        struct Guard {{}}
        drop(g: &mut Guard) {{ let ignored = unsafe {{ read_one() }}; }}
        extern "C" fn read_one() -> i64 model {{ model_unknown::<i64>() }}
        extern "C" fn invoke(f: fn() -> i64) -> i64 {qualifier} model {{ f() }}
        fn main() -> void {{
            let result = unsafe {{ invoke(|| {{ {callback} }}) }};
        }}
    "#
        );
        let program = check_main(
            compile_source("callback.lang", &source).unwrap(),
            &Default::default(),
        )
        .unwrap();
        let mir = some_lang::execute_checked(&program, Default::default());
        assert!(
            matches!(&mir,some_lang::runtime::ExecutionOutcome::RuntimeError{error,..} if error.message.contains("synchronous C callback in 'invoke' can park")),
            "{mir:?}"
        );
        if !cfg!(feature = "native") {
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let error = build(
            &program,
            &dir.path().join("program.ll"),
            BuildOptions {
                emit_llvm: true,
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            error.contains("synchronous C callback in 'invoke' can park"),
            "{error}"
        );
    }
}

#[test]
fn one_large_machine_frame_gets_a_segment_before_its_first_store() {
    // The typed ABI only needs a pointer per argument at the wide-call
    // boundary. Force the argument area itself to exceed a 2 KiB segment.
    let count = 300;
    let parameters = (0..count)
        .map(|i| format!("p{i}: i64"))
        .collect::<Vec<_>>()
        .join(", ");
    let arguments = (0..count)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let sum = (0..count)
        .map(|i| format!("total += p{i};"))
        .collect::<Vec<_>>()
        .join("\n");
    let source = format!(
        "import /fmt/raw as out;
        fn large({parameters}) -> i64 {{
            let child = spawn(|| 1);
            let @total = join(move child);
            {sum}
            total
        }}
        fn main() -> void {{ out::write_i64(join(spawn(|| large({arguments})))); }}"
    );
    let checked = check_main(
        compile_source("large.lang", &source).unwrap(),
        &Default::default(),
    )
    .unwrap();
    run_both(&source, &checked, b"44851", 1, |stats| {
        assert!(stats["max_segment_bytes"] >= 4096, "{stats:?}");
    });
}
