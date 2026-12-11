#![cfg(feature = "native")]

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
use some_lang::native::{build_with_inputs, BuildOptions, LinkInputs};
use std::{fs, process::Command};

fn expect_binding(source: &str, c_source: &str, expected: &[u8]) {
    let program = compile_source("ffi.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let shim = dir.path().join("binding.c");
    fs::write(&shim, c_source).unwrap();
    let inputs = LinkInputs {
        c_shims: vec![shim],
        ..Default::default()
    };
    let mir = some_lang::driver::execute_checked_with_inputs(&checked, Default::default(), &inputs);
    assert!(
        matches!(&mir,some_lang::runtime::ExecutionOutcome::Returned{output,..} if output==expected),
        "{mir:?}"
    );
    for optimize in [false, true] {
        let executable = dir.path().join("test");
        build_with_inputs(
            &checked,
            &executable,
            BuildOptions {
                optimize,
                ..Default::default()
            },
            &inputs,
        )
        .unwrap();
        let output = Command::new(executable).output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected);
    }
}

#[test]
fn c_calls_a_capturing_closure_and_preserves_scalar_bits_at_both_optimization_levels() {
    expect_binding(
        r#"
        extern "C" fn sample(@visit: fn(i8, f64) -> f32) -> f32 model {
            visit(-4, 3.5);
            visit(-4, 3.5)
        }
        extern "C" fn marker() -> i8 model { model_unknown::<i8>() }
        fn main() -> void {
            let @count: i64 = 0;
            let value = unsafe { sample(|v: i8, scale: f64| with (p = &mut count) {
                *p += 1;
                ((v as f64) * scale + (*p as f64)) as f32
            }) };
            print_i64(count);
            print_i64(value as i64);
            print_i64(unsafe { marker() } as i64);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        float sample(float (*visit)(void *, int8_t, double), void *ctx) {
            float first = visit(ctx, -4, 3.5);
            float second = visit(ctx, -4, 3.5);
            return first == -13.0f ? second : 99.0f;
        }
        int8_t marker(void) { return -120; }
    "#,
        b"2-12-120",
    );
}

#[test]
fn binding_symbols_can_match_header_guard_names() {
    expect_binding(
        r#"
        extern "C" fn SOME_LANG_FFI_H() -> i32 model { 41 }
        extern "C" fn SOME_LANG_RT_H() -> i32 model { 1 }
        fn main() -> void {
            let total = unsafe { SOME_LANG_FFI_H() + SOME_LANG_RT_H() };
            print_i64(total as i64);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        int32_t SOME_LANG_FFI_H(void) { return 41; }
        int32_t SOME_LANG_RT_H(void) { return 1; }
    "#,
        b"42",
    );
}

#[test]
fn task_io_does_not_capture_user_c_symbols() {
    expect_binding(
        r#"
        extern "C" fn some_async_fd_close(fd: i32) -> i32 model { 42 }
        extern "C" fn some_async_fd_write() -> i32 model { 7 }
        extern "C" fn some_event_wait() -> i32 model { 3 }
        fn main() -> void {
            print_i64(unsafe { some_async_fd_close(-1) } as i64);
            print_i64(unsafe { some_async_fd_write() } as i64);
            print_i64(unsafe { some_event_wait() } as i64);
        }
        "#,
        r#"
        int32_t some_async_fd_close(int32_t fd) { return fd == -1 ? 42 : 0; }
        int32_t some_async_fd_write(void) { return 7; }
        int32_t some_event_wait(void) { return 3; }
        "#,
        b"4273",
    );
}

#[test]
fn callbacks_round_trip_opaque_handles_and_null() {
    expect_binding(
        r#"
        extern "C" type Token;
        extern "C" fn visit_handles(@visit: fn(Token) -> Token) -> bool model {
            visit(model_unknown::<Token>());
            visit(model_unknown::<Token>());
            model_unknown::<bool>()
        }
        fn main() -> void {
            let @digits: i64 = 0;
            let same = unsafe { visit_handles(|p: Token| with (seen = &mut digits) {
                *seen = *seen * 10 + if (ffi_is_null(p)) { 0 } else { 1 };
                p
            }) };
            print_i64(digits);
            if (same) { print("Y"); }
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        _Bool visit_handles(void *(*visit)(void *, void *), void *ctx) {
            int token;
            void *first = visit(ctx, &token);
            void *second = visit(ctx, NULL);
            return first == &token && second == NULL;
        }
    "#,
        b"10Y",
    );
}

#[test]
fn a_wide_foreign_call_rebuilds_stack_arguments_after_a_join() {
    expect_binding(
        r#"
        extern "C" fn wide(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64,
            h: i64, i: i64, j: i64, x: f64, y: f64) -> i64 model { 1 }
        fn main() -> void {
            let task = spawn(|| 9);
            let n = join(move task);
            print_i64(unsafe { wide(1, 2, 3, 4, 5, 6, 7, 8, n, 10, 2.5, 0.25) });
        }
        "#,
        r#"
        #include "some_lang_ffi.h"
        int64_t wide(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f,
                     int64_t g, int64_t h, int64_t i, int64_t j, double x, double y) {
            return a+b+c+d+e+f+g+h + 100*i + 1000*j + (int64_t)(10*x+100*y);
        }
        "#,
        b"10986",
    );
}
