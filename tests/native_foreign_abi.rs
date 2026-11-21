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
            let same = unsafe { visit_handles(|p: Token| {
                if (ffi_is_null(p)) { print("0"); } else { print("1"); }
                p
            }) };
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
