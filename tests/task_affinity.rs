#![cfg(unix)]

#[path = "support/native.rs"]
mod runner;

use std::{fs, process::Command};

#[test]
fn root_calls_and_cleanup_use_the_entry_thread_and_children_use_the_pool() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /wait as w;
        extern "C" fn on_entry() -> bool no_park no_affinity;
        extern "C" fn invoke(f: fn() -> bool) -> bool no_park no_affinity;

        struct Guard {}
        drop(g: &mut Guard) {
            if (!unsafe { on_entry() }) { abort(); }
        }

        fn main() -> void {
            if (!unsafe { on_entry() }) { abort(); }
            let guard = Guard {};
            let child = spawn(|| {
                w::sleep_ms(2);
                unsafe { on_entry() }
            });
            if (join(move child)) { abort(); }
            if (!unsafe { invoke(|| unsafe { on_entry() }) }) { abort(); }
            let @group = task_group();
            spawn_in(&mut group, || {
                if (unsafe { on_entry() }) { abort(); }
            });
            join_group(move group);
            w::sleep_ms(2);
            if (!unsafe { on_entry() }) { abort(); }
        }
        "#,
    )
    .unwrap();
    fs::write(
        dir.path().join("entry.c"),
        r#"
        #include <pthread.h>
        static pthread_t entry;
        __attribute__((constructor)) static void remember_entry(void) { entry = pthread_self(); }
        _Bool on_entry(void) { return pthread_equal(pthread_self(), entry); }
        _Bool invoke(_Bool (*f)(void *), void *ctx) { return f(ctx); }
        "#,
    )
    .unwrap();
    let cli = |op: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_some-lang"));
        cmd.current_dir(dir.path())
            .args([op, "main.lang", "--c-shim", "entry.c"]);
        cmd
    };
    let check = |cmd: &mut Command| {
        for workers in ["1", "2"] {
            let output = runner::run_command(cmd.env("SOME_WORKERS", workers)).unwrap();
            assert!(output.status.success(), "{cmd:?}: {output:?}");
        }
    };
    check(&mut cli("run"));
    if cfg!(feature = "native") {
        let bin = dir.path().join("app");
        for level in ["-O0", "-O2"] {
            let build = runner::run_command(cli("build").args([level, "-o"]).arg(&bin)).unwrap();
            assert!(build.status.success(), "{build:?}");
            check(&mut Command::new(&bin));
        }
    }
}

#[test]
fn portable_calls_allow_handoff_and_a_thread_bound_call_pins_the_new_worker() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /wait as w;

        extern "C" fn wait_relay() -> void no_park no_affinity model {}
        extern "C" fn relay() -> void no_park no_affinity model {}
        extern "C" fn hold_first() -> void no_park no_affinity model {}
        extern "C" fn release_first() -> void no_park no_affinity model {}
        extern "C" fn bind_here() -> void no_park model {}
        extern "C" fn local() -> i64 no_park model { model_unknown::<i64>() }

        fn handoff() -> void {
            let other = spawn(|| unsafe { relay(); });
            unsafe { wait_relay(); }
            let hold = spawn(|| unsafe { hold_first(); });
            join(move other);
            unsafe { bind_here(); }

            let ready = w::event();
            w::signal(&ready);
            let result = spawn(|| 42);
            for (i in 0..128) { w::wait(&ready); }
            let expected = join(move result);
            unsafe { release_first(); }
            join(move hold);
            w::sleep_ms(2);
            if (unsafe { local() } != expected) { abort(); }
        }
        fn main() -> void { join(spawn(|| handoff())); }
    "#,
    )
    .unwrap();
    // The first worker cannot run hold_first until the parent parks. The
    // second cannot finish relay until then. Only that second worker can
    // resume the parent. Keep the first worker busy until the second has
    // also run the ready child. The timeout detects deadlock.
    fs::write(
        dir.path().join("affinity.c"),
        r#"
        #include <pthread.h>
        #include <stdlib.h>
        #include <time.h>
        static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
        static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
        static _Thread_local int64_t marker;
        static int stage;

        static void sync_stage(int signal, int wait_for) {
            pthread_mutex_lock(&lock);
            if (signal) {
                stage = signal;
                pthread_cond_broadcast(&changed);
            }
            struct timespec end = { .tv_sec = time(NULL) + 10 };
            while (stage < wait_for)
                if (pthread_cond_timedwait(&changed, &lock, &end)) abort();
            pthread_mutex_unlock(&lock);
        }

        void relay(void) { marker = 2; sync_stage(1, 2); }
        void wait_relay(void) { marker = 1; sync_stage(0, 1); }
        void hold_first(void) {
            if (marker != 1) abort();
            sync_stage(2, 3);
        }
        void bind_here(void) {
            if (marker != 2) abort();
            marker = 42;
        }
        void release_first(void) { sync_stage(3, 3); }
        int64_t local(void) { return marker; }
    "#,
    )
    .unwrap();
    let cli = |operation: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_some-lang"));
        cmd.current_dir(dir.path())
            .args([operation, "main.lang", "--c-shim", "affinity.c"]);
        cmd
    };
    let check = |cmd: &mut Command| {
        let output = runner::run_command(cmd.env("SOME_WORKERS", "2")).unwrap();
        assert!(output.status.success(), "{cmd:?}: {output:?}");
    };
    check(&mut cli("run"));
    if cfg!(feature = "native") {
        let ir = dir.path().join("ffi.ll");
        check(cli("build").args(["-O0", "--emit-llvm", "-o"]).arg(&ir));
        let ir = fs::read_to_string(ir).unwrap();
        for (symbol, pinned) in [
            ("relay", false),
            ("wait_relay", false),
            ("hold_first", false),
            ("release_first", false),
            ("bind_here", true),
            ("local", true),
        ] {
            let call = format!("@{symbol}()");
            let adapter = ir
                .split("define ")
                .filter_map(|def| def.split_once("\n}").map(|(body, _)| body))
                .find(|body| body.contains("@sl_ffi_adapter_") && body.contains(&call))
                .unwrap_or_else(|| panic!("no adapter for {symbol}"));
            assert_eq!(adapter.contains("@sl_scheduler_pin()"), pinned, "{adapter}");
        }
        let bin = dir.path().join("app");
        for level in ["-O0", "-O2"] {
            check(cli("build").args([level, "-o"]).arg(&bin));
            let output = runner::run_command(
                Command::new(&bin)
                    .env("SOME_WORKERS", "2")
                    .env("SOME_SCHEDULER_STATS", "1"),
            )
            .unwrap();
            assert!(output.status.success(), "{output:?}");
            let stats = String::from_utf8(output.stderr).unwrap();
            assert!(stats.contains(" budget_yields=1 "), "{stats}");
        }
    }
}
