#![cfg(unix)]

use std::{fs, process::Command};
#[path = "support/native.rs"]
mod runner;

fn cli() -> Command {
    Command::new(env!("CARGO_BIN_EXE_some-lang"))
}

#[test]
fn blocking_shims_and_nested_callbacks_use_the_tasks_original_worker() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /fmt/raw as out;
        extern "C" fn meet(n: i64) -> void no_park;
        extern "C" fn local() -> i64 no_park;
        extern "C" fn invoke(f: fn() -> i64) -> i64 no_park;
        fn verify(n: i64) -> void {
            unsafe { meet(n); }
            let result = unsafe { invoke(|| unsafe { invoke(|| unsafe { local() }) }) };
            if (result != n) { abort(); }
        }
        fn main() -> void {
            let other = spawn(|| verify(11));
            verify(22);
            join(move other);
            out::write_bytes("ok");
        }
    "#,
    )
    .unwrap();
    fs::write(
        dir.path().join("meet.c"),
        r#"
        #include <pthread.h>
        static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
        static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
        static int arrived;
        static _Thread_local int64_t marker;
        void meet(int64_t n) {
            marker=n;
            pthread_mutex_lock(&lock);
            ++arrived;
            pthread_cond_broadcast(&changed);
            while (arrived < 2) pthread_cond_wait(&changed,&lock);
            pthread_mutex_unlock(&lock);
        }
        int64_t local(void) { return marker; }
        int64_t invoke(int64_t (*f)(void *),void *ctx) {return f(ctx);}
    "#,
    )
    .unwrap();
    let result = runner::run_command(
        cli()
            .current_dir(dir.path())
            .args(["run", "main.lang", "--c-shim", "meet.c"])
            .env("SOME_WORKERS", "1"),
    )
    .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"ok");
}

#[test]
fn callback_abort_stops_a_blocked_worker_and_the_live_c_frame() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        extern "C" fn invoke(f: fn() -> void) -> void model { f() }
        extern "C" fn block() -> void no_park model {}
        extern "C" fn await_blocked() -> void no_park model {}
        fn main() -> void {
            let child=spawn(|| unsafe { block(); });
            unsafe { await_blocked(); invoke(|| { abort(); }); }
            join(move child);
        }
    "#,
    )
    .unwrap();
    fs::write(
        dir.path().join("abort.c"),
        r#"
        #include <stdio.h>
        #include <pthread.h>
        static pthread_mutex_t lock=PTHREAD_MUTEX_INITIALIZER;
        static pthread_cond_t changed=PTHREAD_COND_INITIALIZER;
        static int blocked;
        void block(void) {
            pthread_mutex_lock(&lock);
            blocked=1;
            pthread_cond_broadcast(&changed);
            for (;;) pthread_cond_wait(&changed,&lock);
        }
        void await_blocked(void) {
            pthread_mutex_lock(&lock);
            while (!blocked) pthread_cond_wait(&changed,&lock);
            pthread_mutex_unlock(&lock);
        }
        void invoke(void (*f)(void *), void *ctx) {
            f(ctx);
            FILE *out=fopen("continued","w");
            if (out) fclose(out);
        }
    "#,
    )
    .unwrap();
    let result = runner::run_command(
        cli()
            .current_dir(dir.path())
            .args(["run", "main.lang", "--c-shim", "abort.c"])
            .env("SOME_WORKERS", "2"),
    )
    .unwrap();
    assert_eq!(
        result.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(!dir.path().join("continued").exists());
}

#[test]
fn a_terminating_c_call_preserves_abort_and_prior_output() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /fmt/raw as out;
        extern "C" fn stop() -> void model {abort();}
        fn main() -> void { out::write_bytes("before"); unsafe {stop();} }
    "#,
    )
    .unwrap();
    fs::write(
        dir.path().join("stop.c"),
        "#include <stdlib.h>\nvoid stop(void) { _Exit(3); }",
    )
    .unwrap();
    let result = runner::run_command(cli().current_dir(dir.path()).args([
        "run",
        "main.lang",
        "--c-shim",
        "stop.c",
    ]))
    .unwrap();
    assert_eq!(
        result.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"before");
}

#[test]
fn a_single_worker_releases_a_pending_pipe_read_and_writes_back_only_the_view() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.lang"),
        r#"
        import /io as io;
        import /unwrap;
        fn read_and_write() -> void {
            let producer = spawn(|| io::write_all(io::stdout(), "ok"));
            let @bytes: [u8; 4] = [77, 0, 0, 88];
            if (io::read(io::stdin(), &mut bytes[1..3]).unwrap() != 2) { abort(); }
            join(move producer).unwrap();
            if (bytes[0] != 77 || bytes[1] != 111 || bytes[2] != 107 || bytes[3] != 88) { abort(); }
        }
        fn main() -> void { join(spawn(|| read_and_write())); }
    "#,
    )
    .unwrap();
    let (read, write) = std::io::pipe().unwrap();
    let child = cli()
        .current_dir(dir.path())
        .args(["run", "main.lang"])
        .env("SOME_WORKERS", "1")
        .stdin(read)
        .stdout(write)
        .spawn()
        .unwrap();
    assert!(runner::finish(child).unwrap().success());
}
