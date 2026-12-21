//! Foreign models participate in capability checking and have no executable body.

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

#[test]
fn model_intrinsics_check_their_context_and_result_type() {
    for (source, message) in [
        ("fn main() -> void { let x: i64 = model_unknown(); }", "only available"),
        ("extern \"C\" fn fake() -> i64 model { let x = model_unknown::<&i64>(); *x } fn main() -> void {}", "scalar or an opaque C handle"),
        ("fn main() -> void { let x = ffi_is_null(10); }", "requires an opaque C handle"),
    ] {
        let diagnostics = compile_source("ffi_model.lang", source).unwrap_err();
        assert!(diagnostics.iter().any(|d| d.message.contains(message)), "{diagnostics:?}");
    }
}

#[test]
fn documented_buffer_and_callback_models_pass_analysis() {
    let source = r#"
import /fmt/raw as out;
extern "C" fn write_first(dst: &mut [u8]) -> i32 model {
    if (len(&*dst) == 0) { return -1; }
    dst[0] = 42;
    1
}

extern "C" fn read_one(dst: &mut [u8]) -> i32 model {
    if (len(&*dst) == 0 || model_unknown::<bool>()) {
        return -1;
    }
    dst[0] = model_unknown::<u8>();
    0
}

extern "C" fn visit(@callback: fn(i64) -> void) -> void model {
    while (model_unknown::<bool>()) {
        callback(model_unknown::<i64>());
    }
}

fn main() -> void {
    let @dst: [u8; 1] = [0];
    out::write_i64(unsafe { write_first(&mut dst[..]) } as i64);
    out::write_i64(unsafe { read_one(&mut dst[..]) } as i64);
    unsafe { visit(|value: i64| { drop value; }); }
}
"#;
    let program = compile_source("ffi_documented_models.lang", source).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
}

#[test]
fn default_model_covers_unnamed_arguments_and_preserves_intrinsic_scope() {
    let source = r#"
        extern "C" type Token;
        extern "C" fn update(
            model_unknown: usize,
            _: &mut [u8],
            _: &mut [u8],
            _: fn(i32, Token) -> i32,
            notify: fn(bool) -> void
        ) -> Token no_park;
        fn main() -> void {
            let @a: [u8; 2] = [0, 1];
            let @b: [u8; 2] = [2, 3];
            let @count = 0;
            let token = unsafe {
                update(2, &mut a[..], &mut b[1..],
                    |n: i32, t: Token| if (ffi_is_null(t)) { n } else { 0 },
                    |add: bool| with (p = &mut count) { if (add) { *p += 1; } })
            };
            if (!ffi_is_null(token)) { a[0] = b[1]; }
        }
    "#;
    let program = compile_source("ffi_default.lang", source).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
}

#[test]
fn foreign_models_compose_through_unsafe_foreign_calls() {
    let source = r#"
import /fmt/raw as out;
extern "C" fn c_side_condition() -> bool model {
    model_unknown::<bool>()
}
extern "C" fn choose(left: i32, right: i32) -> i32 model {
    if (unsafe { c_side_condition() }) { left } else { right }
}
fn main() -> void {
    out::write_i64(unsafe { choose(1, 2) } as i64);
}
"#;
    let program = compile_source("ffi_composed_models.lang", source).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
}

#[test]
fn unknown_model_condition_keeps_an_unsafe_branch_reachable() {
    let source = r#"
import /fmt/raw as out;
extern "C" fn status() -> bool model { model_unknown() }
fn main() -> void {
    let @n = 0;
    let p = &n;
    if (unsafe { status() }) { n = 1; }
    out::write_i64(*p);
}"#;
    assert_capability_error(source);
    assert_capability_error(&source.replace(" model { model_unknown() }", ";"));
}

fn assert_capability_error(source: &str) {
    let program = compile_source("ffi_model.lang", source).unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|d| matches!(d.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
        "{errors:?}"
    );
}

#[test]
fn repeated_callback_checks_each_invocation_with_its_capture_state() {
    let main = r#"
fn main() -> void {
    let a: Array<i64> = [1];
    let work = || with (a = move a) { let v = move a; drop v; };
    unsafe { visit(move work); }
}"#;
    let source = |model: &str| {
        format!(r#"extern "C" fn visit(@callback: fn() -> void) -> void{model}{main}"#)
    };
    assert_capability_error(&source(";"));
    assert_capability_error(&source(
        " model { while (model_unknown::<bool>()) { callback(); } }",
    ));
    let once = source(" model { callback(); }");
    let program = compile_source("ffi_once.lang", &once).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
}

#[test]
fn interpreter_stops_before_any_statement_of_the_model() {
    let source = r#"import /fmt/raw as out;
extern "C" fn print_status() -> void model { out::write_i64(99); }
fn main() -> void { out::write_i64(1); unsafe { print_status(); } }"#;
    let program = compile_source("ffi_interpreter.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let outcome = execute_checked(&checked, ExecutionLimits::default());
    assert!(
        matches!(outcome, ExecutionOutcome::RuntimeError {ref error,ref output,..} if error.message.contains("print_status") && output.is_empty()),
        "{outcome:?}"
    );
}

#[test]
fn foreign_handles_are_thread_bound_through_captures_results_and_borrows() {
    let binding = r#"extern "C" type Db;
extern "C" fn acquire() -> Db model { model_unknown() }
extern "C" fn index() -> usize model { model_unknown() }
struct Conn { db: Db; }
struct Handles { items: Array<Db>; }
fn id<T>(value: T) -> T { move value }
"#;
    for main in [
        "let db = unsafe { acquire() }; let t = spawn(|| with (db = db) { ffi_is_null(db) }); let _ = join(move t);",
        "let db = unsafe { acquire() }; let t = spawn(|| with (db = &db) { ffi_is_null(*db) }); let _ = join(move t);",
        "let conn = id(Conn { db: unsafe { acquire() } }); let t = spawn(|| with (conn = move conn) { ffi_is_null(conn.db) }); let _ = join(move t);",
        "let db = unsafe { acquire() }; let vals = [db]; let t = spawn(|| with (vals = move vals) { ffi_is_null(vals[0]) }); let _ = join(move t);",
        "let vals: Array<Db> = [unsafe { acquire() }]; let db = vals[unsafe { index() }]; let t = spawn(|| with (db = db) { ffi_is_null(db) }); let _ = join(move t);",
        "let vals: Array<Db> = [unsafe { acquire() }]; let view = &vals[..]; let db = view[unsafe { index() }]; let t = spawn(|| with (db = db) { ffi_is_null(db) }); let _ = join(move t);",
        "let vals = Handles { items: [unsafe { acquire() }] }; let db = vals.items[unsafe { index() }]; let t = spawn(|| with (db = db) { ffi_is_null(db) }); let _ = join(move t);",
        "let vals = [Option::None, Option::Some(unsafe { acquire() })]; let view = &vals[1..]; let item = view[0]; let t = spawn(|| with (v = move item) { drop v; }); join(move t);",
        "let vals: Array<Db> = [unsafe { acquire() }]; let group = shared(move vals); let alias = retain(&group); let t = spawn(|| with (alias = move alias) { release(move alias); }); join(move t);",
        "let db = unsafe { acquire() }; let f = || with (db = db) { ffi_is_null(db) }; let group = shared(move f); let alias = retain(&group); let t = spawn(|| with (alias = move alias) { release(move alias); }); join(move t);",
        "let @db: Option<Db> = Option::None; let t = spawn(|| with (dst = &mut db) { *dst = Option::Some(unsafe { acquire() }); }); join(move t);",
        "let db = unsafe { acquire() }; let handle = shared(db); let t = spawn(|| with (handle = move handle) { release(move handle); }); join(move t);",
        "let work = || { unsafe { acquire() } }; let t = spawn(move work); let db = join(move t);",
    ] {
        let source = format!("{binding} fn main() -> void {{ {main} }}");
        let program = compile_source("ffi_threads.lang", &source).unwrap();
        let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
        assert!(errors.iter().any(|d| d.message.contains("thread-bound")), "{errors:?}");
    }
    for main in [
        "let db = unsafe { acquire() }; let t = spawn(|| 1); let _ = join(move t); let _ = ffi_is_null(db);",
        "let t = spawn(|| { let db = unsafe { acquire() }; ffi_is_null(db) }); let _ = join(move t);",
        "let vals: Array<Db> = [unsafe { acquire() }]; let flag = ffi_is_null(vals[unsafe { index() }]); let t = spawn(|| with (f = flag) { f }); let _ = join(move t);",
        "let @n = 0; let t = spawn(|| with (dst = &mut n) { let db = unsafe { acquire() }; *dst = if (ffi_is_null(db)) { 0 } else { 1 }; }); join(move t);",
        "let vals: Array<i64> = [0]; let t = spawn(|| with (view = &vals[..]) { view[unsafe { index() }] }); let _ = join(move t);",
        "let vals = [Option::Some(unsafe { acquire() }), Option::None]; let view = &vals[1..]; let item = view[0]; let t = spawn(|| with (v = move item) { drop v; }); join(move t);",
    ] {
        let source = format!("{binding} fn main() -> void {{ {main} }}");
        let program = compile_source("ffi_threads_local.lang", &source).unwrap();
        check_main(program, &AnalysisLimits::default()).unwrap();
    }
}

#[test]
fn buffer_marshalling_requires_all_bytes_within_the_view() {
    let model = r#"extern "C" fn examine(data: &[u8]) -> usize model { len(data) }"#;
    let caller = r#"fn main() -> void {
        let @a: Array<u8> = [1, 2, 3];
        drop a[0];
        let n = unsafe { examine(&a[1..3]) };
    }"#;
    let program = compile_source("ffi_disjoint.lang", &format!("{model} {caller}")).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
    let program = compile_source(
        "ffi_hole.lang",
        &format!("{model} {}", caller.replace("1..3", "0..3")),
    )
    .unwrap();
    assert!(check_main(program, &AnalysisLimits::default()).is_err());
    let mutable = r#"extern "C" fn overwrite(data: &mut [u8]) -> void model { }
fn main() -> void {
    let @a: Array<u8> = [1, 2, 3];
    drop a[0];
    unsafe { overwrite(&mut a[..]); }
}"#;
    let program = compile_source("ffi_mut_hole.lang", mutable).unwrap();
    assert!(check_main(program, &AnalysisLimits::default()).is_err());
}

#[test]
fn a_claim_cannot_publish_a_new_thread_bound_handle() {
    let source = r#"
extern "C" type Db;
extern "C" fn acquire() -> Db model { model_unknown() }
fn main() -> void {
    let empty: Option<Db> = Option::None;
    let group = shared(move empty);
    match (try_claim(&group)) {
        Option::Some(@c) => {
            { let p = claim_mut(&mut c); *p = Option::Some(unsafe { acquire() }); }
            publish(move c);
        },
        Option::None => {},
    }
    release(move group);
}"#;
    let program = compile_source("ffi_publish.lang", source).unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains("publish")),
        "{errors:?}"
    );
}
