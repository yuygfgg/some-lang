use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_file, compile_source};
use some_lang::source::SourceMap;
use some_lang::types::{is_copyable_shape, type_requires_cleanup, TypeDefKind};

fn rejected(source: &str, reason: &str) {
    let errors = compile_source("foreign.lang", source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(reason)),
        "{source}: {errors:#?}"
    );
}

#[test]
fn handles_have_nominal_identity_and_only_external_constructors() {
    let mut program = compile_source(
        "foreign.lang",
        r#"
        extern "C" type Db;
        extern "C" type Stmt;
        extern "C" fn identity(db: Db) -> Db model { db }
        fn wrapper(db: Db) -> Db { unsafe { identity(db) } }
        fn main() -> void {}
    "#,
    )
    .unwrap();
    let db = program.definitions.type_def_id("Db").unwrap();
    assert_eq!(
        program.definitions.type_def(db).unwrap().kind,
        TypeDefKind::ForeignHandle
    );
    let ty = program.types.nominal(db, Vec::new());
    assert!(is_copyable_shape(&program.definitions, &program.types, ty));
    assert!(!type_requires_cleanup(
        &program.definitions,
        &program.types,
        ty
    ));

    rejected(
        r#"extern "C" type Db; fn fake() -> Db { Db {} }"#,
        "cannot be constructed",
    );
    rejected(
        r#"extern "C" type Db; extern "C" type Stmt;
        extern "C" fn close(db: Db) -> void model {}
        fn wrong(stmt: Stmt) -> void { unsafe { close(stmt); } }"#,
        "mismatch",
    );
}

#[test]
fn external_call_requires_a_direct_unsafe_site() {
    let decl = r#"extern "C" fn close() -> void model {}"#;
    for body in ["close();", "unsafe { close(); } close();"] {
        rejected(
            &format!("{decl} fn main() -> void {{ {body} }}"),
            "requires an `unsafe` block",
        );
    }
    rejected(
        &format!("{decl} fn main() -> void {{ let f = unsafe {{ close }}; f(); }}"),
        "requires a direct call",
    );
    compile_source(
        "shadow.lang",
        &format!(
            "{decl} fn main() -> void {{
        let @close = || {{}}; close(); }}"
        ),
    )
    .unwrap();
    compile_source(
        "next_stmt.lang",
        &format!(
            "{decl} fn update(slot: &mut i32) -> void {{
        unsafe {{ close(); }}
        *slot = 5;
    }}"
        ),
    )
    .unwrap();
}

#[test]
fn model_unknown_uses_the_lexical_model_scope() {
    let model = r#"
        extern "C" fn coin() -> bool model {
            let sample = || model_unknown::<bool>();
            sample()
        }
        fn main() -> void { unsafe { let _ = coin(); } }
    "#;
    let program = compile_source("model_closure.lang", model).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
    rejected(
        "fn main() -> void { return; let x = model_unknown::<bool>(); }",
        "only available",
    );
}

#[test]
fn markers_require_executable_code_even_in_a_nested_closure() {
    for body in ["#ok assert true;", "let f = || { #ok assert true; }; f();"] {
        rejected(
            &format!(r#"extern "C" fn probe() -> void model {{ {body} }}"#),
            "proof markers are not allowed in a foreign model",
        );
    }
}

#[test]
fn invalid_unused_foreign_signatures_fail_during_declaration_checking() {
    for (decl, message) in [
        ("fn f<T>(x: T) -> T model { move x }", "generic"),
        ("fn f(x: i64) -> &i64 model { &x }", "C result"),
        ("fn f(x: &[Array<i32>]) -> void model {}", "C parameter"),
        ("fn f(x: & &[u8]) -> void model {}", "C parameter"),
        (
            "fn f(@x: fn(&i32) -> i32) -> void model {}",
            "callback parameters",
        ),
        ("fn main() -> void model {}", "reserved C symbol"),
        ("fn double() -> void model {}", "reserved C symbol"),
        ("fn f() -> void {}", "expected `;` or a `model` block"),
        ("fn f(x: &Array<i32>) -> void;", "C parameter"),
        ("fn f() -> &i64;", "C result"),
        ("fn f() -> i32 model {}", "mismatch"),
    ] {
        rejected(&format!("extern \"C\" {decl}"), message);
    }
}

#[test]
fn no_park_is_a_contextual_foreign_declaration_modifier() {
    let program = compile_source(
        "foreign.lang",
        r#"
        extern "C" fn current(no_park: i64) -> i64 no_park model { no_park }
        extern "C" fn notify() -> void no_park model {}
        extern "C" fn suspend() -> void model {}
        fn no_park() -> void {}
        fn main() -> void { no_park(); unsafe { notify(); suspend(); } }
    "#,
    )
    .unwrap();
    for (name, expected) in [
        ("current", Some(true)),
        ("notify", Some(true)),
        ("suspend", Some(false)),
        ("no_park", None),
    ] {
        let binding = &program.definitions.value(name).unwrap().foreign;
        assert_eq!(binding.as_ref().map(|f| f.no_park), expected, "{name}");
    }
    rejected(
        "fn f() -> void no_park {}",
        "only available on an external function",
    );
    rejected(r#"extern "C" fn f() no_park model {}"#, "`->`");
}

#[test]
fn affinity_and_parking_are_independent_foreign_contracts() {
    let program = compile_source(
        "affinity.lang",
        r#"
        extern "C" fn bound() -> void no_park model {}
        extern "C" fn portable() -> void no_affinity;
        extern "C" fn both() -> void no_park no_affinity;
        extern "C" fn reversed() -> void no_affinity no_park model {}
        fn main() -> void { let no_affinity = 1; }
        "#,
    )
    .unwrap();
    for (name, expected) in [
        ("bound", (true, false)),
        ("portable", (false, true)),
        ("both", (true, true)),
        ("reversed", (true, true)),
    ] {
        let f = program
            .definitions
            .value(name)
            .unwrap()
            .foreign
            .as_ref()
            .unwrap();
        assert_eq!((f.no_park, f.no_affinity), expected, "{name}");
    }
    rejected(
        "fn f() -> void no_affinity {}",
        "only available on an external function",
    );
    rejected(
        r#"extern "C" fn f() -> void no_affinity no_affinity model {}"#,
        "duplicate",
    );
}

#[test]
fn module_binding_keeps_c_symbols_unique_and_unqualified() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    let imported = r#"export extern "C" fn lookup() -> i32 no_park model { 0 }"#;
    std::fs::write(dir.path().join("lib.lang"), imported).unwrap();
    std::fs::write(
        &entry,
        "import ./lib as lib; fn main() -> void { let n = unsafe { lib::lookup() }; }",
    )
    .unwrap();
    let loaded = compile_file(&mut SourceMap::new(), &entry, None).unwrap();
    assert!(loaded.definitions.values().any(|value| value
        .foreign
        .as_ref()
        .is_some_and(|f| f.symbol == "lookup" && f.no_park)));
    std::fs::write(dir.path().join("other.lang"), imported).unwrap();
    std::fs::write(
        &entry,
        "import ./lib as a; import ./other as b; fn main() -> void {}",
    )
    .unwrap();
    let errors = compile_file(&mut SourceMap::new(), &entry, None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("duplicate C symbol")),
        "{errors:#?}"
    );
}

#[test]
fn a_copied_sdk_can_bind_the_runtime_and_custom_modules_keep_their_c_symbols() {
    let dir = tempfile::tempdir().unwrap();
    let sdk = dir.path().join("sdk");
    std::fs::create_dir(&sdk).unwrap();
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    std::fs::create_dir(sdk.join("runtime")).unwrap();
    std::fs::create_dir(sdk.join("wait")).unwrap();
    for name in [
        "runtime/task_abi.lang",
        "runtime/wait_handle.lang",
        "wait/wait.lang",
    ] {
        std::fs::copy(std.join(name), sdk.join(name)).unwrap();
    }
    std::fs::write(
        sdk.join("some.toml"),
        r#"manifest_version = 1
        [package]
        name = "std"
        kind = "stdlib"
        [some.exports]
        "/runtime/task_abi" = "runtime/task_abi.lang"
        "/wait" = "wait/wait.lang"
        "#,
    )
    .unwrap();
    let entry = dir.path().join("main.lang");
    std::fs::write(
        &entry,
        "import /wait as wait; fn main() -> void { wait::sleep_ms(0); }",
    )
    .unwrap();
    let compile = || compile_file(&mut SourceMap::new(), &entry, Some(&sdk));
    compile().unwrap();

    std::fs::write(
        &entry,
        "import ./sdk/wait/wait as wait; fn main() -> void { wait::sleep_ms(0); }",
    )
    .unwrap();
    compile_file(&mut SourceMap::new(), &entry, None).unwrap();

    let custom = r#"export extern "C" fn fd_close(fd: i32) -> i32 model { 42 }"#;
    std::fs::write(sdk.join("runtime/task_abi.lang"), custom).unwrap();
    std::fs::write(
        &entry,
        "import /runtime/task_abi as abi; fn main() -> void { unsafe { let _ = abi::fd_close(-1); } }",
    )
    .unwrap();
    let program = compile().unwrap();
    assert!(program.definitions.values().any(|f| f
        .foreign
        .as_ref()
        .is_some_and(|binding| binding.symbol == "fd_close")));

    let forged = r#"extern "C" fn sl_std_fd_close() -> i32 no_park model { 42 }"#;
    std::fs::write(sdk.join("runtime/task_abi.lang"), forged).unwrap();
    std::fs::write(
        &entry,
        "import /runtime/task_abi as abi; fn main() -> void {}",
    )
    .unwrap();
    let errors = compile().unwrap_err();
    assert!(errors
        .iter()
        .any(|e| e.message.contains("reserved C symbol `sl_std_fd_close`")));
}

#[test]
fn c_record_layout_is_checked_even_without_a_call() {
    for (decl, message) in [
        ("struct Empty {}", "must have fields"),
        ("struct Generic<T> { x: T; }", "cannot be generic"),
        ("struct Invalid { x: [u32; 0]; }", "positive length"),
        ("struct Invalid { x: Array<i32>; }", "C struct"),
        ("struct Invalid { x: &i32; }", "C struct"),
        (
            "struct Bad { x: [Plain; 2]; } struct Plain { n: u8; }",
            "C struct",
        ),
        ("struct Bad { x: Bad; }", "C struct"),
        ("struct Bad { int: i32; }", "reserved C field"),
        ("struct Bad { n: i32; } drop(x: &mut Bad) {}", "destructor"),
        (
            "struct Bad { n: i32; } extern \"C\" fn Bad() -> void;",
            "duplicate C symbol",
        ),
        ("fn bad(x: [u32; 2]) -> void;", "C parameter"),
        ("fn bad() -> [u32; 2];", "C result"),
    ] {
        rejected(&format!("extern \"C\" {decl}"), message);
    }
}

#[test]
fn c_records_preserve_handle_thread_restrictions() {
    let program = compile_source(
        "thread.lang",
        r#"
        extern "C" type Device;
        extern "C" struct Reading { owner: Device; value: i64; }
        extern "C" fn read_device() -> Reading;
        fn main() -> void {
            let r = unsafe { read_device() };
            let t = spawn(|| with (v = r) { ffi_is_null(v.owner) });
            let _ = join(move t);
        }
        "#,
    )
    .unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|d| d.message.contains("thread") || d.message.contains("Send")),
        "{errors:?}"
    );
}
