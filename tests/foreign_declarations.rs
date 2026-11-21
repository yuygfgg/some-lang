use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_mir_test_file, compile_mir_test_source};
use some_lang::source::SourceMap;
use some_lang::types::{is_copyable_shape, type_requires_cleanup, TypeDefKind};

fn rejected(source: &str, reason: &str) {
    let errors = compile_mir_test_source("foreign.lang", source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(reason)),
        "{source}: {errors:#?}"
    );
}

#[test]
fn handles_have_nominal_identity_and_only_external_constructors() {
    let mut program = compile_mir_test_source(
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
    compile_mir_test_source(
        "shadow.lang",
        &format!(
            "{decl} fn main() -> void {{
        let @close = || {{}}; close(); }}"
        ),
    )
    .unwrap();
    compile_mir_test_source(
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
        fn main() -> void { unsafe { coin(); } }
    "#;
    let program = compile_mir_test_source("model_closure.lang", model).unwrap();
    check_main(program, &AnalysisLimits::default()).unwrap();
    rejected(
        "fn main() -> void { return; let x = model_unknown::<bool>(); }",
        "only available",
    );
}

#[test]
fn invalid_unused_foreign_signatures_fail_during_declaration_checking() {
    for (decl, message) in [
        ("fn f<T>(x: T) -> T model { move x }", "generic"),
        ("fn f(x: i64) -> &i64 model { &x }", "C result"),
        ("fn f(x: &[i32]) -> void model {}", "C parameter"),
        ("fn f(x: & &[u8]) -> void model {}", "C parameter"),
        (
            "fn f(@x: fn(&i32) -> i32) -> void model {}",
            "callback parameters",
        ),
        ("fn main() -> void model {}", "reserved C symbol"),
        ("fn double() -> void model {}", "reserved C symbol"),
        ("fn f() -> void {}", "requires a `model` block"),
        ("fn f() -> void;", "requires a `model` block"),
    ] {
        rejected(&format!("extern \"C\" {decl}"), message);
    }
}

#[test]
fn module_binding_keeps_c_symbols_unique_and_unqualified() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.lang");
    let imported = r#"export extern "C" fn lookup() -> i32 model { 0 }"#;
    std::fs::write(dir.path().join("lib.lang"), imported).unwrap();
    std::fs::write(
        &entry,
        "import lib as lib; fn main() -> void { let n = unsafe { lib::lookup() }; }",
    )
    .unwrap();
    let loaded = compile_mir_test_file(&mut SourceMap::new(), &entry, None).unwrap();
    assert!(loaded
        .definitions
        .values()
        .any(|value| value.foreign_symbol.as_deref() == Some("lookup")));
    std::fs::write(dir.path().join("other.lang"), imported).unwrap();
    std::fs::write(
        &entry,
        "import lib as a; import other as b; fn main() -> void {}",
    )
    .unwrap();
    let errors = compile_mir_test_file(&mut SourceMap::new(), &entry, None).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("duplicate C symbol")),
        "{errors:#?}"
    );
}
