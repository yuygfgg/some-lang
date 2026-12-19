use super::*;
use std::fs;

fn std_root() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/std"))
}

fn check_source(text: &str) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let path = normalize_path(&dir.path().join("module.lang"));
    check(
        &path,
        &BTreeMap::from([(path.clone(), text.to_owned())]),
        std_root(),
    )
}

#[test]
fn unsaved_imports_keep_their_identity_and_original_syntax() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    let facade = root.join("lib/facade.lang");
    let leaf = root.join("leaf.lang");
    fs::write(&leaf, "old contents").unwrap();
    let buffers = BTreeMap::from([
        (
            entry.clone(),
            "import ./lib/facade as a; import ./leaf as b;
             fn main() -> void { let n = a::read() + b::read(); }"
                .into(),
        ),
        (facade.clone(), "export import ../leaf;".into()),
        (leaf.clone(), "export fn read() -> i64 { 7 }".into()),
    ]);
    let report = check(&entry, &buffers, std_root());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let targets = &report.imports[&ENTRY];
    assert_eq!(targets.len(), 2);
    assert_eq!(report.imports[&targets[0]], [targets[1]]);
    assert_eq!(
        report.sources.text(targets[0]),
        Some(buffers[&facade].as_str())
    );
    assert_eq!(
        report.sources.text(targets[1]),
        Some(buffers[&leaf].as_str())
    );
    assert_eq!(report.parsed[&ENTRY].imports[0].alias.as_deref(), Some("a"));
    let ast::ItemKind::Fn(f) = &report.parsed[&targets[1]].items[0].kind else {
        panic!()
    };
    assert_eq!(f.name, "read");
    assert_eq!(fs::read_to_string(leaf).unwrap(), "old contents");
}

#[test]
fn an_unsaved_sibling_is_available_only_by_relative_path() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    let sibling = root.join("model.lang");
    let check_import = |path: &str| {
        let buffers = BTreeMap::from([
            (
                entry.clone(),
                format!("import {path}; fn main() -> void {{ run(); }}"),
            ),
            (sibling.clone(), "export fn run() -> void {}".into()),
        ]);
        check(&entry, &buffers, std_root())
    };
    let missing = check_import("model");
    assert!(missing.program.is_none());
    assert!(missing.diagnostics[0]
        .message
        .contains("no package exports"));
    let local = check_import("./model");
    assert!(local.diagnostics.is_empty(), "{:?}", local.diagnostics);
    assert_eq!(local.imports[&ENTRY].len(), 1);
}

#[test]
fn a_broken_manifest_does_not_hide_entry_syntax() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("some.toml"), "invalid = ").unwrap();
    let path = normalize_path(&dir.path().join("main.lang"));
    let text = "// title\nfn main() -> void { let x = ; }";
    let report = check(
        &path,
        &BTreeMap::from([(path.clone(), text.into())]),
        std_root(),
    );
    assert!(report.parsed.contains_key(&ENTRY));
    assert_eq!(
        report.sources.span_text(report.comments[0]),
        Some("// title")
    );
    assert_eq!(report.sources.span_text(report.tokens[0].span), Some("fn"));
    assert!(report.diagnostics.iter().any(|d| d.code.code() == "I002"));
    assert!(report.diagnostics.iter().any(|d| d.code.code() == "S001"));
}

#[test]
fn incomplete_calls_preserve_imports_for_completion() {
    let report = check_source("import /clone as c; fn main() -> void { c::");
    assert!(report.program.is_none());
    assert!(report.parsed.contains_key(&report.imports[&ENTRY][0]));
    assert!(report.diagnostics.iter().any(|d| d.code.code() == "S001"));
}

#[test]
fn project_discovery_resolves_library_exports_and_the_selected_sdk() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    fs::write(
        root.join("some.toml"),
        r#"
        manifest_version = 1
        [package]
        name = "app"
        kind = "project"
        [project.entries]
        report = "src/main.lang"
        [dependencies.math]
        path = "math"
    "#,
    )
    .unwrap();
    fs::create_dir(root.join("math")).unwrap();
    fs::write(
        root.join("math/some.toml"),
        r#"
        manifest_version = 1
        [package]
        name = "math"
        kind = "library"
        [some.exports]
        "gauge" = "lib.lang"
        [[native.cmake]]
        path = "absent/CMakeLists.txt"
        target = "absent"
    "#,
    )
    .unwrap();
    let entry = root.join("src/main.lang");
    let buffers = BTreeMap::from([
        (
            entry.clone(),
            "import gauge as g; import /clone; fn main() -> void { g::run(); }".into(),
        ),
        (
            root.join("math/lib.lang"),
            "export fn run() -> void {}".into(),
        ),
    ]);
    let report = check(&entry, &buffers, std_root());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.imports[&ENTRY].len(), 2);
    assert!(report.program.is_some());
}

#[test]
fn a_missing_clone_module_cannot_fall_back_to_the_compiler_sdk() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    let text = "fn main() -> void { let n: i64 = 7; let _ = clone(&n); }";
    let buffers = BTreeMap::from([(entry.clone(), text.into())]);
    let sdk = root.join("sdk");
    let prelude = sdk.join("prelude");
    fs::create_dir_all(&prelude).unwrap();
    fs::write(
        sdk.join("some.toml"),
        r#"manifest_version = 1
        [package]
        name = "minimal"
        kind = "stdlib"
        [some.exports]
        "/clone" = "prelude/clone.lang"
    "#,
    )
    .unwrap();
    let module = prelude.join("clone.lang");
    fs::write(&module, "export fn clone(value: &i64) -> i64 { *value }").unwrap();
    let valid = check(&entry, &buffers, &sdk);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert!(valid.program.is_some());
    fs::remove_file(module).unwrap();
    let report = check(&entry, &buffers, &sdk);
    assert!(report.program.is_none());
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.message.contains("clone.lang")),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn output_names_require_an_ordinary_declaration_or_import() {
    for name in ["print", "print_i64"] {
        let missing = check_source(&format!("fn main() -> void {{ {name}(7); }}"));
        assert!(
            missing
                .diagnostics
                .iter()
                .any(|d| d.code.code() == "T002" && d.message.contains(name)),
            "{:?}",
            missing.diagnostics
        );
        let local = check_source(&format!(
            "fn {name}(n: i64) -> i64 {{ n + 1 }}
             fn main() -> void {{ let _ = {name}(7); }}"
        ));
        assert!(local.diagnostics.is_empty(), "{:?}", local.diagnostics);
        let alias = check_source(&format!(
            "import /clone as {name};
             fn main() -> void {{ let n = 7; let _ = {name}::clone(&n); }}"
        ));
        assert!(alias.diagnostics.is_empty(), "{:?}", alias.diagnostics);
    }
}

#[test]
fn imports_record_the_target_even_when_its_declarations_are_invalid() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("module.lang");
    let buffers = BTreeMap::from([
        (entry.clone(), "import ./bad;".into()),
        (root.join("bad.lang"), "export struct Data { x: ; }".into()),
    ]);
    let report = check(&entry, &buffers, std_root());
    let bad = report.imports[&ENTRY][0];
    assert!(report.parsed.contains_key(&bad));
    let first = &report.diagnostics[0];
    assert!(matches!(first.code, DiagnosticCode::Syntax(_)));
    assert_eq!(first.primary.file, bad);
    assert_eq!(first.related[0].span.file, ENTRY);
}

#[test]
fn a_library_needs_no_main_but_its_bodies_must_type_check() {
    let valid = check_source("export fn value() -> i64 { 7 }");
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert!(valid.program.is_some());
    let invalid = check_source("export fn value() -> i64 { true }");
    assert!(invalid
        .diagnostics
        .iter()
        .any(|error| error.code.code() == "T001"));
    assert!(invalid.program.is_none());
}

#[test]
fn ownership_failures_preserve_types_and_related_spans() {
    let report = check_source(
        "fn main() -> void {
        let a = [7]; let b = move a; let _ = a[0];
    }",
    );
    assert!(report.program.is_some(), "{:?}", report.diagnostics);
    let first = &report.diagnostics[0];
    assert_eq!(first.code.code(), "C005");
    assert_eq!(first.primary.file, ENTRY);
    assert_eq!(first.related[0].span.file, ENTRY);
}

#[test]
fn pure_expansion_is_optional_and_never_runs_main() {
    let dir = tempfile::tempdir().unwrap();
    let path = normalize_path(&dir.path().join("main.lang"));
    let text = r#"import /meta as m;
        fn main() -> void {
            let n = @(|f| m::replace(m::text("42"))) {};
            abort();
        }"#;
    let buffers = BTreeMap::from([(path.clone(), text.into())]);
    let report = check(&path, &buffers, std_root());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_ne!(report.entry, ENTRY);
    assert_eq!(report.sources.text(ENTRY), Some(text));
    assert_eq!(report.program.unwrap().file, report.entry);
    assert!(report.parsed.contains_key(&report.entry));

    let disabled = check_with_meta(&path, &buffers, std_root(), MetaMode::Off);
    assert!(disabled.program.is_none());
    let first = &disabled.diagnostics[0];
    assert_eq!(first.code.code(), "I003");
    assert!(disabled
        .sources
        .span_text(first.primary)
        .unwrap()
        .starts_with("@("));
    assert!(disabled.parsed.contains_key(&ENTRY));
}

#[test]
fn nested_quote_uses_the_unsaved_transformer() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    let helper = root.join("ops.lang");
    fs::write(&helper, "export struct Old {}").unwrap();
    let main = "import ./ops as ops; fn main() -> void { let n: i64 = @(ops::inc){ 6 }; }";
    let ops = r#"import /meta as m;
        export fn inc(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            let x = m::expression(f)?;
            let code = @(m::quote) { $x + 1 };
            m::replace(move code)
        }"#;
    let buffers = BTreeMap::from([(entry.clone(), main.into()), (helper, ops.into())]);
    let report = check(&entry, &buffers, std_root());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(report.sources.text(report.entry).unwrap().contains("+ 1"));
    let target = report.imports[&report.entry][0];
    assert!(report.parsed.contains_key(&target));
    assert!(report.program.is_some());
}

#[test]
fn ownership_errors_after_expansion_keep_original_locations_and_types() {
    let report = check_source(
        r#"import /meta as m;
        fn main() -> void {
            let a = @(|f| m::replace(m::text("[7]"))) {};
            let b = move a;
            let n = a[0];
        }"#,
    );
    assert!(report.program.is_some(), "{:?}", report.diagnostics);
    let error = &report.diagnostics[0];
    assert_eq!(error.code.code(), "C005");
    for (span, line) in [(error.primary, 4), (error.related[0].span, 3)] {
        assert_eq!(span.file, ENTRY);
        assert_eq!(
            report.sources.line_col(ENTRY, span.start).unwrap().line,
            line
        );
    }
}

#[test]
fn only_a_transformation_that_calls_c_needs_full_mode() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    // The only foreign operation is the C library's absolute value function.
    let ops = r#"import /meta as m;
        extern "C" fn abs(n: i32) -> i32 no_park model { model_unknown::<i32>() }
        export fn value() -> i32 { unsafe { abs(-7) } }
        export fn generate(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            if (len(m::bytes(f)) != 0 && value() != 7) { abort(); }
            m::replace(m::text("7"))
        }"#;
    let pure = r#"import ./ops as ops;
        fn main() -> void {
            let n: i32 = @(ops::generate){};
            if (ops::value() == n) { abort(); }
        }"#;
    let mut buffers = BTreeMap::from([
        (entry.clone(), pure.into()),
        (root.join("ops.lang"), ops.into()),
    ]);
    let report = check(&entry, &buffers, std_root());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(report.program.is_some());

    // With nonempty input the same transformation must call abs.
    buffers.insert(entry.clone(), pure.replace("{}", "{ native }"));
    let blocked = check(&entry, &buffers, std_root());
    assert!(blocked.program.is_none());
    assert_eq!(blocked.diagnostics[0].code.code(), "I003");
    assert_eq!(
        blocked.sources.span_text(blocked.diagnostics[0].primary),
        Some("ops::generate")
    );

    #[cfg(unix)]
    {
        let full = check_with_meta(&entry, &buffers, std_root(), MetaMode::Full);
        assert!(full.diagnostics.is_empty(), "{:?}", full.diagnostics);
        assert!(full.program.is_some());
    }
}

#[test]
fn consecutive_calls_share_checked_code_but_keep_independent_inputs_and_errors() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = root.join("main.lang");
    let main = "import ./ops; @(derive) {struct First {}} @(derive) {invalid}";
    let ops = r#"
        import /meta as m;
        export fn derive(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            if (len(m::bytes(f)) < 8) {
                return Result::Err(m::error_at(f, "short declaration"));
            }
            m::append([m::text("fn added() -> void {}")])
        }"#;
    let buffers = BTreeMap::from([
        (entry.clone(), main.into()),
        (root.join("ops.lang"), ops.into()),
    ]);
    let report = check(&entry, &buffers, std_root());
    let error = &report.diagnostics[0];
    assert!(error.message.contains("short declaration"), "{error:?}");
    assert_eq!(report.sources.span_text(error.primary), Some("invalid"));
    assert_eq!(report.sites.len(), 2);
    let first = &report.sites[0];
    let second = &report.sites[1];
    let output = &report.expansions[&first.headers[0].expression];
    assert_eq!(output.replacement, None);
    assert_eq!(output.items, ["fn added() -> void {}"]);
    assert!(!report
        .expansions
        .contains_key(&second.headers[0].expression));
    assert!(error
        .related
        .iter()
        .any(|label| label.span == second.headers[0].expression));
    assert_eq!(
        report
            .sources
            .iter_files()
            .filter(|(_, file)| file.name().ends_with("<expansion-1>")
                || file.name().ends_with("<expansion-2>"))
            .count(),
        1
    );
}
