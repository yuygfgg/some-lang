use std::{fs, path::Path};

use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{
    compile_source, CliOutcome, SomeLangDriver, EXIT_SOURCE_ABORT, EXIT_SOURCE_REJECTED,
    EXIT_SUCCESS,
};
use some_lang::source::SourceMap;
use tempfile::TempDir;

struct Project(TempDir);

impl Project {
    fn new(files: &[(&str, &str)]) -> Self {
        let project = Self(tempfile::tempdir().unwrap());
        for (name, text) in files {
            project.write(name, text);
        }
        project
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.path().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn invoke(&self, args: &[&str]) -> (CliOutcome, SourceMap) {
        let mut sources = SourceMap::new();
        sources.add_file("earlier.lang", "").unwrap();
        let entry = self.0.path().join("main.lang");
        let args = args
            .iter()
            .copied()
            .chain([entry.to_str().unwrap()])
            .map(str::to_owned);
        let outcome = SomeLangDriver::new(&mut sources, args).run();
        (outcome, sources)
    }

    fn success(&self, args: &[&str]) -> Vec<u8> {
        let (outcome, sources) = self.invoke(args);
        assert_eq!(outcome.code, EXIT_SUCCESS, "{}", outcome.render(&sources));
        outcome.output
    }

    fn rejected_at(&self, file: &str, message: &str) {
        let (outcome, sources) = self.invoke(&["check"]);
        assert_eq!(
            outcome.code,
            EXIT_SOURCE_REJECTED,
            "{}",
            outcome.render(&sources)
        );
        assert!(
            outcome
                .diagnostics
                .iter()
                .any(|error| error.message.contains(message)
                    && Path::new(sources.file_name(error.primary.file).unwrap()).ends_with(file)),
            "{}",
            outcome.render(&sources)
        );
    }
}

#[test]
fn exported_guard_runs_its_destructor_at_explicit_drop_and_scope_exit() {
    let p = Project::new(&[
        (
            "main.lang",
            include_str!("../examples/destructors/main.lang"),
        ),
        (
            "guard.lang",
            include_str!("../examples/destructors/guard.lang"),
        ),
    ]);
    p.success(&["check"]);
    assert_eq!(p.success(&["run"]), b"1 2\n");
}

#[test]
fn qualified_types_constructors_patterns_generics_and_entry_main() {
    let p = Project::new(&[
        (
            "main.lang",
            "import ./lib/api as api;
            fn main() -> void {
                let p: api::model::Pair<i64> = api::model::Pair::<i64> { x: 37 };
                let api::model::Pair { x: n } = p;
                let v = api::model::Event::Value(n);
                match (v) { api::model::Event::Value(x) => print_i64(api::read(x)),
                            api::model::Event::End => abort(), }
            }",
        ),
        (
            "lib/api.lang",
            "export import model as model;
            fn helper() -> i64 { 5 }
            export fn read(n: i64) -> i64 { helper() + n }
            fn main() -> void { abort(); }",
        ),
        (
            "lib/model.lang",
            "export struct Pair<T> { x: T; }
            export enum Event { Value(i64), End, }
            fn helper() -> i64 { 999 }",
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"42");
    p.success(&["check"]);
    for mode in ["mir", "schema", "analysis"] {
        assert!(!p.success(&["dump", mode]).is_empty(), "{mode}");
    }
    p.write("main.lang", "import lib/api; fn other() -> void {}");
    p.rejected_at("main.lang", "main");
}

#[test]
fn reexports_deduplicate_by_origin_and_only_used_names_need_disambiguation() {
    let p = Project::new(&[
        (
            "main.lang",
            "import left; import right; fn main() -> void { print_i64(shared_value()); }",
        ),
        (
            "left.lang",
            "export import common; export fn collide() -> void {}",
        ),
        (
            "right.lang",
            "export import ./common; export fn collide() -> void {}",
        ),
        ("common.lang", "export fn shared_value() -> i64 { 8 }"),
    ]);
    assert_eq!(p.success(&["run"]), b"8");
    let (outcome, sources) = p.invoke(&["check"]);
    assert_eq!(outcome.code, EXIT_SUCCESS);
    assert_eq!(sources.file_count(), 5);
    p.write(
        "main.lang",
        "import left; import right; fn main() -> void { collide(); }",
    );
    p.rejected_at("main.lang", "ambiguous name `collide`");
    let (outcome, sources) = p.invoke(&["check"]);
    let labels = &outcome.diagnostics[0].related;
    assert_eq!(labels.len(), 2);
    assert_ne!(labels[0].span.file, labels[1].span.file);
    assert!(outcome.render(&sources).contains("left.lang"));
    p.write(
        "main.lang",
        "import left; import right; fn main() -> void {
        let collide = |n: i64| n + 1; print_i64(collide(8)); }",
    );
    assert_eq!(p.success(&["run"]), b"9");
}

#[test]
fn visibility_and_reserved_names_apply_to_each_module() {
    let p = Project::new(&[
        (
            "lib.lang",
            "fn hidden() -> void {} export fn visible() -> void {}",
        ),
        ("facade.lang", "import lib;"),
    ]);
    for (imports, call, message) in [
        ("import lib;", "hidden()", "hidden"),
        ("import lib;", "lib::visible()", "lib"),
        ("import lib as m;", "visible()", "visible"),
        ("import lib as m;", "m::hidden()", "does not export"),
        ("import lib as m;", "m::abort()", "does not export"),
        ("import facade;", "visible()", "visible"),
    ] {
        p.write(
            "main.lang",
            &format!("{imports} fn main() -> void {{ {call}; }}"),
        );
        p.rejected_at("main.lang", message);
    }
    p.write("main.lang", "import lib; fn main() -> void {}");
    for source in ["fn spawn() -> void {}", "struct Atomic {}"] {
        p.write("lib.lang", source);
        p.rejected_at("lib.lang", "reserved by the prelude");
    }
    p.write("lib.lang", "import other as Atomic;");
    p.rejected_at("lib.lang", "reserved by the prelude");
}

#[test]
fn qualified_paths_report_both_alias_and_type_candidates() {
    let p = Project::new(&[
        ("main.lang", ""),
        ("model.lang", "export enum E { F(i64) }"),
        ("lib.lang", "export fn F(x: i64) -> i64 { 100 + x }"),
    ]);
    for declaration in ["enum E { F(i64) }", "import model;"] {
        p.write(
            "main.lang",
            &format!(
                "import lib as E; {declaration}
            fn main() -> void {{ let x = E::F(3); }}"
            ),
        );
        p.rejected_at("main.lang", "ambiguous qualifier `E`");
        let (outcome, _) = p.invoke(&["check"]);
        assert_eq!(outcome.diagnostics[0].related.len(), 2);
    }
}

#[test]
fn import_errors_escape_controls_in_paths() {
    let p = Project::new(&[("main.lang", "import missing;")]);
    let dir = p.0.path().join("line\nbreak\u{1b}");
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.lang");
    for import in ["missing", "main"] {
        fs::write(&entry, format!("import {import};")).unwrap();
        let mut sources = SourceMap::new();
        let args = ["check".into(), entry.to_string_lossy().into_owned()];
        let outcome = SomeLangDriver::new(&mut sources, args.into_iter()).run();
        assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
        let message = &outcome.diagnostics[0].message;
        assert!(message.contains("line\\nbreak\\u{1b}"), "{message:?}");
    }
}

#[test]
fn dependency_errors_and_aborts_keep_their_file_ids() {
    let p = Project::new(&[
        ("main.lang", "import lib; fn main() -> void { do_it(); }"),
        ("lib.lang", "export fn do_it() -> void {\n abort();\n}"),
    ]);
    let (outcome, sources) = p.invoke(&["run"]);
    assert_eq!(outcome.code, EXIT_SOURCE_ABORT);
    assert!(
        outcome.render(&sources).contains("lib.lang:2:"),
        "{}",
        outcome.render(&sources)
    );
    p.write(
        "lib.lang",
        "fn bad(x: Missing) -> void {} export fn do_it() -> void {}",
    );
    p.rejected_at("lib.lang", "unknown type");
    p.write("lib.lang", "export fn do_it() -> void {");
    let (outcome, sources) = p.invoke(&["check"]);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    let error = &outcome.diagnostics[0];
    assert!(sources
        .file_name(error.primary.file)
        .unwrap()
        .ends_with("lib.lang"));
    assert!(error.related.iter().any(|label| sources
        .file_name(label.span.file)
        .unwrap()
        .ends_with("main.lang")));
    p.write("lib.lang", "import missing;");
    p.rejected_at("lib.lang", "cannot resolve import");
    p.write("lib.lang", "import main;");
    p.rejected_at("lib.lang", "import cycle");
}

#[test]
fn capability_analysis_follows_loans_across_module_boundaries() {
    let p = Project::new(&[
        (
            "main.lang",
            "import client; fn main() -> void { client(); }",
        ),
        (
            "client.lang",
            "import borrow; export fn client() -> void {
            let @x: i64 = 1; let parent = &mut x; let child = lend(&mut *parent);
            *parent = 2; *child = 3;
        }",
        ),
        (
            "borrow.lang",
            "export fn lend(r: &mut i64) -> &mut i64 { &mut *r }",
        ),
    ]);
    let (outcome, sources) = p.invoke(&["check"]);
    assert_eq!(
        outcome.code,
        EXIT_SOURCE_REJECTED,
        "{}",
        outcome.render(&sources)
    );
    assert!(
        outcome
            .diagnostics
            .iter()
            .any(|error| matches!(error.code, DiagnosticCode::Capability(_))
                && sources
                    .file_name(error.primary.file)
                    .unwrap()
                    .ends_with("client.lang")),
        "{}",
        outcome.render(&sources)
    );
}

#[test]
fn standard_root_and_in_memory_entry_resolve_from_their_own_directories() {
    let p = Project::new(&[
        (
            "main.lang",
            "import nested/lib; fn main() -> void { go(); }",
        ),
        (
            "nested/lib.lang",
            "import /std/output; export fn go() -> void { emit(); }",
        ),
        (
            "std/output.lang",
            "export fn emit() -> void { print(\"default\"); }",
        ),
        (
            "sdk/std/output.lang",
            "export fn emit() -> void { print(\"sdk\"); }",
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"default");
    let sdk = p.0.path().join("sdk");
    assert_eq!(
        p.success(&["--std-root", sdk.to_str().unwrap(), "run"]),
        b"sdk"
    );
    let entry = p.0.path().join("unsaved.lang");
    compile_source(
        entry.to_str().unwrap(),
        "import nested/lib; fn main() -> void { go(); }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let program =
        some_lang::compile_file(&mut sources, &p.0.path().join("main.lang"), Some(&sdk)).unwrap();
    assert_eq!(program.entry_main().unwrap().span.file, program.file);
    assert_eq!(sources.file_count(), 3);
}

#[test]
fn splitting_the_row_pipeline_preserves_its_output() {
    let original = include_str!("../examples/row_pipeline.lang");
    let p = Project::new(&[("main.lang", original)]);
    let expected = p.success(&["run"]);

    let (library, main) = original.split_once("fn main()").unwrap();
    let (types, processing) = library.split_once("fn expect(").unwrap();
    let types = types
        .replace("\nstruct ", "\nexport struct ")
        .replace("\nenum ", "\nexport enum ");
    let mut processing = format!("import types;\nfn expect({processing}");
    for name in ["expect", "expect_contents", "print_line", "run_pipeline"] {
        processing = processing.replace(&format!("fn {name}("), &format!("export fn {name}("));
    }
    p.write("types.lang", &types);
    p.write("processing.lang", &processing);
    p.write("main.lang", &format!("import processing;\nfn main(){main}"));
    assert_eq!(p.success(&["run"]), expected);
}
