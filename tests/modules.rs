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
fn prelude_variants_and_operator_implementations_cross_module_boundaries() {
    let project = Project::new(&[
        ("units.lang", "export struct Step { n: i32; }"),
        (
            "scale.lang",
            r#"
            import ./units as u;
            impl mul(factor: i32, step: u::Step) -> u::Step {
                u::Step { n: factor * step.n }
            }
        "#,
        ),
        (
            "main.lang",
            r#"
            import ./units as u;
            import ./scale;
            fn mul(x: i32) -> i32 { x }
            fn main() -> void {
                let step = u::Step { n: 3 };
                if ((2*step).n != 6 || mul(3) != 3) { abort(); }
                let earlier = Ordering::Less;
                match (earlier) { Ordering::Less => {}, _ => abort(), }
            }
        "#,
        ),
    ]);
    project.success(&["run"]);
    project.write(
        "main.lang",
        "import /ops as o; enum Ordering { Local }
         fn main()->void { let x = Ordering::Local;
            if (o::Ordering::Less >= o::Ordering::Equal) { abort(); } }",
    );
    project.success(&["run"]);
}

#[test]
fn named_infix_calls_resolve_module_paths_and_evaluate_operands_once() {
    let p = Project::new(&[
        ("ops.lang", "export fn left<T>(a:T,b:T) -> T { move a }"),
        ("api.lang", "export import ./ops as ops;"),
        (
            "main.lang",
            r#"
            import /fmt/raw as out;
            import ./api as api;
            fn log(x: i64) -> i64 { out::write_i64(x); x }
            fn main() -> void {
                let @combine = |a:i64,b:i64| a + b;
                let n = log(2)`api::ops::left::<i64>`log(3);
                out::write_i64(n `combine` log(4));
            }
            "#,
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"2346");
    p.write(
        "main.lang",
        "import ./api as api; fn main() -> void { let n = 1`api::left`2; }",
    );
    p.rejected_at("main.lang", "does not export `left`");
}

#[test]
fn receiver_selectors_follow_import_visibility_and_preserve_call_order() {
    let p = Project::new(&[
        (
            "ops.lang",
            "export fn choose(x: i64, value: i64) -> i64 = value.choose { value + x }
                      fn private(value: i64) -> i64 = .hidden { value }",
        ),
        ("api.lang", "export import ./ops as ops;"),
        (
            "main.lang",
            r#"
            import /fmt/raw as out;
            import ./api as api;
            fn log(x: i64) -> i64 { out::write_i64(x); x }
            fn main() -> void { out::write_i64(log(2).api::ops::choose(log(1))); }
        "#,
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"123");
    p.write(
        "main.lang",
        "import ./ops as lib; fn main() -> void { let x = 1; x.lib::hidden(); }",
    );
    p.rejected_at("main.lang", "does not export selector");
    p.write(
        "main.lang",
        "import ./ops as lib; fn main() -> void { let x = 1; x.choose(7); }",
    );
    assert_eq!(p.invoke(&["check"]).0.code, EXIT_SOURCE_REJECTED);
}

#[test]
fn selector_ambiguity_is_local_to_a_use_across_imports() {
    let p = Project::new(&[
        (
            "a.lang",
            "export fn first(value: i64) -> i64 = .label { 1 }",
        ),
        (
            "b.lang",
            "export fn second(value: i64) -> i64 = .label { 2 }",
        ),
        ("main.lang", "import ./a; import ./b; fn main() -> void {}"),
    ]);
    p.success(&["check"]);
    p.write(
        "main.lang",
        "import ./a; import ./b; fn main() -> void { let x = 1; x.label(); }",
    );
    p.rejected_at("main.lang", "ambiguous receiver selector");
}

#[test]
fn selectors_borrow_places_and_callable_fields_keep_their_call_syntax() {
    let p = Project::new(&[(
        "main.lang",
        r#"
        import /fmt/raw as out;
        struct Counter { n: i64; count: fn() -> i64; }
        fn add(c: &mut Counter) -> void = .increment { (*c).n += 1; }
        fn current(c: &Counter) -> i64 = .count { (*c).n }
        fn one() -> i64 { 1 }
        fn use_ref(c: &mut Counter) -> void { c.increment(); }
        fn main() -> void {
            let @c = Counter { n: 3, count: one };
            c.increment();
            use_ref(&mut c);
            out::write_i64(c.count());
            out::write_i64(current(&c));
        }
    "#,
    )]);
    assert_eq!(p.success(&["run"]), b"15");
    p.write(
        "main.lang",
        "fn add(c: &mut i64) -> void = .increment { *c += 1; }
         fn main() -> void { let c = 1; c.increment(); }",
    );
    p.rejected_at("main.lang", "immutable binding");
    p.write(
        "main.lang",
        "fn one(c: i64) -> void = .take {}
         fn two(c: &i64) -> void = .take {}
         fn main() -> void {}",
    );
    p.rejected_at("main.lang", "overlapping receiver selector");
}

#[test]
fn dependency_bound_selects_the_item_type_in_a_generic_generator() {
    let p = Project::new(&[(
        "main.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Count { value: i64; }
        interface<C -> Item> fn read(c: &C) -> Item = .read;
        interface Reader<Item> = read<Item>;
        impl read<i64>(c: &Count) { (*c).value }
        fn doubled(n: &i64) -> i64 = .twice { *n + *n }
        fn forward<G, C: Reader<Item = _>>(g: G, c: &C) -> G {
            let _ = c.read();
            move g
        }
        gen once<C: Reader<Item = _>>(c: &C) -> Item { yield c.read(); }
        gen unchanged<T>(x: T) -> T { yield move x; }
        fn main() -> void {
            let c = Count { value: 7 };
            let @g = once(&c);
            let x = next(&mut g).unwrap();
            out::write_i64(x.twice());
            let @another = forward(once(&c), &c);
            for (x in &mut another) { out::write_i64(x.twice()); }
            let @third = forward(unchanged(3), &c);
            for (x in &mut third) { out::write_i64(x.twice()); }
        }
    "#,
    )]);
    assert_eq!(p.success(&["run"]), b"14146");
    p.write(
        "main.lang",
        "import /fmt/raw as out;
        gen numbers() -> i64 { yield 1; }
        fn doubled(n: &i64) -> i64 = .twice { *n + *n }
        fn main() -> void { let g = numbers(); out::write_i64(g.twice()); }",
    );
    p.rejected_at("main.lang", "no selector `twice` accepts this receiver");
}

#[test]
fn shared_and_exclusive_receiver_selectors_dispatch_through_a_mutable_view() {
    let p = Project::new(&[(
        "main.lang",
        r#"
        import /fmt/raw as out;
        interface<T> fn get(n: &T) -> i64 = .get;
        interface<T> fn add(n: &mut T) -> void = .add;
        interface Counter = get + add;
        impl get(n: &i64) -> i64 { *n }
        impl add(n: &mut i64) -> void { *n += 1; }
        fn show(v: &dyn get) -> void { out::write_i64(v.get()); }
        fn main() -> void {
            let @n: i64 = 5;
            n.add();
            show(&n);
            {
                let view: &mut dyn Counter = &mut n;
                view.add();
                out::write_i64(view.get());
            }
            out::write_i64(n);
        }
    "#,
    )]);
    assert_eq!(p.success(&["run"]), b"677");
}

#[test]
fn qualified_types_constructors_patterns_generics_and_entry_main() {
    let p = Project::new(&[
        (
            "main.lang",
            "import /fmt/raw as out;
            import ./lib/api as api;
            fn main() -> void {
                let p: api::model::Pair<i64> = api::model::Pair::<i64> { x: 37 };
                let api::model::Pair { x: n } = p;
                let v = api::model::Event::Value(n);
                match (v) { api::model::Event::Value(x) => out::write_i64(api::read(x)),
                            api::model::Event::End => abort(), }
            }",
        ),
        (
            "lib/api.lang",
            "export import ./model as model;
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
    p.write("main.lang", "import ./lib/api; fn other() -> void {}");
    p.rejected_at("main.lang", "main");
}

#[test]
fn reexports_deduplicate_by_origin_and_only_used_names_need_disambiguation() {
    let p = Project::new(&[
        (
            "main.lang",
            "import /fmt/raw as out; import ./left; import ./nested/right; fn main() -> void { out::write_i64(shared_value()); }",
        ),
        (
            "left.lang",
            "export import ./common; export fn collide() -> void {}",
        ),
        (
            "nested/right.lang",
            "export import ../common; export fn collide() -> void {}",
        ),
        ("common.lang", "export fn shared_value() -> i64 { 8 }"),
    ]);
    assert_eq!(p.success(&["run"]), b"8");
    let (outcome, sources) = p.invoke(&["check"]);
    assert_eq!(outcome.code, EXIT_SUCCESS);
    assert_eq!(
        sources
            .iter_files()
            .filter(|(_, f)| f.name().ends_with("/common.lang"))
            .count(),
        1
    );
    p.write(
        "main.lang",
        "import ./left; import ./nested/right; fn main() -> void { collide(); }",
    );
    p.rejected_at("main.lang", "ambiguous name `collide`");
    let (outcome, sources) = p.invoke(&["check"]);
    let labels = &outcome.diagnostics[0].related;
    assert_eq!(labels.len(), 2);
    assert_ne!(labels[0].span.file, labels[1].span.file);
    assert!(outcome.render(&sources).contains("left.lang"));
    p.write(
        "main.lang",
        "import /fmt/raw as out;
        import ./left; import ./nested/right; fn main() -> void {
        let collide = |n: i64| n + 1; out::write_i64(collide(8)); }",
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
        ("facade.lang", "import ./lib;"),
    ]);
    for (imports, call, message) in [
        ("import ./lib;", "hidden()", "hidden"),
        ("import ./lib;", "lib::visible()", "lib"),
        ("import ./lib as m;", "visible()", "visible"),
        ("import ./lib as m;", "m::hidden()", "does not export"),
        ("import ./lib as m;", "m::abort()", "does not export"),
        ("import ./facade;", "visible()", "visible"),
    ] {
        p.write(
            "main.lang",
            &format!("{imports} fn main() -> void {{ {call}; }}"),
        );
        p.rejected_at("main.lang", message);
    }
    p.write("main.lang", "import ./lib; fn main() -> void {}");
    for source in ["fn spawn() -> void {}", "struct Atomic {}"] {
        p.write("lib.lang", source);
        p.rejected_at("lib.lang", "reserved by the prelude");
    }
    p.write("lib.lang", "import ./other as Atomic;");
    p.rejected_at("lib.lang", "reserved by the prelude");
}

#[test]
fn private_fields_keep_their_declaring_module_through_a_reexport() {
    let p = Project::new(&[
        ("facade.lang", "export import ./model;"),
        (
            "model.lang",
            "export struct Ticket { public_id: i64; private secret: i64; }
             export fn ticket() -> Ticket { Ticket { public_id: 8, secret: 34 } }
             export fn value(@t: Ticket) -> i64 {
                 t.secret += 1;
                 let Ticket { public_id: id, secret: n } = t;
                 id + n
             }",
        ),
        (
            "main.lang",
            "import /fmt/raw as out;
             import ./facade as api;
             fn main() -> void { let t = api::ticket(); out::write_i64(t.public_id); out::write_i64(api::value(t)); }",
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"843");
    for body in [
        "let @t = api::ticket(); t.secret = 0;",
        "let t = api::ticket(); let r = &t.secret;",
        "let t = api::Ticket { public_id: 8, secret: 34 };",
        "let api::Ticket { public_id: id, secret: n } = api::ticket();",
    ] {
        p.write(
            "main.lang",
            &format!("import ./facade as api; fn main() -> void {{ {body} }}"),
        );
        p.rejected_at("main.lang", "field");
    }
}

#[test]
fn qualified_paths_report_both_alias_and_type_candidates() {
    let p = Project::new(&[
        ("main.lang", ""),
        ("model.lang", "export enum E { F(i64) }"),
        ("lib.lang", "export fn F(x: i64) -> i64 { 100 + x }"),
    ]);
    for declaration in ["enum E { F(i64) }", "import ./model;"] {
        p.write(
            "main.lang",
            &format!(
                "import ./lib as E; {declaration}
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
    let p = Project::new(&[("main.lang", "import ./missing;")]);
    let dir = p.0.path().join("line\nbreak\u{1b}");
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.lang");
    for import in ["missing", "main"] {
        fs::write(&entry, format!("import ./{import};")).unwrap();
        let mut sources = SourceMap::new();
        let args = ["check".into(), entry.to_string_lossy().into_owned()];
        let outcome = SomeLangDriver::new(&mut sources, args).run();
        assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
        let message = &outcome.diagnostics[0].message;
        assert!(message.contains("line\\nbreak\\u{1b}"), "{message:?}");
    }
}

#[test]
fn dependency_errors_and_aborts_keep_their_file_ids() {
    let p = Project::new(&[
        ("main.lang", "import ./lib; fn main() -> void { do_it(); }"),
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
    p.write("lib.lang", "import ./missing;");
    p.rejected_at("lib.lang", "cannot resolve import");
    p.write("lib.lang", "import ./main;");
    p.rejected_at("lib.lang", "import cycle");
}

#[test]
fn capability_analysis_follows_loans_across_module_boundaries() {
    let p = Project::new(&[
        (
            "main.lang",
            "import ./client; fn main() -> void { client(); }",
        ),
        (
            "client.lang",
            "import ./borrow; export fn client() -> void {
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
fn bare_paths_never_load_files_next_to_the_importer() {
    let p = Project::new(&[
        ("lib.lang", "export fn value() -> i64 { 7 }"),
        ("nested/lib.lang", "export fn value() -> i64 { 8 }"),
    ]);
    for (path, expected) in [("lib", b"7"), ("nested/lib", b"8")] {
        for prefix in ["import", "export import"] {
            p.write(
                "main.lang",
                &format!(
                    "import /fmt/raw as out; {prefix} {path} as local; fn main() -> void {{ out::write_i64(local::value()); }}"
                ),
            );
            p.rejected_at(
                "main.lang",
                &format!("no package exports this module. Use './{path}'"),
            );
        }
        p.write(
            "main.lang",
            &format!(
                "import /fmt/raw as out; import ./{path} as local; fn main() -> void {{ out::write_i64(local::value()); }}"
            ),
        );
        assert_eq!(p.success(&["run"]), expected);
    }
}

#[test]
fn bundled_sdk_imports_require_an_exact_export() {
    let p = Project::new(&[("main.lang", "import /fmt/fmt; fn main() -> void {}")]);
    p.rejected_at("main.lang", "cannot resolve import '/fmt/fmt'");
}

#[test]
fn standard_root_and_in_memory_entry_resolve_from_their_own_directories() {
    let p = Project::new(&[
        (
            "main.lang",
            "import ./nested/lib; fn main() -> void { go(); }",
        ),
        (
            "nested/lib.lang",
            "import /std/output; export fn go() -> void { if (value() != 7) { abort(); } }",
        ),
        ("std/output.lang", "export fn value() -> i64 { 1 }"),
        (
            "sdk/some.toml",
            r#"manifest_version = 1
            [package]
            name = "std"
            kind = "stdlib"
            [some.exports]
            "/std/output" = "std/output.lang"
            "#,
        ),
        ("sdk/std/output.lang", "export fn value() -> i64 { 7 }"),
    ]);
    p.rejected_at("nested/lib.lang", "cannot resolve import");
    let sdk = p.0.path().join("sdk");
    p.success(&["--std-root", sdk.to_str().unwrap(), "run"]);
    let entry = p.0.path().join("unsaved.lang");
    compile_source(
        entry.to_str().unwrap(),
        "import ./std/output; import /iter; fn main() -> void { let _ = value(); }",
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let program =
        some_lang::compile_file(&mut sources, &p.0.path().join("main.lang"), Some(&sdk)).unwrap();
    assert_eq!(program.entry_main().unwrap().span.file, program.file);
    assert!(sources
        .iter_files()
        .any(|(_, f)| f.name().ends_with("/sdk/std/output.lang")));
}

#[test]
fn splitting_the_row_pipeline_preserves_its_output() {
    let original = include_str!("../examples/row_pipeline.lang");
    let p = Project::new(&[("main.lang", original)]);
    let expected = p.success(&["run"]);

    let (imports, body) = original.split_at(original.find("\nenum RowGroup").unwrap());
    let (library, main) = body.split_once("fn main()").unwrap();
    let (types, processing) = library.split_once("fn expect(").unwrap();
    let types = types
        .replace("\nstruct ", "\nexport struct ")
        .replace("\nenum ", "\nexport enum ");
    let mut processing = format!("import ./types;\nfn expect({processing}");
    for name in ["expect", "expect_contents", "run_pipeline"] {
        processing = processing.replace(&format!("fn {name}("), &format!("export fn {name}("));
    }
    p.write("types.lang", &types);
    p.write("processing.lang", &processing);
    p.write(
        "main.lang",
        &format!("{imports}\nimport ./processing;\nfn main(){main}"),
    );
    assert_eq!(p.success(&["run"]), expected);
}

#[test]
fn default_clone_preserves_values_and_allocates_distinct_owners() {
    let p = Project::new(&[(
        "main.lang",
        r#"
        import /fmt/raw as out;
        import /unwrap;
        fn duplicate_option<T: Clone>(value: &Option<T>) -> Option<T> { clone(value) }
        fn duplicate_result<T: Clone, E: Clone>(value: &Result<T, E>) -> Result<T, E> {
            clone(value)
        }

        fn main() -> void {
            let original: Array<Box<i64>> = [boxed(7)];
            let @copy = original.clone();
            *copy[0] = 9;
            out::write_i64(*original[0]);
            out::write_i64(*copy[0]);

            let some: Option<Box<i64>> = Option::Some(boxed(3));
            out::write_i64(*duplicate_option(&some).unwrap());
            let result: Result<i64, Box<i64>> = Result::Err(boxed(5));
            out::write_i64(*duplicate_result(&result).unwrap_err());
            let plain = Option::Some(8);
            out::write_i64(plain.clone().unwrap());
        }
    "#,
    )]);
    p.success(&["check"]);
    assert_eq!(p.success(&["run"]), b"79358");
}

#[test]
fn a_negative_clone_constraint_observes_default_implementations() {
    let p = Project::new(&[(
        "main.lang",
        r#"
        fn unique<T: !Clone>(x: &T) -> void {}
        fn main() -> void { let scalar = 8; unique(&scalar); }
    "#,
    )]);
    p.rejected_at("main.lang", "negative bound");
}

#[test]
fn a_local_clone_can_use_the_qualified_library_operation() {
    let p = Project::new(&[(
        "main.lang",
        "import /fmt/raw as out;
         import /clone as copying;
         fn clone(value: &i64) -> i64 { copying::clone(value) + 1 }
         fn main() -> void { let x = 5; out::write_i64(clone(&x)); out::write_i64(x.clone()); }",
    )]);
    assert_eq!(p.success(&["run"]), b"65");
}

#[test]
fn selector_overloads_preserve_visibility_and_reject_ambiguous_value_paths() {
    let p = Project::new(&[
        (
            "ops.lang",
            "
            export fn get(a: i64) -> i64 = .get { a }
            fn get(b: bool) -> i64 = .get { 2 }
        ",
        ),
        (
            "main.lang",
            "
            import ./ops as ops;
            import /fmt/raw as out;
            fn main() -> void { let n = 1; out::write_i64(n.ops::get()); }
        ",
        ),
    ]);
    assert_eq!(p.success(&["run"]), b"1");
    p.write(
        "main.lang",
        "import ./ops as ops; fn main() -> void { let _ = true.ops::get(); }",
    );
    p.rejected_at("main.lang", "no selector `get` accepts this receiver");
    p.write(
        "main.lang",
        "
        fn get(a: i64) -> i64 = .get { a }
        fn get(b: bool) -> i64 = .get { 2 }
        fn main() -> void { let _ = get(1); }
    ",
    );
    p.rejected_at("main.lang", "ambiguous function `get`");
    p.write(
        "main.lang",
        "
        fn get(a: i64) -> i64 = .get { a }
        fn get(b: &i64) -> i64 = .get { *b }
        fn main() -> void {}
    ",
    );
    p.rejected_at("main.lang", "overlapping receiver selector");
    p.write(
        "main.lang",
        "
        fn get(a: i64) -> i64 = .get { a }
        fn get(b: bool) -> i64 { 2 }
        fn main() -> void {}
    ",
    );
    p.rejected_at("main.lang", "duplicate value name");
}
