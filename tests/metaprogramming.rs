//! End-to-end expansion through the ordinary driver, including synthetic roots.
use some_lang::{
    driver::{CliOutcome, SomeLangDriver},
    source::SourceMap,
};
use std::fs;
use tempfile::TempDir;

struct Project(TempDir);
impl Project {
    fn new(main: &str) -> Self {
        let project = Self(tempfile::tempdir().unwrap());
        project.write("main", main);
        project
    }
    fn after_deletion(tail: &str) -> Self {
        // The tail starts on line 6 in the original and line 4 after expansion.
        Self::new(&format!(
            r#"import /meta as m;
@(|f| m::replace(m::text(""))) {{
    fn deleted() -> void {{
    }}
}}
{tail}"#
        ))
    }
    fn write(&self, module: &str, source: &str) {
        fs::write(self.0.path().join(format!("{module}.lang")), source).unwrap();
    }
    fn invoke(&self, command: &[&str], expected: i32) -> (CliOutcome, String) {
        let mut sources = SourceMap::new();
        let main = self.0.path().join("main.lang");
        let args = command
            .iter()
            .copied()
            .chain([main.to_str().unwrap()])
            .map(str::to_owned);
        let result = SomeLangDriver::new(&mut sources, args).run();
        let diagnostics = result.render(&sources);
        assert_eq!(result.code, expected, "{command:?}: {diagnostics}");
        (result, diagnostics)
    }
    fn run(&self) {
        self.invoke(&["run"], 0);
    }
    fn dump(&self) -> String {
        String::from_utf8(self.invoke(&["dump", "expanded"], 0).0.output).unwrap()
    }
    fn reject(&self, expected: &str) -> String {
        let err = self.invoke(&["check"], 1).1;
        assert!(err.contains(expected), "{err}");
        err
    }
}

const TRANSFORMS: &str = r#"
    import /meta as m;
    export fn identity(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::keep() }
    export fn delete(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::replace(m::text("")) }
    export fn plus(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::replace(m::text("1 + 2 // comment")) }
    export fn invalid(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::replace(m::text("$$$")) }
"#;

#[test]
fn emitted_strings_round_trip_delimiters_escapes_and_utf8() {
    let p = Project::new(
        r##"
        import /fmt/raw as out;
        import /meta as m;
        fn main() -> void {
            out::write_bytes(@(|f| {
                let @out = m::text("");
                m::emit_string(&mut out, "π水🌿\"#\\\t\r\n\0");
                m::replace(move out)
            }) {});
        }
        "##,
    );
    assert_eq!(
        p.invoke(&["run"], 0).0.output,
        "π水🌿\"#\\\t\r\n\0".as_bytes()
    );
}

#[test]
fn derive_helpers_separate_bounded_parameters_from_type_arguments() {
    let p = Project::new(
        r#"
        import /meta as m;
        @(|f| {
            let d = m::parse_type_decl(f)?;
            if (d.is_enum || len(&d.fields[..]) != 2 || !d.fields[0].is_private ||
                d.fields[1].is_private || len(&d.variants[..]) != 0) { abort(); }
            let @out = m::text("fn read");
            m::emit_generics(&mut out, &d, "Send");
            m::emit(&mut out, "(v: &");
            m::emit_type_path(&mut out, &d);
            m::emit(&mut out, ") -> &");
            m::emit(&mut out, &d.fields[0].ty);
            m::emit(&mut out, " { &(*v).");
            m::emit(&mut out, &d.fields[0].name);
            m::emit(&mut out, " }");
            m::append([move out])
        })
        struct Pair<T: Copy + Sync, U> { private data: Array<Box<T>>; other: U; }
        fn main() -> void {}
        "#,
    );
    let dump = p.dump();
    assert!(
        dump.contains("fn read<T: Copy + Sync + Send, U: Send>(v: &Pair<T, U>) -> &Array<Box<T>> { &(*v).data }"),
        "{dump}"
    );
}

#[test]
fn expressions_bind_as_one_operand_and_generated_code_sees_target_locals() {
    let p = Project::new(
        r##"
        import ./genlib as g;
        fn main() -> void {
            let @(g::identity) { @x }: @(g::identity) { i64 } = 2 * @(g::plus) { ☃ $ @ };
            x += 1;
            let y = @(g::identity) r#"x + 1"#;
            if (y != 8) { abort(); }
        }
    "##,
    );
    p.write("genlib", TRANSFORMS);
    assert!(!p.dump().contains("@("));
    p.run();
}

#[test]
fn stacked_transforms_accept_invalid_intermediates_and_keep_ordered_helpers() {
    let p = Project::new(
        r#"
        import ./genlib as g;
        @(g::delete) import ./absent;
        @(g::invalid) @(g::rewrite) @(g::extra)
        export struct Old { id: i64; }
        fn main() -> void {
            let u = User { id: 41 };
            if (other(&u) + get(&u) != 42) { abort(); }
        }
    "#,
    );
    p.write(
        "genlib",
        &format!(
            "{TRANSFORMS}{}",
            r#"
        export fn rewrite(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
            if (len(m::bytes(f)) != 3) { abort(); }
            Result::Ok(m::Expansion {
                primary: Option::Some(m::text("export struct User { private id: i64; }")),
                items: [m::text("fn get(u: &User) -> i64 { (*u).id }")]
            })
        }
        export fn extra(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
            if (m::bytes(f)[0] != 101) { abort(); }
            m::append([m::text("fn other(u: &User) -> i64 { 1 }")])
        }
    "#
        ),
    );
    let dump = p.dump();
    assert!(!dump.contains("absent") && !dump.contains("Old"));
    assert!(dump.find("fn get").unwrap() < dump.find("fn other").unwrap());
    p.run();
}

#[test]
fn derive_runs_independent_rules_in_order_for_each_input() {
    let p = Project::new(
        r#"
        import /meta as m;
        @(m::map_items(
            |f| m::append([m::text("struct A {}"), m::text("struct B {}")]),
            m::derive([
                |f| {
                    let d = m::parse_type_decl(f)?;
                    m::append([m::concat([m::text("struct Read"), move d.name, m::text(" {}")])])
                },
                |f| {
                    let d = m::parse_type_decl(f)?;
                    m::append([m::concat([m::text("struct Write"), move d.name, m::text(" {}")])])
                },
            ]),
        ))
        @(m::derive([]))
        struct Original {}
        fn main() -> void {}
        "#,
    );
    let dump = p.dump();
    let names: Vec<_> = dump
        .split("struct ")
        .skip(1)
        .map(|s| s.split_whitespace().next().unwrap())
        .collect();
    assert_eq!(
        names,
        ["Original", "A", "ReadA", "WriteA", "B", "ReadB", "WriteB"]
    );
}

#[test]
fn derive_accepts_a_composed_rule_alongside_a_named_function() {
    let p = Project::new(
        r#"
        import /meta as m;
        import ./rules as r;
        @(m::then_all(
            m::derive([
                m::map_items(
                    |f| m::append([m::text("struct Generated {}")]),
                    |item| m::replace(m::text("struct Mapped {}")),
                ),
                r::identity,
            ]),
            r::identity,
        ))
        struct Original {}
        fn main() -> void { let pair = (Original {}, Mapped {}); }
        "#,
    );
    p.write("rules", TRANSFORMS);
    p.invoke(&["run", "--meta-checks"], 0);
}

#[test]
fn derive_rejects_replacements_and_stops_at_the_first_error() {
    for (rule, reason) in [
        (
            r#"m::replace(m::text(""))"#,
            "derive requires each transformation to keep its input",
        ),
        (r#"Result::Err(m::error("rule failed"))"#, "rule failed"),
    ] {
        let p = Project::new(&format!(
            r#"
            import /meta as m;
            @(m::derive([|f| {rule}, |f| abort()]))
            struct Original {{}}
            fn main() -> void {{}}
            "#,
        ));
        p.reject(reason);
    }
}

#[test]
fn map_items_preserves_the_primary_and_visits_only_the_original_fragments() {
    let p = Project::new(
        r#"
        import /meta as m;
        @(m::map_items(|f| m::keep(), |f| abort()))
        @(m::map_items(
            |f| Result::Ok(m::Expansion {
                primary: Option::Some(m::text("struct Primary {}")),
                items: [
                    m::text("struct A {} struct B {}"),
                    m::text("struct Replace {}"),
                    m::text("enum Delete { Removed }"),
                ],
            }),
            |item| {
                let tree = m::parse_item(item)?;
                match (m::root(&tree).kind) {
                    m::Kind::File => m::append([m::text("struct C {}")]),
                    m::Kind::Struct => Result::Ok(m::Expansion {
                        primary: Option::Some(m::text("struct D {}")),
                        items: [m::text("struct E {}")],
                    }),
                    m::Kind::Enum => m::replace(m::text("")),
                    _ => abort(),
                }
            },
        ))
        struct Original {}
        fn main() -> void {}
        "#,
    );
    let dump = p.dump().split_whitespace().collect::<Vec<_>>().join(" ");
    let expected = concat!(
        "struct Primary {} fn main() -> void {} ",
        "struct A {} struct B {} struct C {} struct D {} struct E {}"
    );
    assert!(dump.ends_with(expected), "{dump}");
}

#[test]
fn then_all_joins_once_and_only_emits_the_second_result() {
    let p = Project::new(
        r#"
        import /meta as m;
        @(m::then_all(
            |f| m::append([m::text("struct A {} // comment"), m::text("struct B {}")]),
            |f| m::append([m::text("struct Extra {}")]),
        ))
        @(|f| {
            let tree = m::parse_item(f)?;
            let @decls = m::children(&tree, m::root(&tree));
            let @n = 0;
            for (decl in &mut decls) { n += 1; }
            if (n != 3) { abort(); }
            m::keep()
        })
        struct Original {}
        @(m::then_all(
            |f| Result::Ok(m::Expansion {
                primary: Option::Some(m::text("struct X {}")),
                items: [m::text("struct Y {}")],
            }),
            |f| {
                let tree = m::parse_item(f)?;
                match (m::root(&tree).kind) { m::Kind::File => {}, _ => abort(), }
                m::replace(m::text("fn main() -> void { let value = Extra {}; }"))
            },
        )) { invalid }
        "#,
    );
    let dump = p.dump();
    assert!(
        !dump.contains("struct X") && !dump.contains("struct Y"),
        "{dump}"
    );
    p.invoke(&["run", "--meta-checks"], 0);
}

#[test]
fn imports_are_visible_only_next_round_and_generated_generators_are_ordinary_modules() {
    let p = Project::new(
        r#"
        import ./api as api;
        @(api::g::identity) import ./late as late;
        @(api::g::identity) fn main() -> void {
            if (@(late::answer){ arbitrary } != 42) { abort(); }
        }
    "#,
    );
    p.write("genlib", TRANSFORMS);
    p.write("api", "export import ./genlib as g;");
    p.write("late",r#"
        import /meta as m;
        import ./genlib as g;
        @(g::identity) {
            export fn answer(f: &m::Fragment) -> Result<m::Expansion,m::Error> { m::replace(m::text("42")) }
        }
    "#);
    p.run();
    p.write(
        "main",
        r#"
        import ./genlib as g;
        @(g::identity) import ./late as late;
        fn main() -> void { let x = @(late::answer) { data }; }
    "#,
    );
    p.reject("late");
}

#[test]
fn transformation_calls_resolve_imports_in_the_defining_module() {
    let p = Project::new(
        r#"
        import /num as num;
        import /unwrap;
        import ./genlib as g;
        fn main() -> void { if (@(g::size){abc} != 3) { abort(); } }
        "#,
    );
    let rule = r#"
        import /meta as m;
        export fn size(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            let digits = num::format_radix(len(m::bytes(f)), 10).unwrap();
            let @out = m::text("");
            m::emit(&mut out, &digits[..]);
            m::replace(move out)
        }
    "#;
    p.write("genlib", rule);
    let error = p.reject("unknown module alias or enum `num`");
    assert!(
        error.contains("genlib.lang")
            && error.contains("while expanding")
            && error.contains("import the module under that alias"),
        "{error}"
    );
    p.write("genlib", &format!("import /num as num;{rule}"));
    let error = p.reject("no field or visible selector named `unwrap`");
    assert!(error.contains(".alias::unwrap("), "{error}");
    p.write(
        "genlib",
        &format!("import /num as num; import /unwrap;{rule}"),
    );
    p.run();
}

#[test]
fn inline_closures_and_nested_header_sites_use_synthetic_scope() {
    let p = Project::new(
        r#"
        import /meta as m;
        import ./genlib as g;
        fn main() -> void {
            let x = @({ let f: fn(&m::Fragment) -> Result<m::Expansion,m::Error> = @(g::identity){g::plus}; f }) { ... };
            let y = @(|f: &m::Fragment| m::replace(m::text("8"))) { input };
            if (x + y != 11) { abort(); }
        }
    "#,
    );
    p.write("genlib", TRANSFORMS);
    p.run();
    p.invoke(&["run", "--meta-checks", "--no-run-checks"], 0);
    assert_eq!(
        p.invoke(&["dump", "expanded", "--meta-checks"], 0).0.output,
        p.dump().as_bytes()
    );
    p.write(
        "main",
        r#"
        import ./genlib as g;
        fn main() -> void { let local = 9; let y = @({ let x = local; g::plus }) {}; }
    "#,
    );
    p.reject("local");
}

#[test]
fn expansion_checks_preserve_arithmetic_aborts_and_static_ownership_errors() {
    let p = Project::new(
        r#"
        import /meta as m;
        fn main() -> void {
            let x = @(|f| {
                let max: u8 = 255;
                let overflow = max + 1;
                m::keep()
            }) { 1 };
        }
    "#,
    );
    for command in [&["check"][..], &["check", "--meta-checks"]] {
        let error = p.invoke(command, 1).1;
        assert!(
            error.contains("transformation aborted") && error.contains("overflow"),
            "{error}"
        );
    }
    p.write(
        "main",
        r#"
        import /meta as m;
        fn main() -> void {
            let x = @(|f| {
                let a = [1];
                let b = move a;
                let bad = a[0];
                m::keep()
            }) { 1 };
        }
    "#,
    );
    for command in [&["check"][..], &["check", "--meta-checks"]] {
        let error = p.invoke(command, 1).1;
        assert!(error.contains("C005"), "{error}");
    }
}

#[test]
fn expansion_can_exceed_five_million_instructions_without_charging_main() {
    // The loop lowers to 16 MIR instructions per iteration.
    let p = Project::new(
        r#"
        import /meta as m;
        fn main() -> void {
            let x = @(|f| {
                let @i = 0;
                while (i < 320000) { i += 1; }
                if (i != 320000) { abort(); }
                m::replace(m::text("42"))
            }) {};
            if (x != 42) { abort(); }
        }
    "#,
    );
    p.run();
}

#[test]
fn expansion_supports_deeper_calls_and_still_bounds_recursion() {
    let p = Project::new("import ./genlib as g; @(g::deep) fn main() -> void {}");
    let helper = r#"
        import /meta as m;
        fn descend(n: i64) -> i64 {
            if (n == 0) { 0 } else { 1 + descend(n - 1) }
        }
        export fn deep(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            if (descend(600) != 600) { abort(); }
            m::keep()
        }
    "#;
    p.write("genlib", helper);
    p.invoke(&["check"], 0);
    p.write("genlib", &helper.replace("600", "5000"));
    let error = p.invoke(&["check"], 2).1;
    assert!(error.contains("activation limit reached"), "{error}");
}

#[test]
fn rejection_transformation_abort_and_generated_errors_point_to_invocation() {
    let p = Project::new(
        r#"
        import /meta as m;
        fn main() -> void { let x = @(|f: &m::Fragment| Result::Err(m::error("rejected input"))) { $ }; }
    "#,
    );
    p.reject("rejected input");
    p.write("genlib", TRANSFORMS);
    p.write(
        "main",
        "import ./genlib as g; fn main() -> void { let x = @(g::identity) { 1; 2 }; }",
    );
    p.reject("expected a complete Expr");
    p.write(
        "main",
        "import ./genlib as g; fn main() -> void { let x = @(g::invalid) { 0 }; }",
    );
    p.reject("expected a complete Expr");
    p.write(
        "main",
        r#"
        import /meta as m;
        fn main() -> void {
            let x = @(|f: &m::Fragment| m::replace(m::text("unknown_generated"))) {};
        }
    "#,
    );
    assert!(p.dump().contains("unknown_generated"));
    let err = p.reject("unknown_generated");
    assert!(
        err.contains("generated by @(") && err.contains("main.lang:4:"),
        "{err}"
    );
    p.write(
        "main",
        r#"
        import /meta as m;
        fn main() -> void { let x = @(|f: &m::Fragment| { abort(); m::keep() }) { 0 }; }
    "#,
    );
    p.reject("transformation aborted");
}

#[test]
fn whole_expression_errors_point_to_the_header_and_show_the_generated_operand() {
    let p = Project::after_deletion(
        r#"fn main() -> void {
    let x = @(|f| m::replace(m::text("true"))){} as i64;
}"#,
    );
    let error = p.reject("conversion operand");
    assert!(
        error.lines().nth(1).unwrap().ends_with("main.lang:7:15"),
        "{error}"
    );
    assert!(
        error.contains("generated by @(") && error.contains("let x = (true"),
        "{error}"
    );
}

#[test]
fn duplicate_declarations_report_both_original_lines() {
    let p = Project::after_deletion(
        "fn duplicate() -> void {}\nfn duplicate() -> void {}\nfn main() -> void {}",
    );
    let error = p.reject("duplicate value name");
    assert!(error.contains("main.lang:7:4"), "{error}");
    assert!(
        error.contains("main.lang:6:1: first declaration"),
        "{error}"
    );
}

#[test]
fn abort_traces_and_debug_info_follow_multiple_expansion_rounds() {
    let p = Project::after_deletion(
        r#"fn stop() -> void {
    abort();
}
@(|f| m::keep()) fn main() -> void {
    @(|f| m::replace(m::text("stop()"))){};
}"#,
    );
    let check_trace = |trace: &str| {
        assert!(trace.contains("main.lang:7:5"), "{trace}");
        assert!(trace.contains("main.lang:10:7"), "{trace}");
    };
    check_trace(&p.invoke(&["run"], 3).1);
    #[cfg(feature = "native")]
    {
        p.invoke(&["build", "-O0"], 0);
        let native = std::process::Command::new(p.0.path().join("main"))
            .output()
            .unwrap();
        assert_eq!(native.status.code(), Some(3));
        check_trace(&String::from_utf8(native.stderr).unwrap());

        p.invoke(&["build", "-g", "-O0", "--emit-llvm"], 0);
        let ir = fs::read_to_string(p.0.path().join("main.ll")).unwrap();
        assert!(ir.lines().any(
            |line| line.contains("!DISubprogram(name: \"main.lang::stop\"")
                && line.contains("line: 6,")
        ));
        assert!(ir.contains("!DILocation(line: 7, column: 5,"));
        assert!(ir.contains("!DILocation(line: 10, column: 7,"));
    }
}

#[test]
fn generated_code_cannot_escape_the_capability_checker() {
    let p = Project::new(
        r#"
        import ./genlib as g;
        @(g::identity) {
            fn main() -> void { let x = boxed(4); let y = move x; let z = *x; }
        }
    "#,
    );
    p.write("genlib", TRANSFORMS);
    p.reject("error[C005]");
}

#[test]
fn cycles_rejected_and_generated_items_cannot_resolve_previous_unfinished_declarations() {
    let p = Project::new(
        r#"
        import ./lib as lib;
        @(lib::identity) fn main() -> void {}
    "#,
    );
    p.write("lib", &format!("import ./main; {TRANSFORMS}"));
    p.reject("cyclic expansion dependency");
    p.write(
        "main",
        &format!("{TRANSFORMS} @(identity) fn main() -> void {{}}"),
    );
    p.reject("identity");
}

#[test]
fn unreachable_host_calls_are_allowed_and_reachable_ones_rejected() {
    let p = Project::new("import /meta as m; fn main() -> void {}");
    p.run();
    p.write(
        "main",
        r#"import /meta as m; fn main() -> void { let x = m::fresh("q"); }"#,
    );
    p.reject("only available during source expansion");
}

#[test]
fn expression_helpers_stay_at_module_scope_and_do_not_capture_generic_parameters() {
    let p = Project::new(
        r#"
        import /meta as m;
        fn read<T>(v: &T) -> i64 {
            @(|f| Result::Ok(m::Expansion {
                primary: Option::Some(m::text("helper(v)")),
                items: [m::text("fn helper(x: &T) -> i64 { 1 }")]
            })) {}
        }
        fn main() -> void {}
    "#,
    );
    p.reject("T");
}

#[test]
fn an_inner_header_can_generate_helpers_local_to_its_compilation_unit() {
    let p = Project::new(
        r#"
        import /meta as m;
        import ./builders as b;
        @(@(b::builder) { ... }) {}
        fn main() -> void { if (answer() != 42) { abort(); } }
    "#,
    );
    p.write(
        "builders",
        r##"
        import /meta as m;
        export fn builder(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
            Result::Ok(m::Expansion {
                primary: Option::Some(m::text("generated")),
                items: [m::text(r#"fn generated(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
                    m::replace(m::text("fn answer() -> i64 { 42 }"))
                }"#)]
            })
        }
    "##,
    );
    let dump = p.dump();
    assert!(
        dump.contains("fn answer") && !dump.contains("fn generated"),
        "{dump}"
    );
    p.run();
}

#[test]
fn build_time_outputs_are_isolated_reused_only_for_completed_modules_and_cleaned_up() {
    let p = Project::new(
        r#"
        import ./one as a;
        import ./two as b;
        import ./mac as g;
        @(g::tick) @(g::tick) fn main() -> void {}
    "#,
    );
    p.write("one", "export import ./common;");
    p.write("two", "export import ./common;");
    p.write("common", "import ./mac as g; @(g::tick) export struct X {}");
    p.write(
        "mac",
        r#"
        import /fmt/raw as out;
        import /meta as m;
        extern "C" fn tick_host() -> i64 no_park model { model_unknown::<i64>() }
        export fn tick(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
            if (unsafe { tick_host() } != 1) { abort(); }
            out::write_bytes("must not escape into the expansion result");
            m::keep()
        }
    "#,
    );
    let log = p.0.path().join("called");
    let shim = p.0.path().join("tick.c");
    fs::write(
        &shim,
        format!(
            r#"
        #include <stdio.h>
        int64_t tick_host(void) {{
            static int64_t count = 0;
            FILE *out = fopen("{}", "a");
            if (out == NULL) return -1;
            fputc('x', out);
            fclose(out);
            return ++count;
        }}
    "#,
            log.display()
        ),
    )
    .unwrap();
    let (outcome, _) = p.invoke(&["check", "--c-shim", shim.to_str().unwrap()], 0);
    assert!(outcome.output.is_empty());
    assert_eq!(fs::read(log).unwrap(), b"xxx");
}

#[test]
fn limits_bound_recursion_rounds_and_input_bytes_without_source_rejection() {
    let p = Project::new("import ./g as g; @(g::again) {}");
    p.write(
        "g",
        r#"
        import /meta as m;
        export fn again(f: &m::Fragment) -> Result<m::Expansion,m::Error> {
            m::replace(m::text("@(g::again){}"))
        }
    "#,
    );
    let error = p.invoke(&["check"], 2).1;
    assert!(error.contains("round limit"), "{error}");
    p.write("main", "import ./g0;");
    for i in 0..14 {
        p.write(
            &format!("g{i}"),
            &format!("import ./g{} as g; @(g::identity) {{}}", i + 1),
        );
    }
    let error = p.invoke(&["check"], 2).1;
    assert!(error.contains("compilation limit"), "{error}");
    p.write(
        "main",
        &format!("@(unused) {{{}}}", "a".repeat((1 << 20) + 1)),
    );
    let error = p.invoke(&["check"], 2).1;
    assert!(error.contains("input limit"), "{error}");
}

#[test]
fn crc_table_is_calculated_by_the_generator_and_checked_in_both_backends() {
    let main =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/metaprogramming/main.lang");
    let driver = env!("CARGO_BIN_EXE_some-lang");
    let output = std::process::Command::new(driver)
        .arg("run")
        .arg(&main)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"CRC32 OK\n");
    #[cfg(feature = "native")]
    {
        let dir = tempfile::tempdir().unwrap();
        let binary = dir.path().join("crc");
        let result = std::process::Command::new(driver)
            .arg("build")
            .arg(&main)
            .arg("-o")
            .arg(&binary)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let native = std::process::Command::new(binary).output().unwrap();
        assert!(native.status.success());
        assert_eq!(native.stdout, output.stdout);
    }
}

#[test]
fn synthetic_names_do_not_conflict_with_imports_or_leak_into_header_lookup() {
    let p = Project::new(
        r#"
        import ./genlib as __some_meta_1;
        import ./genlib;
        @(__some_meta_1::identity)
        @(main)
        export struct User {}
    "#,
    );
    p.write("genlib", &format!("{TRANSFORMS} export fn main(f: &m::Fragment) -> Result<m::Expansion,m::Error> {{ m::keep() }}"));
    assert!(p.dump().contains("export struct User"));
    p.write(
        "implicit",
        r#"
        import /meta as m;
        export fn __some_meta_1_make() -> void {}
        export struct __some_meta_1 {}
        export struct __meta {}
        export fn __make(f: &m::Fragment) -> Result<m::Expansion,m::Error> { m::keep() }
        export fn __invoke(f: &m::Fragment) -> Result<m::Expansion,m::Error> { m::keep() }
        export fn __f(f: &m::Fragment) -> Result<m::Expansion,m::Error> { m::keep() }
        "#,
    );
    p.write(
        "main",
        "import ./implicit; @(__invoke) @(@(__f) {__make}) fn main() -> void {}",
    );
    p.run();
    p.write("main", r#"@(|f| __meta::keep()) {}"#);
    p.reject("__meta");
    p.write("main", r#"@(|f| __some_meta_1::keep()) {}"#);
    p.reject("__some_meta_1");
}

#[test]
fn header_control_flow_cannot_commit_an_early_result_and_skip_the_call() {
    let p = Project::new(
        r#"
        import /meta as m;
        fn main() -> void {
            let x = @({ m::finish(m::replace(m::text("3"))); return; |f: &m::Fragment| m::keep() }) { bad };
        }
    "#,
    );
    p.reject("error[T");
    p.write(
        "main",
        r#"import /meta as m; @(|f| m::replace(m::fresh("a b"))) {}"#,
    );
    p.reject("fresh name prefix");
}

#[test]
fn syntax_diagnostics_trace_copied_text_and_blame_the_original_writer_in_a_stack() {
    let p =
        Project::new("import /meta as m;\nfn main() -> void { let x = @(|f| m::keep()) {0; 2}; }");
    let err = p.reject("expected a complete Expr");
    assert!(
        err.contains("--> ")
            && err
                .lines()
                .any(|s| s.contains("-->") && s.contains("main.lang:2:")),
        "{err}"
    );
    p.write(
        "main",
        r#"import /meta as m;
@(|f| m::replace(m::text("fn main() -> void { let y = no_name; }")))
@(|f| m::replace(m::slice(f, 0, len(m::bytes(f)))))
fn main() -> void {}"#,
    );
    let err = p.reject("no_name");
    assert!(
        err.lines()
            .any(|s| s.contains("-->") && s.contains("main.lang:2:")),
        "{err}"
    );
}
