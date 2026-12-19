use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_file, compile_source, execute_checked, CheckedProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;
use std::path::Path;

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

fn assert_output(checked: &CheckedProgram, expected: &[u8]) {
    let outcome = execute_checked(checked, ExecutionLimits::unlimited());
    match outcome {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("unexpected MIR outcome: {other:?}"),
    }
    #[cfg(feature = "native")]
    for optimize in [false, true] {
        let output = native::run(checked, optimize).unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected);
    }
}

fn library_program(path: &Path) -> CheckedProgram {
    let mut sources = SourceMap::new();
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let render = |errors: Vec<some_lang::diagnostic::Diagnostic>, sources: &SourceMap| {
        errors
            .iter()
            .map(|e| e.render_plain(sources))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let program = compile_file(&mut sources, path, Some(&std_root))
        .unwrap_or_else(|errors| panic!("{}", render(errors, &sources)));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|errors| panic!("{}", render(errors, &sources)))
}

fn format_program(source: &str) -> CheckedProgram {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("main.lang");
    std::fs::write(&path, source).unwrap();
    library_program(&path)
}

#[test]
fn format_covers_integer_limits_and_unit() {
    let mut source = String::from("import /fmt as fmt; fn main() -> void {");
    let mut expected = String::new();
    for (ty, lo, hi) in [
        ("i8", "-128", "127"),
        ("i16", "-32768", "32767"),
        ("i32", "-2147483648", "2147483647"),
        ("i64", "-9223372036854775808", "9223372036854775807"),
        ("u8", "0", "255"),
        ("u16", "0", "65535"),
        ("u32", "0", "4294967295"),
        ("u64", "0", "18446744073709551615"),
        ("usize", "0", "18446744073709551615"),
    ] {
        source.push_str(&format!(
            r#"{{ let a: {ty} = {lo}; let b: {ty} = {hi}; @(fmt::println) {{ "{{}} {{}}", a, b }}; }}"#
        ));
        expected.push_str(&format!("{lo} {hi}\n"));
    }
    source.push_str("@(fmt::println) { () }; }");
    expected.push_str("()\n");
    assert_output(&format_program(&source), expected.as_bytes());
}

const FLOAT_FORMATTERS: &str = r#"
    import /fmt as fmt;
    fn show_f32(bits: u32) -> void {
        let v: f32 = bit_cast(bits);
        @(fmt::println) { v };
    }
    fn show_f64(bits: u64) -> void {
        let v: f64 = bit_cast(bits);
        @(fmt::println) { v };
    }
"#;

#[test]
fn format_floats_at_their_source_precision() {
    let mut source = format!("{FLOAT_FORMATTERS} fn main() -> void {{");
    let mut expected = String::new();
    for (ty, bits, decimal) in [
        ("f32", 0x3dcccccd, "0.1"),
        ("f32", 0, "0.0"),
        ("f32", 0x80000000, "-0.0"),
        ("f32", 1, "1e-45"),
        ("f32", 0x00800000, "1.1754944e-38"),
        ("f32", 0x7f7fffff, "3.4028235e38"),
        ("f32", 0x7f800000, "inf"),
        ("f32", 0xff800000, "-inf"),
        ("f32", 0xff800123, "NaN"),
        ("f64", 0x3fb999999999999a, "0.1"),
        ("f64", 0, "0.0"),
        ("f64", 0x8000000000000000, "-0.0"),
        ("f64", 1, "5e-324"),
        ("f64", 0x0010000000000000, "2.2250738585072014e-308"),
        ("f64", 0x7fefffffffffffff, "1.7976931348623157e308"),
        ("f64", 0x7ff0000000000000, "inf"),
        ("f64", 0xfff0000000000000, "-inf"),
        ("f64", 0x7ff8000000000001, "NaN"),
        ("f64", 1e-6_f64.to_bits(), "1e-6"),
        ("f64", 1e-5_f64.to_bits(), "0.00001"),
        ("f64", 1e15_f64.to_bits(), "1000000000000000.0"),
        ("f64", 1e16_f64.to_bits(), "1e16"),
        ("f64", 0x4340000000000001, "9007199254740994.0"),
    ] {
        source.push_str(&format!("show_{ty}(0x{bits:x});\n"));
        expected.push_str(decimal);
        expected.push('\n');
    }
    source.push('}');
    assert_output(&format_program(&source), expected.as_bytes());
}

#[cfg(feature = "native")]
#[test]
fn float_output_round_trips_with_the_shortest_precision_across_all_exponents() {
    let source = format!(
        "{FLOAT_FORMATTERS} {}",
        r#"
        fn main() -> void {
            let @e: u64 = 0;
            let @seed: u64 = 1;
            while (e < 2047) {
                seed = seed * 48271 % 2147483647;
                let high = seed << 31;
                seed = seed * 48271 % 2147483647;
                let sample = high | seed;
                let d = e << 52;
                show_f64(d);
                show_f64(d + 1);
                show_f64(d | 0xfffffffffffff);
                show_f64(d | (sample & 0xfffffffffffff) | 0x8000000000000000);
                if (e < 255) {
                    let f = (e as u32) << 23;
                    show_f32(f);
                    show_f32(f + 1);
                    show_f32(f | 0x7fffff);
                    show_f32(f | ((sample & 0x7fffff) as u32) | 0x80000000);
                }
                e += 1;
            }
        }
    "#
    );
    let output = native::run(&format_program(&source), true).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = std::str::from_utf8(&output.stdout).unwrap();
    let mut lines = output.lines();
    // Ignore decimal-point placement and trailing zeros forced by fixed notation.
    let precision = |decimal: &str| {
        let significand = decimal.split('e').next().unwrap().replace(['-', '.'], "");
        significand.trim_matches('0').len()
    };
    let mut seed = 1u64;
    for e in 0..2047u64 {
        seed = seed * 48271 % 2147483647;
        let high = seed << 31;
        seed = seed * 48271 % 2147483647;
        let sample = high | seed;
        let d = e << 52;
        for bits in [
            d,
            d + 1,
            d | 0xfffffffffffff,
            d | (sample & 0xfffffffffffff) | (1 << 63),
        ] {
            let line = lines.next().unwrap();
            assert_eq!(
                line.parse::<f64>().unwrap().to_bits(),
                bits,
                "f64 {bits:x}: {line}"
            );
            assert_eq!(
                precision(line),
                precision(&format!("{:e}", f64::from_bits(bits))),
                "f64 {bits:x}: {line}"
            );
        }
        if e < 255 {
            let f = (e as u32) << 23;
            for bits in [
                f,
                f + 1,
                f | 0x7fffff,
                f | (sample as u32 & 0x7fffff) | (1 << 31),
            ] {
                let line = lines.next().unwrap();
                assert_eq!(
                    line.parse::<f32>().unwrap().to_bits(),
                    bits,
                    "f32 {bits:x}: {line}"
                );
                assert_eq!(
                    precision(line),
                    precision(&format!("{:e}", f32::from_bits(bits))),
                    "f32 {bits:x}: {line}"
                );
            }
        }
    }
    assert_eq!(lines.next(), None);
}

#[test]
fn bit_cast_preserves_numeric_representations_in_both_directions() {
    let source = r#"
        import /fmt/raw as out;
        fn round32(bits: u32) -> u32 {
            let f: f32 = bit_cast(bits);
            bit_cast(f)
        }
        fn round64(bits: u64) -> u64 {
            let f: f64 = bit_cast(bits);
            bit_cast(f)
        }
        fn main() -> void {
            let neg: i32 = -1;
            let u: u32 = bit_cast(neg);
            let i: i32 = bit_cast(u);
            if (i != neg || u != 0xffffffff) { abort(); }
            if (round32(0x80000000) != 0x80000000 || round32(0x7f801234) != 0x7f801234) { abort(); }
            if (round64(0x8000000000000000) != 0x8000000000000000) { abort(); }
            if (round64(0xfff8000000001234) != 0xfff8000000001234) { abort(); }
            out::write_bytes("ok");
        }
    "#;
    let compiled = compile_source("bit_cast.lang", source).unwrap();
    assert_output(
        &check_main(compiled, &AnalysisLimits::default()).unwrap(),
        b"ok",
    );
}

#[test]
fn bit_cast_rejects_mismatched_widths_and_non_numeric_types() {
    for expr in [
        "bit_cast::<u32, f64>(1)",
        "bit_cast::<f32, f64>(1.0)",
        "bit_cast::<bool, u8>(true)",
        "bit_cast::<u8, bool>(1)",
        "bit_cast::<&u64, u64>(&n)",
        "bit_cast::<u64, &u64>(n)",
        "bit_cast::<(u32, u32), u64>((1, 2))",
        "bit_cast::<u64, [u8; 8]>(n)",
    ] {
        let source = format!("fn main()->void {{ let n: u64 = 1; let x = {expr}; }}");
        let errors = compile_source("invalid_cast.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains("same width")),
            "{expr}: {errors:?}"
        );
    }
}

#[test]
fn println_formats_a_type_implemented_by_an_importer() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/println.lang");
    assert_output(&library_program(&path), b"count=3, point=(10, 20)\nready\n");
}

#[test]
fn println_escapes_braces_and_formats_borrowed_text_and_a_boolean() {
    let program = format_program(
        r#"
        import /fmt as fmt;
        fn main() -> void {
            let text = "ok";
            let yes = true;
            let args: [&dyn fmt::Format; 2] = [&text, &yes];
            @(fmt::println) { "{{{}}} {} {}", args[0], args[1], &yes };
        }
        "#,
    );
    assert_output(&program, b"{ok} true true\n");
}

#[test]
fn a_single_expression_prints_its_value_without_parsing_runtime_text() {
    let program = format_program(
        r#"
        import /fmt as f;
        import /io as io;
        import /unwrap;
        fn main() -> void {
            let @out = f::formatter(io::stdout());
            let text = "raw {} {{ }";
            @(f::write_fmt) { &mut out, (text) }.unwrap();
            @(f::println) { 20 + 22 };
            @(f::println) { text };
        }
        "#,
    );
    assert_output(&program, b"raw {} {{ }42\nraw {} {{ }\n");
}

#[test]
fn format_evaluates_the_destination_and_arguments_once_before_writing() {
    let program = format_program(
        r###"
        import /fmt/raw as out;
        import /fmt as __fmt_0;
        import /io as io;
        import /unwrap;

        fn select(out: &mut __fmt_0::Formatter, n: &mut i64) -> &mut __fmt_0::Formatter {
            *n += 1;
            move out
        }
        fn step(n: &mut i64, amount: i64) -> i64 {
            out::write_bytes("+");
            *n += amount;
            *n
        }
        fn main() -> void {
            let @n = 0;
            let @out = __fmt_0::formatter(io::stdout());
            let __out_1 = "ok";
            @(__fmt_0::write_fmt) {
                select(&mut out, &mut n),
                r##"{{{}"#{}}}\n"##, step(&mut n, 1), step(&mut n, 3),
            }.unwrap();
            @(__fmt_0::println) { "\"{}\"\t{}\\{}\0", __out_1, n + 1, true };
        }
        "###,
    );
    assert_output(&program, b"++{2\"#5}\\n\"ok\"\t6\\true\0\n");
}

#[test]
fn format_rejects_bad_literals_and_counts_at_the_offending_source() {
    for (call, message, offending) in [
        (r#"@(f::println) { "{" }"#, "expected '{}' or '{{'", "{"),
        (r#"@(f::println) { "{}" }"#, "expected 1, got 0", "{}"),
        (r#"@(f::eprintln) { "bad }" }"#, "unmatched '}'", "}"),
        (
            r#"@(f::write_fmt) { &mut out, "{x}" }"#,
            "expected '{}' or '{{'",
            "{",
        ),
        (
            r##"@(f::println) { r#"π {{}} {} {}"#, n }"##,
            "expected 2, got 1",
            "{}",
        ),
        (
            r#"@(f::eprintln) { "{{}}", n + 1 }"#,
            "expected 0, got 1",
            "n + 1",
        ),
        (
            r#"@(f::write_fmt) { &mut out, pattern, n }"#,
            "expected a format string literal",
            "pattern",
        ),
    ] {
        let source = format!(
            r#"import /fmt as f;
               import /io as io;
               fn main() -> void {{
                   let @out = f::formatter(io::stdout());
                   let pattern = "{{}}";
                   let n = 1;
                   {call};
               }}"#
        );
        let errors = compile_source("invalid.lang", &source).unwrap_err();
        let error = &errors[0];
        assert!(error.message.contains(message), "{call}: {errors:?}");
        let span = error.primary;
        assert_eq!(
            &source[span.start as usize..span.end as usize],
            offending,
            "{call}"
        );
        if offending == "{}" {
            assert_eq!(span.start as usize, source.rfind(offending).unwrap());
        }
    }
}

const PEEKABLE: &str = r#"
    interface<I -> V> fn peek_value(i: &I) -> V = .peek_value;
    impl peek_value<i64>(i: &bool) { if (*i) { 12 } else { 0 } }
    impl peek_value<bool>(i: &i64) { *i != 0 }
    struct Peekable<I: peek_value<Item = _>> { inner: I; cached: Item; }
    enum Entry<I: peek_value<Item = _>> { Stored(I, Item), Empty }
    fn peek<I: peek_value<Item = _>>(p: &Peekable<I>) -> &Item { &(*p).cached }
    fn stash<I: peek_value<Item = _>>(i: I) -> Entry<I> {
        let cached = i.peek_value();
        Entry::Stored(move i, move cached)
    }
"#;

#[test]
fn hidden_types_determine_struct_fields_enum_payloads_and_borrowed_results() {
    let source = format!(
        r#"import /fmt/raw as out;
        {PEEKABLE}
        fn main() -> void {{
            let flag = true;
            let n: i64 = 9;
            let a = Peekable {{ inner: flag, cached: flag.peek_value() }};
            let b: Peekable<i64> = Peekable {{ inner: n, cached: n.peek_value() }};
            out::write_i64(*peek(&a));
            if (*peek(&b)) {{ out::write_bytes("t"); }}
            match (stash(flag)) {{
                Entry::Stored(i, v) => out::write_i64(v),
                Entry::Empty => abort(),
            }}
        }}"#
    );
    let compiled = compile_source("peek.lang", &source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"12t12");
}

#[test]
fn borrowing_a_hidden_field_prevents_moving_its_owner() {
    let source = format!(
        r#"import /fmt/raw as out;
        {PEEKABLE}
        fn main() -> void {{
            let p = Peekable {{ inner: true, cached: 42 }};
            let cached = peek(&p);
            let moved = move p;
            out::write_i64(*cached);
        }}"#
    );
    let compiled = compile_source("loan.lang", &source).unwrap();
    let diagnostics = check_main(compiled, &AnalysisLimits::default()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|e| matches!(e.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn nested_nominal_bounds_use_source_arguments_before_expanding_the_layout() {
    let source = format!(
        r#"import /fmt/raw as out;
        {PEEKABLE}
        struct Envelope<I:peek_value<Value = _>> {{ payload: I; cached: Value; }}
        impl peek_value<i64>(p: &Peekable<bool>) {{ (*p).cached }}
        impl peek_value<Peekable<bool>>(p: &u8) {{ Peekable {{ inner: true, cached: 21 }} }}
        fn read(e: &Envelope<Peekable<bool>>) -> i64 {{ (*e).cached }}
        fn main() -> void {{
            let p = Peekable {{ inner: true, cached: 12 }};
            let e = Envelope {{ payload: p, cached: 12 }};
            out::write_i64(read(&e));
            let n:u8 = 1;
            let nested = Envelope {{ payload:n, cached:n.peek_value() }};
            out::write_i64(nested.cached.cached);
        }}"#
    );
    let compiled = compile_source("nested.lang", &source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"1221");
}

#[test]
fn structural_copy_follows_associated_types_in_nested_nominal_fields() {
    let declarations = r#"
        interface<T -> O> fn make(x: &T) -> O;
        interface<T> fn read(x: &T) -> i64;
        interface Worker = read + Sync;
        impl read(x: &i64) { *x }
        impl make<&dyn Worker>(x: &i64) { x }
        impl make<i64>(x: &bool) { 42 }
        impl make<Box<i64>>(x: &u8) { boxed(9) }
        struct Cached<T: make<Item = _>> { value: Item; }
        struct Nested<T: make<Item = _>> { inner: Cached<T>; }
        impl<T> !Sync for Cached<T>;
        fn transferable<T: Send>(x: &T) -> void {}
        fn send_view(x: &Nested<i64>) -> void { transferable(x); }
        fn twice<T: Copy>(x: &T) -> (T, T) { (*x, *x) }
        fn generic<T: make<Item = _: Copy>>(x: &Nested<T>) -> Nested<T> {
            let pair = twice(x);
            pair.1
        }
    "#;
    let source = format!(
        r#"import /fmt/raw as out;
        {declarations}
        fn main() -> void {{
            let cached = Cached::<bool> {{ value: 42 }};
            let nested = Nested::<bool> {{ inner: cached }};
            let result = generic(&nested);
            out::write_i64(result.inner.value);
        }}"#
    );
    let compiled = compile_source("associated_copy.lang", &source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"42");
    let bad = format!(
        r#"{declarations}
        fn main() -> void {{
            let cached = Cached::<u8> {{ value: boxed(9) }};
            let nested = Nested::<u8> {{ inner: move cached }};
            let pair = twice(&nested);
        }}"#
    );
    let diagnostics = compile_source("associated_copy.lang", &bad).unwrap_err();
    assert!(
        diagnostics.iter().any(|e| e.message.contains("Copy")),
        "{diagnostics:?}"
    );
}

#[test]
fn inferred_constructors_check_bounds_and_determine_unused_hidden_layouts() {
    let declarations = r#"
        interface<T -> O> fn size(x:&T)->O;
        impl size<i64>(x:&bool) { 1 }
        enum Saved<T:size<Item = _>> { Value(T), Other(Item), Empty }
        struct Holder<T:size<Item = _>> { value:T; }
    "#;
    let source = format!(
        r#"import /fmt/raw as out;
        {declarations}
        fn main()->void {{
            let v = Saved::Value(true);
            match(v) {{ Saved::Value(x)=>out::write_i64(size(&x)), Saved::Other(x)=>out::write_i64(x), Saved::Empty=>abort() }}
            let e = Saved::Empty::<bool>;
            match(e) {{ Saved::Empty=>out::write_bytes("e"), _=>abort() }}
        }}"#
    );
    let program = compile_source("enum_layout.lang", &source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"1e");
    for expr in [
        "Saved::Value(3)",
        "Saved::Empty::<i64>",
        "Holder { value: 3 }",
        "Holder::<bool, i64> { value: true }",
    ] {
        let source = format!("{declarations} fn main()->void {{ let v = {expr}; }}");
        let diagnostics = compile_source("bad_constructor.lang", &source).unwrap_err();
        assert!(
            diagnostics
                .iter()
                .any(|e| e.message.contains("no matching impl")
                    || e.message.contains("explicit type arguments")),
            "{expr}: {diagnostics:?}"
        );
    }
}

#[test]
fn borrowed_literal_infers_a_slice_receiver() {
    let source = r#"
        import /fmt/raw as out;
        interface<T> fn count(x: T) -> usize = .count;
        impl count(x: &[i64]) { len(x) }
        fn main() -> void {
            let xs = &[1, 2];
            out::write_i64(xs.count() as i64);
        }
    "#;
    let compiled = compile_source("slice.lang", source).unwrap();
    let checked = check_main(compiled, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"2");
}

#[test]
fn projected_callable_field_supplies_the_dynamic_argument_type() {
    let source = r#"
        import /fmt/raw as out;
        interface<T> fn measure(x:&T)->i64;
        impl measure(x:&i64){ *x }
        struct Hooks { read:fn(&dyn measure)->i64; }
        struct Service { hooks:Hooks; }
        fn read(x:&dyn measure)->i64 { measure(x) }
        fn main()->void {
            let svc=Service { hooks:Hooks {read:read} };
            let n=8;
            out::write_i64(svc.hooks.read(&n));
        }
    "#;
    let program = compile_source("field.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    assert_output(&checked, b"8");
}
