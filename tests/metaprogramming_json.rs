//! The compiler has no JSON-specific hooks. Two derive functions run against
//! the same rewritten declaration and generate ordinary interface impls.
#[path = "support/native.rs"]
mod native;

use some_lang::{analysis::AnalysisLimits, check_main, compile_file, source::SourceMap};
use std::path::Path;

#[test]
fn independent_json_derives_round_trip_a_generic_record_and_tagged_enum() {
    let (sources, checked) = compile("main.lang");
    let expanded = sources.text(checked.program.file).unwrap();
    assert_eq!(expanded.matches("export struct WireUser").count(), 1);
    let methods: Vec<_> = expanded
        .lines()
        .filter(|line| line.starts_with("impl<T: Copy + "))
        .collect();
    assert_eq!(methods.len(), 2);
    // Each transformation introduces its own hygienic module alias.
    assert!(methods[0].contains("::encode>") && methods[0].contains("::encode(v: &WireUser<T>"));
    assert!(methods[1].contains("::decode>") && methods[1].contains("::decode(c: &mut "));
    native::expect(
        &checked,
        &[false, true],
        0,
        br#"{"id":42,"state":{"Failed":-17}}
{"id":0,"state":{"Ready":null}}
{"id":9223372036854775807,"state":{"Failed":-9223372036854775808}}
"#,
    );
}

fn compile(name: &str) -> (SourceMap, some_lang::driver::CheckedProgram) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/meta_json")
        .join(name);
    let mut sources = SourceMap::new();
    let checked = compile_file(&mut sources, &path, None)
        .and_then(|program| check_main(program, &AnalysisLimits::default()))
        .unwrap_or_else(|errors| {
            panic!(
                "{}",
                errors
                    .iter()
                    .map(|e| e.render_plain(&sources))
                    .collect::<String>()
            )
        });
    (sources, checked)
}

fn fixture(name: &str, expected: &[u8]) {
    let (_, checked) = compile(name);
    native::expect(&checked, &[false, true], 0, expected);
}

#[test]
fn records_accept_arbitrary_order_and_validate_ignored_data_and_enum_payloads() {
    fixture(
        "records.lang",
        r#"{"recordId":18446744073709551615,"event":{"xy":[-9,"雪"]},"items":["a\n\u0000",null,"😀"],"enabled":null}
{"recordId":2,"event":{"Idle":null},"items":[],"enabled":true}
{"recordId":2,"event":{"Idle":null},"items":[],"enabled":null}
"#.as_bytes(),
    );
}

#[test]
fn custom_codecs_strict_and_empty_records() {
    fixture("strict.lang", br#"{"a\"b\\c":65535}{}"#);
}

#[test]
fn scalar_ranges_and_json_string_escapes() {
    fixture(
        "scalars.lang",
        r#"[0,127,255]"\"\\/\b\f\n\r\t\u001fé€😀""#.as_bytes(),
    );
}

#[test]
fn round_floats_to_the_target_precision_and_reject_overflow() {
    fixture(
        "numbers.lang",
        b"[-0.0,0.1,1.5,1e-7,2.2250738585072014e-308,5e-324,1.7976931348623157e308,0.0]",
    );
    fixture(
        "rounding.lang",
        b"[1e-45,3.4028235e38,16777216.0,16777220.0,1.0,1.0000001]",
    );
}

#[test]
fn invalid_rename_rules_fail_at_expansion() {
    for (from, to, expected) in [
        ("absent", "x", "unknown field or variant"),
        ("id", "name", "duplicate JSON name"),
    ] {
        let source = format!(
            r#"
                import /json as j;
                @(|f| j::derive_with(f, &[j::Rule::Rename("{from}", "{to}")]))
                struct Row {{ id: i64; name: bool; }}
                fn main() -> void {{}}
            "#
        );
        let diagnostics = some_lang::driver::compile_source("invalid.lang", &source).unwrap_err();
        assert!(
            diagnostics.iter().any(|d| d.message.contains(expected)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn cursor_bounds_nesting_and_commits_only_successful_reads() {
    fixture("cursor.lang", b"");
}

#[test]
fn encode_a_borrowed_view_and_read_both_strings_after_try() {
    fixture("borrowed.lang", br#"{"name":"Alice"}Alice"#);
}
