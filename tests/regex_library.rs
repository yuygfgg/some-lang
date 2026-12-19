//! Both entry points use the library parser. A literal generates a program
//! whose call graph needs only the matcher and the operation being tested.

#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::{compile_file, source::SourceMap};
use std::collections::BTreeSet;

#[test]
fn owned_patterns_borrowed_captures_and_replacements() {
    let checked = program::checked("runtime.lang", include_str!("fixtures/regex/runtime.lang"));
    native::expect(
        &checked,
        &[false, true],
        0,
        "lhs=猫\nrhs=３\na! a!\n[,,][,a,][,,]\n[][]-[]-[a][]\n".as_bytes(),
    );
}

#[test]
fn literal_emits_hygienic_constructors_and_skips_parsing_at_run_time() {
    let checked = program::checked("literal.lang", include_str!("fixtures/regex/literal.lang"));
    let program = &checked.program;
    let expanded = program.sources.text(program.file).unwrap();
    assert_eq!(expanded.matches("::precompiled(").count(), 5);
    for fragment in [
        "prefix: [(97, 0), (98, 0), (97, 1), (98, 2)]",
        "::Op::Assert(",
        "::Mode::Possessive",
        "::Name {",
    ] {
        assert!(
            expanded.contains(fragment),
            "missing {fragment} in {expanded}"
        );
    }
    let reached: BTreeSet<_> = checked
        .report
        .analysis
        .contexts
        .iter()
        .map(|(_, c)| c.key().body)
        .collect();
    let calls: Vec<_> = program
        .body_of
        .iter()
        .filter(|(_, body)| reached.contains(body))
        .filter_map(|(def, _)| program.def_name.get(def))
        .collect();
    assert!(calls.iter().any(|s| s.ends_with("vm.lang::run")));
    assert!(!calls.iter().any(|s| s.ends_with("parse.lang::compile")));
    native::expect(
        &checked,
        &[false, true],
        0,
        "汉字-23:汉字! 汉字 23/汉字\n".as_bytes(),
    );
}

#[test]
fn invalid_literal_points_to_the_original_source_after_multibyte_text() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("main.lang");
    std::fs::write(
        &path,
        r##"import /regex as re;
fn main() -> void { let p = @(re::literal) r#"你好(?P<名>[z-a])"#; }
"##,
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let errors = compile_file(&mut sources, &path, None).unwrap_err();
    let error = errors
        .iter()
        .find(|e| {
            e.message
                .contains("invalid regular expression at byte 15: bad character range")
        })
        .unwrap_or_else(|| panic!("{errors:?}"));
    assert_eq!(sources.span_text(error.primary), Some("z"));
}

#[test]
fn a_match_keeps_both_pattern_and_subject_borrowed() {
    let source = r#"
        import /fmt/raw as out;
        import /regex as re;
        import /unwrap;
        fn test() -> Result<void, re::Error> {
            let p = re::compile("a")?;
            let subject: Array<u8> = [97];
            match (p.re::search(&subject[..])?) {
                Option::Some(m) => {
                    if (m.pos == 0) { drop p; } else { drop subject; }
                    out::write_bytes(m.re::whole());
                },
                Option::None => {},
            }
            Result::Ok(())
        }
        fn main() -> void { test().unwrap(); }
    "#;
    let errors = program::capability_rejection("lenders.lang", source);
    let rejected: BTreeSet<_> = errors
        .iter()
        .filter(|error| error.code.code() == "C002")
        .map(|error| &source[error.primary.start as usize..error.primary.end as usize])
        .collect();
    assert_eq!(rejected, BTreeSet::from(["p", "subject"]));
}
