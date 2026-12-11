//! The compiler has no JSON-specific hooks. Two derive functions run against
//! the same rewritten declaration and generate ordinary interface impls.
#[path = "support/native.rs"]
mod native;

use some_lang::{analysis::AnalysisLimits, check_main, compile_file, source::SourceMap};
use std::path::Path;

#[test]
fn independent_json_derives_round_trip_a_generic_record_and_tagged_enum() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/meta_json/main.lang");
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
    let expanded = sources.text(checked.program.file).unwrap();
    assert_eq!(expanded.matches("export struct WireUser").count(), 1);
    let encode = expanded
        .find("impl<T: Copy + json::encode> json::encode")
        .unwrap();
    let decode = expanded
        .find("impl<T: Copy + json::decode> json::decode")
        .unwrap();
    assert!(encode < decode);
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
