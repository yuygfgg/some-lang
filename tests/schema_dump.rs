//! Deterministic prepared-schema dump coverage.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::driver::{compile_mir_test_source, dump_schema, run_cli, EXIT_SUCCESS};
use some_lang::source::SourceMap;

const BORROW_PROGRAM: &str = "fn use_ref(r: &i64) -> i64 { *r }\n\
     fn main() -> void {\n\
         let @x: i64 = 1;\n\
         let r = &x;\n\
         let y: i64 = use_ref(r);\n\
         drop r;\n\
         drop y;\n\
         drop x;\n\
     }\n";

const ROLES_PROGRAM: &str = "struct Pair { a: i64; b: i64; }\n\
     fn main() -> void {\n\
         let @pair = Pair { a: 1, b: 2 };\n\
         let a = move pair.a;\n\
         let b = move pair.b;\n\
         let @values: [i64; 3] = [1, 2, 3];\n\
         let x = move values[0];\n\
         let y = move values[1];\n\
         let @m: Matrix<i64> = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
         let v = matrix_rows(&mut m);\n\
         let (left, right) = split_rows(move v, 1);\n\
         let @whole = recombine_rows(move left, move right);\n\
         drop whole;\n\
         drop m;\n\
         {\n\
             let @tmp: i64 = 3;\n\
             drop tmp;\n\
         }\n\
         drop a;\n\
         drop b;\n\
         drop x;\n\
         drop y;\n\
     }\n";

fn render_schema_of(name: &str, source: &str) -> String {
    let program = compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"));
    let mut text = String::new();
    dump_schema(&program, &mut text)
        .unwrap_or_else(|diagnostics| panic!("expected a schema dump, got {diagnostics:?}"));
    text
}

fn render_schema() -> String {
    render_schema_of("schema_dump.lang", BORROW_PROGRAM)
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-schema-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

#[test]
fn schema_dump_is_deterministic_and_contains_prepared_roles() {
    let first = render_schema();
    let second = render_schema();
    assert_eq!(first, second, "schema dump must be deterministic");

    assert!(first.starts_with("some-lang dump schema\n"));
    assert!(first.contains("# format: some-lang-dump-v1"));
    assert!(first.contains("body BodyId("));
    assert!(first.contains("def main"));
    assert!(first.contains("def use_ref"));
    assert!(first.contains("locals:"));
    assert!(first.contains("local-slots:"));
    assert!(first.contains("places:"));
    assert!(first.contains("footprints:"));
    assert!(first.contains("storage StorageRoleId("));
    assert!(first.contains("allocation AllocationRoleId("));
    assert!(first.contains("origin StorageOriginId("));
    assert!(first.contains("storage-origins:"));
    assert!(first.contains("loan LoanRoleId("));
    assert!(first.contains("origin LoanOriginId("));
    assert!(first.contains("loan-origins:"));
    assert!(first.contains("boundary-ports:"));
    assert!(first.contains("frame:"));
    assert!(first.contains("cleanup-sets:"));
    assert!(first.contains("selections:"));
    assert!(first.contains("reserved:"));
    assert!(!first.contains("<not-prepared>"));
    assert!(!first.contains("unsupported"));
}

#[test]
fn schema_dump_exposes_field_element_row_origins_and_cleanup() {
    let first = render_schema_of("schema_roles.lang", ROLES_PROGRAM);
    let second = render_schema_of("schema_roles.lang", ROLES_PROGRAM);
    assert_eq!(first, second, "schema dump must be deterministic");

    assert!(first.contains("storage-origins:"));
    assert!(first.contains("origin StorageOriginId("));
    assert!(first.contains("site field base"));
    assert!(first.contains("site element base"));
    assert!(first.contains("loan-origins:"));
    assert!(first.contains("fields:"));
    assert!(first.contains("field-children:"));
    assert!(first.contains("base SlotId("));
    assert!(first.contains("element-children:"));
    assert!(first.contains("element base SlotId("));
    assert!(first.contains("element-places:"));
    assert!(first.contains("selections:"));
    assert!(first.contains("selection SelectionId("));
    assert!(first.contains("kind field"));
    assert!(first.contains("kind element"));
    assert!(first.contains("kind row"));
    assert!(first.contains("group-roles:"));
    assert!(first.contains("group-role GroupRoleId("));
    assert!(first.contains("group-masks:"));
    assert!(first.contains("domain-port DomainPortId("));
    assert!(first.contains("cleanup-sets:"));
    assert!(first.contains("set CleanupSetId("));
    assert!(!first.contains("<not-prepared>"));
}

#[test]
fn schema_dump_contains_reserved_domain_and_element_roles() {
    let program = compile_mir_test_source(
        "schema_matrix.lang",
        "fn main() -> void {\n\
             let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);\n\
             let @v = matrix_rows(&mut m);\n\
             let cell = element_mut(&mut v, 0, 0);\n\
             *cell = 9;\n\
             drop cell;\n\
             drop v;\n\
             drop m;\n\
         }\n",
    )
    .expect("matrix program compiles");
    let mut text = String::new();
    dump_schema(&program, &mut text).expect("matrix schema dump");
    assert!(text.contains("domain-port DomainPortId("));
    assert!(text.contains("element point block"));
    assert!(text.contains("loans [LoanRoleId("));
}

#[test]
fn schema_dump_does_not_require_a_successful_analysis() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
         }\n",
    );
    let path = source.display();
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["dump".to_owned(), "schema".to_owned(), path].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SUCCESS);
    let text = String::from_utf8(outcome.output).expect("schema dump is UTF-8");
    assert!(text.contains("some-lang dump schema"));
    assert!(text.contains("body BodyId("));
}

#[test]
fn cli_schema_dump_exits_zero_and_is_repeatable() {
    let source = TempSource::new(BORROW_PROGRAM);
    let path = source.display();

    let mut first_sources = SourceMap::new();
    let first = run_cli(
        ["dump".to_owned(), "schema".to_owned(), path.clone()].into_iter(),
        &mut first_sources,
    );
    assert_eq!(first.code, EXIT_SUCCESS);
    assert!(first.diagnostics.is_empty());

    let mut second_sources = SourceMap::new();
    let second = run_cli(
        ["dump".to_owned(), "schema".to_owned(), path].into_iter(),
        &mut second_sources,
    );
    assert_eq!(second.code, EXIT_SUCCESS);
    assert_eq!(first.output, second.output);
    let text = String::from_utf8(first.output).expect("schema dump is UTF-8");
    assert!(text.contains("some-lang dump schema"));
    assert!(text.contains("loan LoanRoleId("));
}
