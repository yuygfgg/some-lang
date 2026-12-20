//! Template generation must agree with proof checking without bypassing it.

use std::fs;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

#[test]
fn generated_proofs_check_the_product_and_its_machine_range() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    let source = r#"fn square(x: u8) -> void {
    if (0 < x && x < 16) { proof_assert(x * x > 0); }
}
fn main() -> void { square(1); }"#;
    fs::write(&path, source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));

    // The caller still uses 1. The theorem must cover 16 as well.
    fs::write(&path, source.replace("x < 16", "x < 17")).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "arithmeticOverflow",
    );
}

#[test]
fn generated_proofs_cover_counter_loops_and_closed_suffixes() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::write(
        dir.join("main.lang"),
        r#"fn walk(lo: i64, hi: i64) -> void {
    for (i in lo..hi) { proof_assert(lo <= i && i < hi); }
}
fn stride(lo: i64, hi: i64) -> void {
    let start = lo;
    let @i = start;
    while (i <= hi) { proof_assert(start <= i); i += 2; }
}
fn countdown(n: i64) -> void {
    let @i = n;
    while (i >= 1) { i -= 1; }
    proof_assert(i <= 0 && (n < 0 || i == 0));
}
fn early(n: i64) -> void {
    if (n < 1) { proof_assert(n <= 0); }
    while (n > 0) {}
}
fn main() -> void { walk(-2, 3); stride(1, 5); countdown(8); early(0); }"#,
    )
    .unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let proof = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert_eq!(proof.matches(":= by\n  some_auto").count(), 4);
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn automatic_cuts_cannot_skip_later_or_pending_visits() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    for (body, issue) in [
        (
            "let @i = 0; while (i < n) { proof_assert(i == 0); i += 1; }",
            "assertionFailed",
        ),
        (
            "proof_assert({ while (n > 0) {} true });",
            "segment bound reached",
        ),
    ] {
        fs::write(
            dir.join("main.lang"),
            format!("fn test(n: i64) -> void {{ {body} }} fn main() -> void {{ test(0); }}"),
        )
        .unwrap();
        accept(cli(dir, &["proof", "add", "main.lang"]));
        reject(cli(dir, &["check", "main.lang"]), "P002", issue);
    }
}

#[test]
fn symbolic_byte_reads_require_a_strict_index_bound() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    let source = r#"fn read(xs: &[u8], i: usize) -> void {
    if (i < len(xs)) { proof_assert(xs[i] <= 255); }
}
fn main() -> void { read("abc", 0); }"#;
    fs::write(&path, source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(&path, source.replace("i < len", "i <= len")).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "boundsFailure");
}

#[test]
fn preview_and_initialization_use_the_same_checked_bindings() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("scalar.lean");
    fs::write(
        dir.join("scalar.lang"),
        include_str!("../lean/Tests/assertions/scalar.lang"),
    )
    .unwrap();
    let preview = accept(cli(dir, &["proof", "show", "scalar.lang"]));
    assert_eq!(
        preview,
        include_str!("../lean/Tests/assertions/scalar.lean")
    );
    let list = accept(cli(dir, &["proof", "list", "scalar.lang"]));
    assert!(list.contains("scalar.lang:3:5  missing  successor.assertion0_proof"));
    assert!(!path.exists() && !dir.join(".some-build").exists());
    reject(cli(dir, &["check", "scalar.lang"]), "P001", "proof init");
    accept(cli(dir, &["proof", "init", "scalar.lang"]));
    assert_eq!(fs::read_to_string(&path).unwrap(), preview);
    assert!(dir.join(".some-build/lean/scalar.olean").is_file());
    reject(
        cli(dir, &["proof", "init", "scalar.lang"]),
        "P003",
        "proof add",
    );
    let annotated = preview.replace("-- scalar.lang", "-- A user comment.\n-- scalar.lang");
    fs::write(&path, annotated).unwrap();
    accept(cli(dir, &["check", "scalar.lang"]));
    assert_eq!(
        accept(cli(dir, &["proof", "list", "scalar.lang"])),
        "scalar.lang:3:5  declared  successor.assertion0_proof\n"
    );
}

#[test]
fn add_resolves_namespaces_and_ignores_commented_declarations() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let proof = dir.join("main.lean");
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { proof_assert(true); proof_assert(1 < 2); }",
    )
    .unwrap();
    let old = "import SomeLang\r\nsome_lang assertions\r\nnamespace main\r\n\
        theorem assertion0_proof : assertion0 := by mir_assert\r\nend main\r\n\
        /- theorem main.assertion1_proof : False := by sorry -/";
    fs::write(&proof, old).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "proof add");
    accept(cli(dir, &["proof", "add", "main.lang"]));
    let updated = fs::read_to_string(&proof).unwrap();
    let suffix = updated.strip_prefix(old).unwrap();
    assert!(suffix.starts_with("\r\n\r\n"));
    assert!(suffix.contains("theorem main.assertion1_proof"));
    assert!(!suffix.contains("assertion0_proof"));
    assert_eq!(updated.matches("some_lang assertions").count(), 1);
    accept(cli(dir, &["check", "main.lang"]));
    accept(cli(dir, &["proof", "add", "main.lang"]));
    assert_eq!(fs::read_to_string(proof).unwrap(), updated);
}

#[test]
fn add_preserves_unfinished_proofs_and_warns_when_a_site_changes() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    let proof = dir.join("main.lean");
    fs::write(&path, "fn main() -> void { proof_assert(true); }").unwrap();
    accept(cli(dir, &["proof", "add", "main.lang"]));
    let original = fs::read_to_string(&proof).unwrap();
    fs::write(
        &path,
        "fn main() -> void { proof_assert(false); proof_assert(true); }",
    )
    .unwrap();
    let log = accept(cli(dir, &["proof", "add", "main.lang"]));
    assert!(log.contains("review main.assertion0_proof"), "{log}");
    let updated = fs::read_to_string(&proof).unwrap();
    assert!(updated.starts_with(&original));
    assert!(updated.contains("main.assertion1_proof"));
    assert!(accept(cli(dir, &["proof", "list", "main.lang"])).contains("unfinished"));
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn init_supports_library_entries_and_does_not_hide_name_conflicts() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let proof = dir.join("lib.lean");
    fs::write(
        dir.join("lib.lang"),
        "export fn id(x: i64) -> i64 { proof_assert(x == x); x }",
    )
    .unwrap();
    accept(cli(dir, &["proof", "init", "lib.lang"]));
    assert!(fs::read_to_string(&proof)
        .unwrap()
        .contains("AssertionHolds id.program 0"));
    accept(cli(dir, &["check", "lib.lean"]));
    let old = "import SomeLang\ntheorem id.assertion0_proof : True := by trivial\n";
    fs::write(&proof, old).unwrap();
    assert!(accept(cli(dir, &["proof", "add", "lib.lang"])).contains("conflict"));
    assert_eq!(fs::read_to_string(proof).unwrap(), old);
    reject(cli(dir, &["check", "lib.lean"]), "P002", "has type");
}

#[test]
fn project_initialization_preflights_files_and_uses_concrete_callers() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::write(
        dir.join("some.toml"),
        r#"manifest_version = 1
[package]
name = "app"
kind = "project"
[project]
default = "other"
[project.entries]
app = "main.lang"
other = "other.lang"
[dependencies.lib]
path = "lib"
"#,
    )
    .unwrap();
    fs::create_dir(dir.join("lib")).unwrap();
    fs::write(
        dir.join("lib/some.toml"),
        r#"manifest_version = 1
[package]
name = "lib"
kind = "library"
[some.exports]
"dep" = "dep.lang"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("lib/dep.lang"),
        "export fn unused() -> void { proof_assert(true); }",
    )
    .unwrap();
    fs::write(
        dir.join("other.lang"),
        "fn main() -> void { proof_assert(true); }",
    )
    .unwrap();
    fs::write(
        dir.join("helper.lang"),
        "export fn checked<T>(x: T) -> T { proof_assert(true); move x }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./helper; import dep;
        fn main() -> void { let _ = checked(1); let _ = checked(true); proof_assert(true); }",
    )
    .unwrap();
    let args = [
        "proof",
        "init",
        "--manifest-path",
        "some.toml",
        "--entry",
        "app",
    ];
    let helper = dir.join("helper.lean");
    fs::write(&helper, "-- keep").unwrap();
    reject(cli(dir, &args), "P003", "already exists");
    assert!(!dir.join("main.lean").exists());
    assert_eq!(fs::read_to_string(&helper).unwrap(), "-- keep");
    fs::remove_file(&helper).unwrap();
    accept(cli(dir, &args));
    assert!(!dir.join("other.lean").exists() && !dir.join("lib/dep.lean").exists());
    let text = fs::read_to_string(helper).unwrap();
    assert!(text.contains("Runtime.AssertionHoldsAt checked.instance0"));
    assert!(text.contains("checked.instance1.assertion0_proof"));
    assert!(text.contains("x: bool") && text.contains("x: i64"));
    reject(cli(dir, &["check", "--entry", "app"]), "P001", "dep.lean");
    accept(cli(dir, &["proof", "init", "lib/dep.lang"]));
    accept(cli(dir, &["check", "--entry", "app"]));
}

#[test]
fn no_empty_files_and_no_templates_for_invalid_source() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let src = dir.join("main.lang");
    fs::write(&src, "fn main() -> void {}").unwrap();
    assert!(accept(cli(dir, &["proof", "init", "main.lang"])).contains("No proof assertions"));
    fs::write(
        &src,
        "fn main() -> void { let @x = 1; let p = &x; x = 2; proof_assert(*p == 1); }",
    )
    .unwrap();
    assert!(!cli(dir, &["proof", "init", "main.lang"]).status.success());
    assert!(!dir.join("main.lean").exists());
}

#[test]
fn malformed_companions_survive_failed_updates_and_do_not_block_preview() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lean");
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { proof_assert(true); }",
    )
    .unwrap();
    let original = "import SomeLang\n/- incomplete comment";
    fs::write(&path, original).unwrap();
    assert!(!cli(dir, &["proof", "add", "main.lang"]).status.success());
    let preview = accept(cli(dir, &["proof", "show", "main.lang"]));
    assert!(preview.contains("main.assertion0_proof"));
    assert_eq!(fs::read_to_string(path).unwrap(), original);
}
