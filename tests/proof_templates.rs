//! Template generation must agree with proof checking without bypassing it.

use std::fs;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

fn template_with_options(dir: &std::path::Path, options: &str) {
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let companion = dir.join("main.lean");
    let proof = fs::read_to_string(&companion).unwrap();
    let (header, body) = proof.split_once("some_lang assertions").unwrap();
    fs::write(
        companion,
        format!("{header}some_lang assertions\n{options}{body}"),
    )
    .unwrap();
}

#[test]
fn generated_proofs_check_the_product_and_its_machine_range() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    let source = r#"fn square(x: u8) -> void {
    if (0 < x && x < 16) { #ok assert x * x > 0; }
}
prove { holds square#ok; }
fn main() -> void { square(1); }"#;
    fs::write(&path, source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));

    // Changing the guard alone does not add any call with x = 16.
    let widened = source.replace("x < 16", "x < 17");
    fs::write(&path, &widened).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(&path, widened.replace("square(1)", "square(16)")).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "arithmeticOverflow",
    );
}

#[test]
fn independent_products_reuse_bounds_without_a_solver() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let path = dir.join("main.lang");
    let source = r#"fn bounded(x: u8, y: u8) -> void {
    if (x < 16 && y < 16) { #ok assert x * y <= 225; }
}
prove bounded { holds #ok; }
fn main() -> void {}"#;
    fs::write(&path, source).unwrap();
    template_with_options(dir, "set_option someLang.proof.smtBudgetMs 0");
    let check = || cli(dir, &["check", "main.lang"]);
    accept(check());
    fs::write(&path, source.replace("225", "224")).unwrap();
    reject(check(), "P002", "assertionFailed");
    // Make the product the only possible failure, at (16, 16).
    fs::write(&path, source.replace("16", "17").replace("225", "255")).unwrap();
    reject(check(), "P002", "arithmeticOverflow");
}

#[test]
fn signed_division_uses_a_truncating_remainder_without_a_solver() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let path = dir.join("main.lang");
    let source = r#"fn check(x: i8, y: i8) -> void {
    if (y > 0) {
        #ok assert y * (x / y) + x % y == x && x % y < y && (x < 0 || x % y >= 0);
    }
}
prove check { holds #ok; }
fn main() -> void {}"#;
    fs::write(&path, source).unwrap();
    template_with_options(dir, "set_option someLang.proof.smtBudgetMs 0");
    let check = || cli(dir, &["check", "main.lang"]);
    accept(check());
    // The remainder of -1 divided by 2 is -1.
    fs::write(&path, source.replace("x % y < y", "x % y >= 0")).unwrap();
    reject(check(), "P002", "assertionFailed");
}

#[test]
#[cfg(unix)]
fn some_auto_does_not_switch_solvers_when_cvc5_is_missing() {
    use std::os::unix::fs::PermissionsExt;

    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("Search.lean"),
        "import SomeLang\nexample (p : Prop) : p := by some_auto\n",
    )
    .unwrap();
    let solver = dir.join("z3");
    fs::write(&solver, "#!/bin/sh\n: > \"$0.called\"\nexit 1\n").unwrap();
    fs::set_permissions(&solver, fs::Permissions::from_mode(0o700)).unwrap();
    let check = || {
        let output = proofs::configured(dir, &["check", "Search.lean"], |cmd| {
            cmd.env("PATH", dir);
        });
        reject(output, "P002", "some_auto could not prove the goal");
    };
    check();
    assert!(!dir.join("z3.called").exists());

    // The same goal must reach the solver when cvc5 is available.
    fs::rename(solver, dir.join("cvc5")).unwrap();
    check();
    assert!(dir.join("cvc5.called").exists());
}

#[test]
fn cvc5_replays_one_guard_for_the_whole_induction_step() {
    if std::process::Command::new("cvc5")
        .arg("--version")
        .output()
        .is_err()
    {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = r#"fn consecutive(n: i8) -> void {
    let @i: i8 = -10;
    while (i < n) {
        #ok assert (i as i16) * ((i + 1) as i16) >= 0;
        i += 1;
    }
}
prove consecutive { holds #ok; }
fn main() -> void {}"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    template_with_options(
        dir,
        "set_option trace.some_auto true
set_option trace.crush.result true
set_option maxHeartbeats 1800000",
    );
    // The generated theorem uses the default backend. Check the same
    // induction step again with only Alethe reconstruction available.
    let path = dir.join("main.lean");
    let mut proof = fs::read_to_string(&path).unwrap();
    proof.push_str(
        r#"
set_option crush.reconstruct "alethe"
set_option crush.reconstruct.fallback false
example : consecutive.independent.assertion_ok := by some_auto
"#,
    );
    fs::write(path, proof).unwrap();
    let trace = accept(proofs::configured(dir, &["check", "main.lean"], |cmd| {
        cmd.env("SOME_PROOF_NATIVE_DECIDE", "0");
    }));
    assert_eq!(
        trace
            .matches("proved all loop iterations by induction")
            .count(),
        2,
        "{trace}"
    );
    assert_eq!(trace.matches("cpc replay: succeeded").count(), 1, "{trace}");
    assert_eq!(
        trace.matches("alethe replay: succeeded").count(),
        1,
        "{trace}"
    );
}

#[test]
fn loop_assertions_follow_calls_from_the_program_entry() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let source = r#"fn walk(lo: i64, hi: i64) -> void {
    for (i in lo..hi) { #ok assert lo <= i && i < hi; }
}
fn stride(lo: i64, hi: i64) -> void {
    let start = lo;
    let @i = start;
    while (i <= hi) { #ok assert start <= i; i += 2; }
}
fn countdown(n: i64) -> void {
    let @i = n;
    while (i >= 1) { i -= 1; }
    #ok assert i <= 0 && (n < 0 || i == 0);
}
fn early(n: i64) -> void {
    if (n < 1) { #ok assert n <= 0; }
    while (n > 0) {}
}
prove {
    holds walk#ok;
    holds stride#ok;
    holds countdown#ok;
    holds early#ok;
}
fn main() -> void { walk(0, 0); stride(2, 1); countdown(1); early(0); }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let generated = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert_eq!(generated.matches(":= by\n  some_auto").count(), 4);
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn loop_induction_checks_every_counter_value_and_both_directions() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let path = dir.join("main.lang");
    let source = r#"fn walk(lo: i64, hi: i64) -> void {
    let @i = lo;
    while (i < hi) {
        #ok assert lo <= i && i < hi;
        i += 1;
    }
}
fn drain(n: i64) -> void {
    let @i = n;
    while (i > 4) {
        #ok assert 4 < i && i <= n;
        i -= 1;
    }
}
prove walk { holds #ok; }
prove drain { holds #ok; }
fn main() -> void {}"#;
    fs::write(&path, source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let check = || {
        proofs::configured(dir, &["check", "main.lang"], |cmd| {
            cmd.env("SOME_PROOF_NATIVE_DECIDE", "0");
        })
    };
    accept(check());
    // The first iteration satisfies this assertion. The next one can fail.
    fs::write(&path, source.replace("lo <= i", "lo == i")).unwrap();
    reject(check(), "P002", "assertionFailed");
}

#[test]
fn explicit_function_bindings_check_symbolic_inputs_in_the_selected_entry() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let source = r#"fn advance(lo: i64, hi: i64) -> void {
    if (lo < hi) { #ok assert lo + 1 <= hi; }
}
prove { holds advance#ok; }
fn main() -> void { advance(1, 7); }"#;
    fs::write(dir.join("main.lang"), source).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let generated = fs::read_to_string(dir.join("main.lean")).unwrap();
    let explicit = format!(
        "{generated}\nsome_lang allPairs function \"advance\"\n\
         example : Runtime.AssertionHolds allPairs 0 := by some_auto\n"
    );
    fs::write(dir.join("main.lean"), &explicit).unwrap();
    accept(cli(dir, &["check", "main.lang"]));

    // The actual call still passes. Adjacent inputs refute the stronger statement.
    fs::write(dir.join("main.lang"), source.replace("1 <= hi", "1 < hi")).unwrap();
    fs::write(dir.join("main.lean"), generated).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    fs::write(dir.join("main.lean"), explicit).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn a_repeated_state_can_finish_a_proof_but_not_a_pending_visit() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    fs::write(
        &path,
        "fn test(n: i64) -> void { #ok assert n > 0; } prove { holds test#ok; }
         fn main() -> void { test(2); while (true) {} }",
    )
    .unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    accept(cli(dir, &["check", "main.lang"]));

    // A later visit can fail. A loop that never reaches its matching check
    // cannot finish an evaluation. A repeated point can have a new state.
    fs::write(
        dir.join("main.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem test.program.assertion_ok_proof : test.program.assertion_ok := by mir_assert fuel 96\n",
    )
    .unwrap();
    for (body, issue) in [
        (
            "let @i = 0; while (i < n) { #ok assert i == 0; i += 1; }",
            "assertionFailed",
        ),
        ("#ok assert { while (n > 0) {} true };", "step bound"),
        (
            "let @i = n; while (i < 100) { i += 1; } #ok assert i == 0;",
            "step bound",
        ),
    ] {
        fs::write(
            &path,
            format!("fn test(n: i64) -> void {{ {body} }} prove {{ holds test#ok; }} fn main() -> void {{ test(2); }}"),
        )
        .unwrap();
        reject(cli(dir, &["check", "main.lang"]), "P002", issue);
    }
}

#[test]
fn byte_reads_check_each_actual_index() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let path = dir.join("main.lang");
    let source = r#"fn read(xs: &[u8], i: usize) -> void {
    if (i < len(xs)) { #ok assert xs[i] <= 255; }
}
prove { holds read#ok; }
fn main() -> void { read("abc", 0); read("abc", 3); }"#;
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
    assert!(list.contains("scalar.lang:3:5  missing  successor.program.assertion_larger_proof"));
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
        "scalar.lang:3:5  declared  successor.program.assertion_larger_proof\n"
    );
}

#[test]
fn review_a_template_when_its_proof_context_changes() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::write(
        dir.join("scalar.lang"),
        include_str!("../lean/Tests/assertions/scalar.lang"),
    )
    .unwrap();
    let edited = include_str!("../lean/Tests/assertions/scalar.lean").replace(
        "Cover all legal schedules from main.",
        "Start successor independently with fresh inputs.",
    );
    let path = dir.join("scalar.lean");
    fs::write(&path, &edited).unwrap();
    for action in ["list", "add"] {
        let log = accept(cli(dir, &["proof", action, "scalar.lang"]));
        assert!(
            log.contains("review successor.program.assertion_larger_proof"),
            "{log}"
        );
        assert!(log.contains("proof context changed"), "{log}");
        assert_eq!(fs::read_to_string(&path).unwrap(), edited);
    }
}

#[test]
fn add_resolves_namespaces_and_ignores_commented_declarations() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let proof = dir.join("main.lean");
    fs::write(
        dir.join("main.lang"),
        "fn main() -> void { #ok assert true;\n    #second assert 1 < 2; } prove { holds main#ok; holds main#second; }",
    )
    .unwrap();
    let old = "import SomeLang\r\nsome_lang assertions\r\nnamespace main.program\r\n\
        theorem assertion_ok_proof : assertion_ok := by mir_assert\r\nend main.program\r\n\
        /- theorem main.program.assertion_second_proof : False := by sorry -/";
    fs::write(&proof, old).unwrap();
    let missing = cli(dir, &["check", "main.lang"]);
    let stderr = String::from_utf8_lossy(&missing.stderr);
    assert!(stderr.contains("main.lang:2:5"), "{stderr}");
    reject(missing, "P002", "proof add");
    accept(cli(dir, &["proof", "add", "main.lang"]));
    let updated = fs::read_to_string(&proof).unwrap();
    let suffix = updated.strip_prefix(old).unwrap();
    assert!(suffix.starts_with("\r\n\r\n"));
    assert!(suffix.contains("theorem main.program.assertion_second_proof"));
    assert!(!suffix.contains("assertion_ok_proof"));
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
    fs::write(
        &path,
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    accept(cli(dir, &["proof", "add", "main.lang"]));
    let original = fs::read_to_string(&proof).unwrap();
    fs::write(
        &path,
        "fn main() -> void { #ok assert false; #second assert true; } prove { holds main#ok; holds main#second; }",
    )
    .unwrap();
    let log = accept(cli(dir, &["proof", "add", "main.lang"]));
    assert!(
        log.contains("review main.program.assertion_ok_proof"),
        "{log}"
    );
    let updated = fs::read_to_string(&proof).unwrap();
    assert!(updated.starts_with(&original));
    assert!(updated.contains("main.program.assertion_second_proof"));
    assert!(accept(cli(dir, &["proof", "list", "main.lang"])).contains("unfinished"));
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn init_uses_the_executable_for_sibling_modules_and_preserves_name_conflicts() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let proof = dir.join("lib.lean");
    fs::write(
        dir.join("lib.lang"),
        "export fn id(x: i64) -> i64 { #ok assert x == x; x } prove { holds id#ok; }",
    )
    .unwrap();
    reject(
        cli(dir, &["proof", "init", "lib.lang"]),
        "P002",
        "whole-program proof needs an executable entry",
    );
    assert!(!proof.exists());
    fs::write(
        dir.join("main.lang"),
        "import ./lib; fn main() -> void { let _ = id(3); }",
    )
    .unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    assert!(fs::read_to_string(&proof)
        .unwrap()
        .contains("Runtime.AssertionHoldsAt id.program id.program.body 0"));
    assert!(!dir.join("main.lean").exists());
    accept(cli(dir, &["check", "main.lang"]));
    let old = "import SomeLang\ntheorem id.program.assertion_ok_proof : True := by trivial\n";
    fs::write(&proof, old).unwrap();
    assert!(accept(cli(dir, &["proof", "add", "main.lang"])).contains("conflict"));
    assert_eq!(fs::read_to_string(proof).unwrap(), old);
    reject(cli(dir, &["check", "main.lang"]), "P002", "has type");
}

fn project_with_dependency() -> tempfile::TempDir {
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
[proof.entries.app]
check = true
check_dependencies = ["lib"]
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
        dir.join("other.lang"),
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    root
}

#[test]
fn a_direct_shadow_check_uses_the_owning_project_and_its_named_dependencies() {
    let root = project_with_dependency();
    let dir = root.path();
    fs::write(
        dir.join("lib/dep.lang"),
        r#"extern "C" fn reading() -> u32;
        export fn measure() -> void { #ok assert unsafe { reading() } == 5; } prove { holds measure#ok; }"#,
    )
    .unwrap();
    fs::write(
        dir.join("lib/dep.lean"),
        "import SomeLang\nopen SomeLang.Proof\nsome_lang assertions\n\
         theorem measure.program.assertion_ok_proof : measure.program.assertion_ok := by some_auto\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import dep; fn main() -> void { measure(); }",
    )
    .unwrap();
    fs::write(
        dir.join("main.ffi.lean"),
        r#"import SomeLang.FFI.Refine
def currentReading : UInt32 := 5
some_lang refine "reading" using currentReading
"#,
    )
    .unwrap();
    accept(cli(dir, &["check", "main.ffi.lean"]));
    let list = accept(cli(dir, &["proof", "list", "--entry", "app"]));
    assert!(
        list.contains("reading (trusted: currentReading) [entry]"),
        "{list}"
    );
    assert!(
        list.contains("declared  measure.program.assertion_ok_proof"),
        "{list}"
    );
    accept(cli(dir, &["check", "--entry", "app"]));
    assert!(!dir.join("lib/dep.ffi.lean").exists());
}

#[test]
fn project_initialization_preflights_files_and_uses_concrete_callers() {
    let root = project_with_dependency();
    let dir = root.path();
    fs::write(
        dir.join("lib/dep.lang"),
        "export fn expect_true(x: bool) -> void { #ok assert x; } prove { holds expect_true#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("helper.lang"),
        "export fn checked<T>(x: T) -> T { #ok assert true; move x } prove { holds checked#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./helper; import dep;
        fn main() -> void { let _ = checked(1); expect_true(checked(true)); #ok assert true; } prove { holds main#ok; }",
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
    let listed = accept(cli(dir, &["proof", "list", "--entry", "app"]));
    assert!(
        listed.contains("missing  expect_true.program.assertion_ok_proof"),
        "{listed}"
    );
    assert!(!dir.join("lib/dep.lean").exists());
    let text = fs::read_to_string(helper).unwrap();
    assert!(text.contains("Runtime.AssertionHoldsAt checked.program.instance0"));
    assert!(text.contains("checked.program.instance1.assertion_ok_proof"));
    assert!(text.contains("x: bool") && text.contains("x: i64"));
    reject(cli(dir, &["check", "--entry", "app"]), "P001", "dep.lean");
    // The dependency owns its proof. An application must not generate
    // files in a dependency's source tree.
    fs::write(
        dir.join("lib/dep.lean"),
        "import SomeLang\nopen SomeLang.Proof\n\
         theorem expect_true.program.assertion_ok_proof : expect_true.program.assertion_ok := by mir_assert\n",
    )
    .unwrap();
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
        "fn main() -> void { let @x = 1; let p = &x; x = 2; #ok assert *p == 1; } prove { holds main#ok; }",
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
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    let original = "import SomeLang\n/- incomplete comment";
    fs::write(&path, original).unwrap();
    assert!(!cli(dir, &["proof", "add", "main.lang"]).status.success());
    let preview = accept(cli(dir, &["proof", "show", "main.lang"]));
    assert!(preview.contains("main.program.assertion_ok_proof"));
    assert_eq!(fs::read_to_string(path).unwrap(), original);
}

#[test]
fn listing_a_candidate_does_not_certify_a_false_assertion() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = r#"import /algorithm as alg;
        fn main() -> void {
            let @xs: [u8; 2] = [9, 2];
            alg::sort_by(&mut xs[..], |a: &u8, b: &u8| *a < *b);
            #ok assert xs[0] == 9;
            #second assert xs[1] == 2;
        }
        prove { holds main#ok; holds main#second; }"#;
    fs::write(dir.join("main.lang"), src).unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let proof = dir.join("main.lean");
    let original = fs::read_to_string(&proof).unwrap();
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(
        list.contains("candidate  algorithm::sort_by  SomeLang.Std.Algorithm.sort_by_checked"),
        "{list}"
    );
    assert!(
        list.contains("deferred  main.program.assertion_ok_proof"),
        "{list}"
    );
    assert!(
        list.contains("deferred  main.program.assertion_second_proof"),
        "{list}"
    );
    assert!(!list.contains("external  "), "{list}");
    accept(cli(dir, &["proof", "add", "main.lang"]));
    assert_eq!(fs::read_to_string(proof).unwrap(), original);
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn editor_reopens_local_assertions_under_compiler_module_names() {
    use std::path::Path;
    use std::process::Command;

    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir_all(dir.join("Examples")).unwrap();
    fs::create_dir_all(dir.join("std/algorithm/Proof/Auto")).unwrap();
    fs::write(
        dir.join("std/algorithm/Proof/Auto/sort_by.lang"),
        "fn main() -> void { #ok assert true; } prove { holds main#ok; }",
    )
    .unwrap();
    accept(cli(
        dir,
        &["proof", "init", "std/algorithm/Proof/Auto/sort_by.lang"],
    ));

    // This companion also needs an opaque helper from the selected shadow.
    fs::write(
        dir.join("Examples/Manual.lang"),
        r#"extern "C" fn sample() -> u32 no_park;
fn main() -> void { #ok assert unsafe { sample() } == 42; } prove { holds main#ok; }"#,
    )
    .unwrap();
    fs::write(
        dir.join("Examples/Manual.ffi.lean"),
        r#"import SomeLang
opaque witness : Nat := 7
def answer (_ : Nat) : UInt32 := 42
def selected : UInt32 := answer witness
some_lang refine "sample" using selected
"#,
    )
    .unwrap();
    accept(cli(dir, &["proof", "add", "Examples/Manual.lang"]));
    for file in [
        "Examples/Manual.lean",
        "std/algorithm/Proof/Auto/sort_by.lean",
    ] {
        let editor = Command::new(Path::new(env!("SOME_LEAN_SYSROOT")).join("bin/lean"))
            .current_dir(dir)
            .env("LEAN_PATH", env!("SOME_LEAN_MODULES"))
            .env("LEAN_NUM_THREADS", "1")
            .arg(file)
            .output()
            .unwrap();
        assert!(editor.status.success(), "{file}: {editor:?}");
    }
}
