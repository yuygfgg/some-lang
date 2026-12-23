//! Generated statements bind the actual program, law arguments and entry.

use std::fs;
use std::path::Path;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

fn fixture(dir: &Path, program: &str) {
    fs::write(dir.join("main.lang"), program).unwrap();
}

const PREDICATES: &str = r#"import SomeLang
open SomeLang
namespace Rules
@[some_law "T: type"]
def Byte (t : Law.TypeBinding) : Prop := t.ty = .int .u8
@[some_law "T: type"]
def Boolean (t : Law.TypeBinding) : Prop := t.ty = .bool
@[some_law "T: Ord"]
def Compare (t : Law.TypeBinding) : Prop := (t.operation? "cmp").isSome
@[some_law "T: type, less: fn(&T, &T) -> bool"]
def Predicate (_ : Law.TypeBinding) (op : Law.Operation) : Prop :=
  op.body < op.program.bodies.length
end Rules
"#;

#[test]
fn unchecked_entries_execute_the_marker_without_loading_laws() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("some.toml"),
        r#"manifest_version = 1
[package]
name = "client"
kind = "project"
[project]
default = "run"
[project.entries]
run = "main.lang"
verify = "main.lang"
[proof.entries.verify]
check = true
"#,
    )
    .unwrap();
    fixture(
        dir,
        r#"import law ./Missing as spec;
law Required(T) = spec::First(T) + spec::Second(T);
fn check<T>(x: T) -> void {
    let @count = 0;
    #once assert { count += 1; true };
    if (count != 1) { abort(); }
}
prove check { given Required(T); holds #once; }
fn main() -> void { check(true); }
"#,
    );
    let list = accept(cli(dir, &["proof", "list"]));
    assert!(list.contains("skipped  prove check"), "{list}");
    for interpreter in ["rust", "lean"] {
        accept(cli(dir, &["run", "--interpreter", interpreter]));
    }
    assert!(!dir.join(".some-build/lean").exists());
    reject(cli(dir, &["check", "--entry", "verify"]), "P002", "Missing");
}

#[test]
fn an_independent_root_in_an_imported_module_keeps_its_guards() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("lib.lang"),
        r#"export fn check<T>(x: T, flag: bool) -> void requires(flag) {
    #ok assert flag;
}
"#,
    )
    .unwrap();
    fixture(
        dir,
        r#"import ./lib as lib;
prove lib::check[T = u8] { reach #ok; holds #ok; }
fn main() -> void {}
"#,
    );
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(
        template.contains("lib_check_T_u8.independent.requires0_proof"),
        "{template}"
    );
    assert!(template.contains("-- lib.lang:2:5"), "{template}");
    accept(cli(dir, &["check", "main.lang"]));
    let lib = fs::read_to_string(dir.join("lib.lang")).unwrap();
    fs::write(
        dir.join("lib.lang"),
        lib.replace("requires(flag)", "requires(true)"),
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertion");
}

#[test]
fn a_given_conjunction_only_applies_to_its_own_generic_block() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("Rules.lean"), PREDICATES).unwrap();
    // Deliberately contradictory premises prove only the implication.
    let source = r#"import law ./Rules as r;
law Both(T) = r::Byte(T) + r::Boolean(T);
fn check<T>(x: T) -> void { #fail assert false; }
prove check { given Both(T); holds #fail; }
fn main() -> void { check(0 as u8); }
"#;
    fixture(dir, source);
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(dir.join("main.lean")).unwrap();
    for text in [
        "all compatible instances",
        "Given Rules.Byte(T)",
        "Given Rules.Boolean(T)",
    ] {
        assert!(template.contains(text), "{template}");
    }
    let proof = template.replace(
        "  some_auto",
        r#"  intro i hb hc
  unfold Rules.Byte at hb
  unfold Rules.Boolean at hc
  have : Ty.int .u8 = Ty.bool := hb.symm.trans hc
  contradiction"#,
    );
    fs::write(dir.join("main.lean"), proof).unwrap();
    accept(cli(dir, &["check", "main.lang"]));

    fixture(dir, &format!("{source}prove {{ holds check#fail; }}\n"));
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "missing theorem check.program.assertion_fail_proof",
    );
    accept(cli(dir, &["proof", "add", "main.lang"]));
    let added = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert_eq!(added.matches("Given Rules.Byte").count(), 1);
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertion");
}

#[test]
fn fixed_function_parameter_executes_the_selected_code() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = r#"fn asc(a: &u8, b: &u8) -> bool { *a < *b }
fn check<T>(a: T, b: T, @less: fn(&T, &T) -> bool) -> void {
    #compared assert less(&a, &b) || !less(&a, &b);
}
prove check[T = u8, less = asc] { reach #compared; holds #compared; }
fn main() -> void {}
"#;
    fixture(dir, source);
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(template.contains("check_T_u8_less_asc.independent"));
    assert!(
        template.contains("Start check[T = u8, less = asc] independently"),
        "{template}"
    );
    assert!(!template.contains("Each input reference"), "{template}");
    assert!(!template.contains("all compatible instances"));
    accept(cli(dir, &["check", "main.lang"]));
    fixture(dir, &source.replace("*a < *b", "abort()"));
    reject(cli(dir, &["check", "main.lang"]), "P002", "abort");
}

#[test]
fn law_bindings_use_the_parameter_and_the_selected_interface() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("Rules.lean"), PREDICATES).unwrap();
    let source = r#"import /algorithm as alg;
import law ./Rules as r;
law Order(T: Ord, f: fn(&T, &T) -> bool) = r::Compare(T) + r::Predicate(T, f);
fn asc(a: &u8, b: &u8) -> bool { *a < *b }
fn check_sorted<T: Ord>(xs: &[T]) -> bool {
    for (i in 1..len(xs)) {
        if (xs[i] < xs[i - 1]) { return false; }
    }
    true
}
fn check_sort<T: Ord + alg::swap>(xs: &mut [T], less: fn(&T, &T) -> bool) -> void {
    alg::sort_by(&mut *xs, move less);
    #sorted assert check_sorted(&*xs);
}
prove check_sort { given Order(T, less); reach #sorted; holds #sorted; }
prove check_sort[T = u8, less = asc] { holds #sorted; }
fn main() -> void {}
"#;
    fixture(dir, source);
    let template = accept(cli(dir, &["proof", "show", "main.lang"]));
    for text in [
        "Given Rules.Compare(T)",
        "Given Rules.Predicate(T, less)",
        "check_sort.independent.T_has_Copy.reach_sorted",
        "check_sort.independent.T_without_Copy.reach_sorted",
        "check_sort_T_u8_less_asc.independent.assertion_sorted",
        "fn(&T, &T) -> bool",
    ] {
        assert!(template.contains(text), "{template}");
    }
    // The implementation without Copy is also the one used when the
    // receiver supplies no marker evidence. Both produce the same MIR.
    assert_eq!(template.matches("Given Rules.Predicate").count(), 4);
    fs::write(dir.join("main.lean"), &template).unwrap();
    let listed = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(listed.contains("fixed  T = u8, less = asc"), "{listed}");
    assert_eq!(
        listed.matches("family  check_sort.independent.").count(),
        2,
        "{listed}"
    );
    assert_eq!(
        listed.matches("deferred  check_sort.independent.").count(),
        4,
        "{listed}"
    );
    assert_eq!(
        listed.matches("given  Rules.Predicate(T, less)").count(),
        4,
        "{listed}"
    );
    // A hand-written command can inspect earlier proofs. It forces the
    // frontend to elaborate the first declaration even while listing.
    fs::write(
        dir.join("main.lean"),
        format!("{template}\nexample : True := by trivial\n"),
    )
    .unwrap();
    let mixed = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(
        mixed.contains("unfinished  check_sort.independent.T_has_Copy.reach_sorted_proof"),
        "{mixed}"
    );
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "expected integer, Boolean or fixed callable entry parameters",
    );
    fixture(dir, &source.replace("less = asc", "less = check_sorted"));
    reject(
        cli(dir, &["proof", "show", "main.lang"]),
        "P002",
        "signature",
    );
}

#[test]
fn a_law_must_identify_each_interface_operation_unambiguously() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("Rules.lean"),
        r#"import SomeLang
open SomeLang
@[some_law "T: mix<i32> + mix<i64>"]
def Both (t : Law.TypeBinding) : Prop := (t.operation? "mix").isSome
"#,
    )
    .unwrap();
    fixture(
        dir,
        r#"import law ./Rules;
interface<T, U> fn mix(a: T, b: U) -> bool;
impl mix(a: u8, b: i32) { true }
impl mix(a: u8, b: i64) { false }
prove Both(u8);
fn main() -> void {}
"#,
    );
    reject(
        cli(dir, &["proof", "show", "main.lang"]),
        "P002",
        "ambiguous law operation 'mix'",
    );
}

#[test]
fn reject_unusable_proof_sites_before_creating_files() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for (source, error) in [
        ("fn f() -> void { #p; } prove f { holds #p; }","requires a marker on an assertion"),
        ("fn f() -> void { #p; } prove f { reach #q; }","unknown proof marker"),
        ("fn f() -> void { #p; } prove f { reach #p; reach #p; }","duplicate reach"),
        ("fn f<T>(x:T, t:&Task<bool>) -> void { #p; } prove f { reach #p; }","cannot construct independent input"),
        ("fn f(x: u8) -> void { #p; } prove f[x = u8] { reach #p; }","not a type or function parameter"),
        ("fn f<T>(y:T) -> void { let @x = 1; let p = &x; x = 2; #ok assert *p == 1; } prove f[T = u8] { holds #ok; }","C008"),
    ] {
        fixture(dir,source);
        reject(cli(dir,&["proof","init","main.lang"]),"P002",error);
        assert!(!dir.join("main.lean").exists());
    }
}

#[test]
fn a_fixed_reference_in_a_composite_cannot_be_captured_by_a_parameter() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("Rules.lean"), PREDICATES).unwrap();
    fixture(
        dir,
        r#"import law ./Rules as r;
extern "C" fn global_less() -> bool;
fn less(x: &u8, y: &u8) -> bool { unsafe { global_less() } }
law Fixed() = r::Predicate(u8, less);
fn check(@less: fn(&u8, &u8) -> bool) -> void {
    let a: u8 = 0;
    #ok assert less(&a, &a);
}
prove check { given Fixed(); holds #ok; }
fn main() -> void {}"#,
    );
    let result = accept(cli(dir, &["proof", "show", "main.lang"]));
    assert!(result.contains("External: global_less"), "{result}");
}

#[test]
fn same_signature_arguments_keep_their_own_target_and_guard() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = r#"fn yes() -> bool { true }
fn no() -> bool { false }
fn compare(@first: fn() -> bool, b: bool, @last: fn() -> bool) -> void
    requires(b)
{
    #ok assert first() && !last();
}
prove compare[first = yes, last = no] { reach #ok; holds #ok; }
fn main() -> void {}
"#;
    fixture(dir, source);
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(template.contains("SelectedHoldsAt"), "{template}");
    accept(cli(dir, &["check", "main.lang"]));
    fixture(
        dir,
        &source.replace("fn no() -> bool { false }", "fn no() -> bool { true }"),
    );
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertion");
}
