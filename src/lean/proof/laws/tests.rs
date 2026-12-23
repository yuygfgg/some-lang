use super::{Atom, Laws, Symbol};
use crate::driver::{compile_file, compile_project, CompiledProgram};
use crate::frontend::ast::{LawParamKind, ProofDeclKind};
use crate::lean::proof::frontend;
use crate::source::SourceMap;
use std::fs;
use std::path::Path;

fn write(root: &Path, name: &str, contents: &str) {
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn source(root: &Path, text: &str) -> CompiledProgram {
    write(root, "main.lang", text);
    compile_file(&mut SourceMap::new(), &root.join("main.lang"), None).unwrap()
}

fn expand(program: &mut CompiledProgram) -> Result<Vec<Atom>, String> {
    frontend(move || {
        let laws = Laws::load(program, program.file)?;
        let mut atoms = Vec::new();
        for proof in &program.proof_modules[&program.file].proofs {
            if let ProofDeclKind::Law(call) = &proof.kind {
                atoms.extend(laws.expand(call)?);
            }
        }
        Ok(atoms)
    })
}

fn error(program: &mut CompiledProgram) -> String {
    expand(program)
        .err()
        .expect("expected a law resolution error")
}

const LAWS: &str = r#"import SomeLang
namespace Fixture
open SomeLang
@[some_law "T: type"] def First (_ : Law.TypeBinding) : Prop := True
@[some_law "T: Ord"] def Second (_ : Law.TypeBinding) : Prop := True
@[some_law "T: type, less: fn(&T, &T) -> bool"]
def Binary (_ : Law.TypeBinding) (_ : Law.Operation) : Prop := True
end Fixture
"#;

#[test]
fn composition_follows_declarations_and_projects_arguments() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(root, "Proof/Laws.lean", LAWS);
    write(
        root,
        "defs/aliases.lang",
        r#"
import law ../Proof/Laws as source;
law Pair(A: Ord) = source::First(A) + source::Second(A);
export law Triple(lt: fn(&B, &B) -> bool, B) =
    Pair(B) + source::First(B) + source::Binary(B, lt);
"#,
    );
    write(
        root,
        "public.lang",
        "export import ./defs/aliases as predicates;",
    );
    let mut program = source(
        root,
        r#"
import ./public as lib;
fn lt8(a: &u8, b: &u8) -> bool { *a < *b }
prove lib::predicates::Triple(lt8, u8);
fn main() -> void {}
"#,
    );
    let atoms = expand(&mut program).unwrap();
    let data: Vec<_> = atoms
        .iter()
        .map(|a| {
            let values = a
                .args
                .iter()
                .map(|n| n.source.name.as_str())
                .collect::<Vec<_>>();
            (a.full_name.as_str(), values)
        })
        .collect();
    assert_eq!(
        data,
        [
            ("Fixture.First", vec!["u8"]),
            ("Fixture.Second", vec!["u8"]),
            ("Fixture.Binary", vec!["u8", "lt8"]),
        ]
    );
    let mut program = source(
        root,
        r#"
import ./public as lib;
prove lib::predicates::Pair(u8);
fn main() -> void {}
"#,
    );
    assert!(error(&mut program).contains("unknown law 'lib::predicates::Pair'"));
}

#[test]
fn references_share_the_runtime_namespace_and_prelude() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(
        root,
        "helper.lang",
        r#"
export struct Number { value: i32; }
export fn read(v: &Number) -> i32 { (*v).value }
export interface<T> fn projected(x: T) -> i32;
fn secret() -> void {}
"#,
    );
    write(root, "api.lang", "export import ./helper as data;");
    let program = source(
        root,
        r#"
import ./api as api;
prove Show(u8);
fn main() -> void {}
"#,
    );
    let resolve = |name: &str, symbol| program.proof_name(program.file, name, symbol);
    for (name, kind) in [
        ("read", Symbol::Function),
        ("Number", Symbol::Type),
        ("projected", Symbol::Interface),
    ] {
        assert_eq!(
            resolve(&format!("api::data::{name}"), kind).unwrap(),
            format!("helper.lang::{name}")
        );
    }
    assert_eq!(resolve("u8", Symbol::Type).unwrap(), "u8");
    assert_eq!(resolve("Ord", Symbol::Interface).unwrap(), "/ops::Ord");
    assert_eq!(resolve("Copy", Symbol::Interface).unwrap(), "Copy");
    assert!(resolve("api::data::secret", Symbol::Function).is_err());
    assert!(resolve("api::data::Number", Symbol::Function).is_err());
}

#[test]
fn law_imports_use_published_paths_even_without_automatic_reuse() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let manifest = root.join("some.toml");
    write(
        root,
        "some.toml",
        r#"manifest_version = 1
[package]
name = "app"
kind = "project"
[project]
default = "app"
[project.entries]
app = "main.lang"
[dependencies.library]
path = "lib"
[proof.entries.app]
check = true
reuse_dependencies = false
"#,
    );
    write(
        root,
        "lib/some.toml",
        r#"manifest_version = 1
[package]
name = "library"
kind = "library"
root = "src"
[some.exports]
"pkg/api" = "api.lang"
"#,
    );
    write(
        root,
        "lib/src/api.lang",
        "export import law ./Proof/Laws as laws;",
    );
    write(root, "lib/src/Proof/Laws.lean", LAWS);
    write(
        root,
        "main.lang",
        r#"
import pkg/api as app;
import law pkg/api/Laws as other;
prove app::laws::First(u8);
prove other::Second(i32);
fn main() -> void {}
"#,
    );
    let mut program = compile_project(&mut SourceMap::new(), &manifest, None, None).unwrap();
    let atoms = expand(&mut program).unwrap();
    assert_eq!(atoms.len(), 2);
    assert!(atoms
        .iter()
        .all(|a| a.module == "SomeLang.Packages.pkg.api.Laws"));
    assert!(!root.join("lib/src/.some-build").exists());
    write(
        root,
        "lib/src/Proof/Laws.lean",
        &LAWS.replace("First", "Renamed"),
    );
    assert!(error(&mut program).contains("unknown law 'app::laws::First'"));
}

#[test]
fn source_cycles_and_invalid_signatures_cannot_hide_in_an_unused_law() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let mut p = source(
        root,
        "law A(T) = B(T); law B(T) = A(T); fn main() -> void {}",
    );
    assert!(error(&mut p).contains("cyclic law definition"));
    write(root, "Proof/Laws.lean", LAWS);
    for (definition, message) in [
        ("law Bad(T) = lib::Binary(T);", "expects 2 argument"),
        (
            "law Bad(T) = lib::Binary(T, T);",
            "does not match parameter",
        ),
        (
            "law Bad(T: Ord) = lib::First(T);",
            "no member requires 'Ord'",
        ),
        (
            "law Bad(T, f: fn(&T) -> bool) = lib::Binary(T, f);",
            "does not match parameter",
        ),
    ] {
        let mut p = source(
            root,
            &format!("import law ./Proof/Laws as lib; {definition} fn main() -> void {{}}"),
        );
        let detail = error(&mut p);
        assert!(detail.contains(message), "{detail}");
    }
}

#[test]
fn law_imports_reject_unknown_or_ambiguous_names_and_foreign_assumptions() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(root, "A.lean", LAWS);
    write(root, "B.lean", &LAWS.replace("Fixture", "SecondModule"));
    let mut p = source(
        root,
        "import law ./A; import law ./B; prove First(i32); fn main() -> void {}",
    );
    assert!(error(&mut p).contains("ambiguous law 'First'"));
    write(root, "A.lean", &LAWS.replace("T: type", "f: fn() -> void"));
    let mut p = source(root, "import law ./A; fn main() -> void {}");
    assert!(error(&mut p).contains("do not match its Lean definition"));
    write(
        root,
        "A.lean",
        &format!("{LAWS}\ndef knob : Int64 := 0\nsome_lang refine \"test\" using knob\n"),
    );
    assert!(error(&mut p).contains("foreign refinement"));
}

#[test]
fn reexported_laws_keep_the_interface_binding_of_the_importing_module() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(root, "Spec.lean", &LAWS.replace("T: Ord", "T: project"));
    let declarations = r#"export import law ./Spec;
interface<T> fn project(x: T) -> i32;
"#;
    write(root, "first.lang", declarations);
    write(root, "second.lang", declarations);
    let mut p = source(
        root,
        "import ./first as from; prove from::Second(u8); fn main() -> void {}",
    );
    let atoms = expand(&mut p).unwrap();
    let LawParamKind::Type(terms) = &atoms[0].params[0].kind else {
        panic!()
    };
    assert_eq!(terms[0].path.segments[0].name, "first.lang::project");
    let mut p = source(
        root,
        "import ./first; import ./second; prove Second(u8); fn main() -> void {}",
    );
    assert!(error(&mut p).contains("different signatures"));
    let mut p = source(
        root,
        "import law ./Spec; prove First(u8); fn main() -> void {}",
    );
    // First has no requirements. An unrelated predicate in the same Lean
    // module must not require the importing module to know 'project'.
    assert_eq!(expand(&mut p).unwrap().len(), 1);
}
