//! Exercise package selection through the CLI and the editor.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn write(root: &Path, name: &str, source: &str) {
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .current_dir(dir)
        .env_remove("SOME_LANG_TARGET")
        .args(args)
        .output()
        .unwrap()
}

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

const PROJECT: &str = r#"
manifest_version = 1
[package]
name = "demo"
kind = "project"
[project]
default = "app"
[project.entries]
app = "src/app.lang"
other = "other.lang"
[dependencies.bridge]
path = "packages/bridge"
"#;

const LIBRARY: &str = r#"
manifest_version = 1
[package]
name = "bridge"
kind = "library"
[some.exports]
"bridge" = "api.lang"
"#;

const SDK: &str = r#"
manifest_version = 1
[package]
name = "std"
kind = "stdlib"
[some.exports]
"/bridge" = "api.lang"
"#;

const NATIVE_TARGETS: &str = r#"
[[native.cmake]]
path = "CMakeLists.txt"
target = "bridge"
[[native.cmake]]
path = "unselected/CMakeLists.txt"
target = "unused"
when = { os = ["linux"], arch = ["aarch64"] }
"#;

#[test]
fn cpp_shims_check_private_bindings_without_importing_unrelated_c_symbols() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        r#"import /fmt/raw as out;
        import bridge;
        extern "C" fn new() -> i32 model { 42 }
        fn main() -> void {
            if (answer()) { out::write_i64(unsafe { new() } as i64); }
        }"#,
    );
    write(dir, "app.c", "int32_t new(void) { return 42; }");
    let lib = dir.join("packages/bridge");
    write(&lib, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(&lib, "api.lang", "export import ./private;");
    write(
        &lib,
        "private.lang",
        r#"extern "C" struct Flag { set: bool; }
        extern "C" fn check_flag(flag: Flag, f: fn(bool) -> bool) -> Flag model {
            Flag { set: f(flag.set) }
        }
        export fn answer() -> bool {
            let result = unsafe { check_flag(Flag { set: false }, |flag| !flag) };
            result.set
        }"#,
    );
    write(&lib, "CMakeLists.txt", "some_add_c_shim(bridge bridge.cpp)");
    // The prototype supplies C linkage as well as the callback signature.
    write(
        &lib,
        "bridge.cpp",
        "Flag check_flag(Flag b, bool (*f)(void *, bool), void *ctx) { return Flag{f(ctx, b.set)}; }",
    );
    assert_eq!(success(cli(dir, &["run", "--c-shim", "app.c"])), b"42");
    if cfg!(feature = "native") {
        success(cli(dir, &["build", "--c-shim", "app.c", "-o", "app"]));
        assert_eq!(
            success(Command::new(dir.join("app")).output().unwrap()),
            b"42"
        );
    }
}

#[test]
fn cpp_shims_reject_incompatible_record_packing_at_compile_time() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        "import bridge; fn main() -> void { probe(); }",
    );
    let lib = dir.join("packages/bridge");
    write(&lib, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &lib,
        "api.lang",
        r#"
        extern "C" struct Record { tag: u8; value: i32; }
        extern "C" fn consume(record: Record) -> void;
        export fn probe() -> void { unsafe { consume(Record { tag: 1, value: 3 }); } }
    "#,
    );
    write(
        &lib,
        "CMakeLists.txt",
        r#"
        some_add_c_shim(bridge bridge.cpp)
        target_compile_options(bridge PRIVATE -fpack-struct=1)
    "#,
    );
    write(&lib, "bridge.cpp", "void consume(Record record) {}");
    let result = cli(dir, &["run"]);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(error.contains("Record.value offset"), "{error}");
}

#[test]
fn expansion_in_a_library_links_its_private_helpers_native_target() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge as b; fn main() -> void { out::write_i64(b::answer()); }",
    );
    let lib = dir.join("packages/bridge");
    write(&lib, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &lib,
        "helper.lang",
        r#"import /meta as m;
        extern "C" fn sample_answer() -> i32 no_park model { model_unknown::<i32>() }
        export fn generate(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            if (unsafe { sample_answer() } != 42) { abort(); }
            m::replace(m::text("42"))
        }"#,
    );
    write(&lib, "CMakeLists.txt", "some_add_c_shim(bridge bridge.c)");
    write(
        &lib,
        "bridge.c",
        "int32_t sample_answer(void) { return 42; }",
    );
    let module = "import ./helper as h; export fn answer() -> i64 { @(h::generate){} }";
    write(&lib, "api.lang", module);
    assert_eq!(success(cli(dir, &["run"])), b"42");

    // The containing module may itself be private to the library.
    write(&lib, "api.lang", "export import ./private;");
    write(&lib, "private.lang", module);
    assert_eq!(success(cli(dir, &["run"])), b"42");
}

#[cfg(unix)]
#[test]
fn editor_expansions_share_build_products_but_have_separate_c_state() {
    use some_lang::driver::editor::{check_with_meta, MetaMode};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    write(&root, "some.toml", PROJECT);
    write(
        &root,
        "src/app.lang",
        r#"import bridge as b;
        fn main() -> void {
            let a = @(b::generate){};
            let b = @(b::generate){};
        }"#,
    );
    let lib = root.join("packages/bridge");
    write(&lib, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &lib,
        "api.lang",
        r#"import /meta as m;
        extern "C" fn next_value() -> i32 no_park model { model_unknown::<i32>() }
        export fn generate(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
            if (unsafe { next_value() } != 1) { abort(); }
            m::replace(m::text("1"))
        }"#,
    );
    write(
        &lib,
        "bridge.c",
        "int32_t next_value(void) { static int32_t n; return ++n; }",
    );
    write(
        &lib,
        "CMakeLists.txt",
        r#"some_add_c_shim(bridge bridge.c)
        add_custom_command(TARGET bridge POST_BUILD
            COMMAND "${CMAKE_COMMAND}" -P "${CMAKE_CURRENT_SOURCE_DIR}/built.cmake" VERBATIM)"#,
    );
    write(
        &lib,
        "built.cmake",
        r#"file(APPEND "${CMAKE_CURRENT_LIST_DIR}/builds" "+")"#,
    );
    let entry = root.join("src/app.lang");
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let run = |mode| check_with_meta(&entry, &Default::default(), &sdk, mode);
    assert_eq!(
        run(MetaMode::Interpreted).diagnostics[0].code.code(),
        "I003"
    );
    assert!(!lib.join("builds").exists());
    for expected in ["+", "++"] {
        let report = run(MetaMode::Full);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.expansions.len(), 2);
        assert_eq!(fs::read_to_string(lib.join("builds")).unwrap(), expected);
    }
}

#[test]
fn entry_discovery_and_library_exports_use_the_selected_project() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge as b; fn main() -> void { out::write_i64(b::answer()); }",
    );
    write(dir, "packages/bridge/some.toml", LIBRARY);
    write(
        dir,
        "packages/bridge/api.lang",
        "export fn answer() -> i64 { 42 }",
    );
    write(
        dir,
        "other.lang",
        "import /fmt/raw as out; fn main() -> void { out::write_i64(7); }",
    );
    success(cli(&dir.join("src"), &["check"]));
    assert_eq!(success(cli(dir, &["run"])), b"42");
    assert_eq!(success(cli(dir, &["run", "--entry", "other"])), b"7");
    assert!(!success(cli(dir, &["dump", "mir", "--entry", "other"])).is_empty());
    // Explicit files compile independently of the enclosing project's packages.
    assert!(!cli(dir, &["check", "src/app.lang"]).status.success());
    success(cli(
        dir,
        &["check", "src/app.lang", "--package-root", "packages/bridge"],
    ));
    let unknown = cli(dir, &["check", "--entry", "absent"]);
    assert_eq!(unknown.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("absent"));
}

#[test]
fn import_prefix_selects_the_sdk_package_or_sibling_with_the_same_name() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(dir, "packages/bridge/some.toml", LIBRARY);
    write(
        dir,
        "packages/bridge/api.lang",
        "export fn value() -> i64 { 2 }",
    );
    write(dir, "src/bridge.lang", "export fn value() -> i64 { 3 }");
    write(dir, "sdk/some.toml", SDK);
    write(dir, "sdk/api.lang", "export fn value() -> i64 { 1 }");
    write(
        dir,
        "src/app.lang",
        r#"import /bridge as standard;
        import bridge as package;
        import ./bridge as sibling;
        fn main() -> void {
            if (standard::value() != 1) { abort(); }
            if (package::value() != 2) { abort(); }
            if (sibling::value() != 3) { abort(); }
        }"#,
    );
    success(cli(dir, &["--std-root", "sdk", "run"]));
    let missing = cli(dir, &["check"]);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("cannot resolve import '/bridge'"));
}

#[test]
fn package_subpaths_require_exact_exports_even_with_a_matching_local_file() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(dir, "packages/bridge/some.toml", LIBRARY);
    write(
        dir,
        "packages/bridge/api.lang",
        "export fn value() -> i64 { 2 }",
    );
    write(dir, "src/bridge/api.lang", "export fn value() -> i64 { 3 }");
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge/api as api; fn main() -> void { out::write_i64(api::value()); }",
    );
    let missing = cli(dir, &["check"]);
    assert_eq!(missing.status.code(), Some(1));
    let diagnostic = String::from_utf8_lossy(&missing.stderr);
    assert!(diagnostic.contains("cannot resolve import 'bridge/api'"));
    assert!(diagnostic.contains("./bridge/api"));

    write(
        dir,
        "packages/bridge/some.toml",
        &LIBRARY.replace("\"bridge\" =", "\"bridge/api\" ="),
    );
    assert_eq!(success(cli(dir, &["run"])), b"2");
}

#[test]
fn sdk_files_are_private_until_exported() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "main.lang", "import /hidden; fn main() -> void {}");
    write(dir, "sdk/hidden.lang", "export fn value() -> i64 { 7 }");
    let check = || cli(dir, &["--std-root", "sdk", "check", "main.lang"]);
    let missing = check();
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("sdk/some.toml"));

    write(dir, "sdk/some.toml", SDK);
    write(dir, "sdk/api.lang", "export import ./hidden;");
    let private = check();
    assert_eq!(private.status.code(), Some(1));
    let diagnostic = String::from_utf8_lossy(&private.stderr);
    assert!(diagnostic.contains("cannot resolve import '/hidden'"));
    assert!(diagnostic.contains("does not export"));

    write(
        dir,
        "main.lang",
        "import /bridge; fn main() -> void { if (value() != 7) { abort(); } }",
    );
    success(cli(dir, &["--std-root", "sdk", "run", "main.lang"]));
}

#[test]
fn local_dependencies_follow_manifest_roots_and_reject_conflicting_exports() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge as b; fn main() -> void { out::write_i64(b::answer()); }",
    );
    let bridge = dir.join("packages/bridge");
    write(
        &bridge,
        "some.toml",
        &format!("{LIBRARY}\n[dependencies.math]\npath = \"../math\"\n"),
    );
    write(
        &bridge,
        "api.lang",
        "import math as m; export fn answer() -> i64 { m::answer() }",
    );
    let math = dir.join("packages/math");
    let manifest = r#"
        manifest_version = 1
        [package]
        name = "math"
        kind = "library"
        root = "source"
        [some.exports]
        "math" = "values.lang"
    "#;
    write(&math, "some.toml", manifest);
    write(
        &math,
        "source/values.lang",
        "export fn answer() -> i64 { 19 }",
    );
    assert_eq!(success(cli(dir, &["run"])), b"19");
    for (invalid, expected) in [
        (
            manifest.replace(r#""math" ="#, r#""/math" ="#),
            "reserved for the standard library",
        ),
        (
            manifest
                .replace("kind = \"library\"", "kind = \"stdlib\"")
                .replace(r#""math" ="#, r#""/math" ="#),
            "expected a library package",
        ),
        (
            manifest.replace(r#""math" ="#, r#""bridge" ="#),
            "duplicate package export",
        ),
        (
            manifest.replace("values.lang", "../outside.lang"),
            "inside the package",
        ),
        (
            manifest.replace("manifest_version = 1", "manifest_version = 9"),
            "manifest_version",
        ),
    ] {
        write(&math, "some.toml", &invalid);
        let output = cli(dir, &["check"]);
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&output.stderr).contains(expected));
    }
}

#[cfg(feature = "native")]
#[test]
fn cmake_rebuilds_one_output_across_package_and_program_changes() {
    use std::time::{Duration, SystemTime};

    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(
        dir,
        "some.toml",
        &format!("{PROJECT}\n[dependencies.extra]\npath = \"packages/extra\"\n"),
    );
    let bridge = dir.join("packages/bridge");
    write(&bridge, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &bridge,
        "api.lang",
        r#"extern "C" fn sample_answer() -> i64 model { model_unknown::<i64>() }
        export fn answer() -> i64 { unsafe { sample_answer() } }"#,
    );
    write(
        &bridge,
        "CMakeLists.txt",
        r#"
        some_add_c_shim(bridge bridge.c)
        target_compile_definitions(bridge PRIVATE WITH_EXTRA=$<TARGET_EXISTS:extra>)
        file(GENERATE OUTPUT "${CMAKE_CURRENT_SOURCE_DIR}/products.txt"
             CONTENT "$<TARGET_OBJECTS:bridge>\n$<TARGET_FILE:some_program>\n"
             CONDITION "$<CONFIG:Debug>")
        "#,
    );
    write(
        &bridge,
        "bridge.c",
        "int64_t sample_answer(void) { return WITH_EXTRA; }",
    );
    let extra = dir.join("packages/extra");
    write(
        &extra,
        "some.toml",
        &format!("{LIBRARY}{NATIVE_TARGETS}").replace("bridge", "extra"),
    );
    write(&extra, "api.lang", "export fn extra() -> void {}");
    write(&extra, "CMakeLists.txt", "add_library(extra INTERFACE)");
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge; fn main() -> void { out::write_i64(answer()); }",
    );
    write(
        dir,
        "other.lang",
        "import /fmt/raw as out; import bridge; import extra; fn main() -> void { out::write_i64(answer()); }",
    );

    let build = |entry| {
        success(cli(dir, &["build", "--entry", entry, "-o", "app"]));
        success(Command::new(dir.join("app")).output().unwrap())
    };
    assert_eq!(build("app"), b"0");
    // Force a stale timestamp decision even on hosts with subsecond Make.
    let future = SystemTime::now() + Duration::from_secs(60);
    let products = fs::read_to_string(bridge.join("products.txt")).unwrap();
    let (object, executable) = products.trim_end().split_once('\n').unwrap();
    let set_future = |path| fs::File::open(path).unwrap().set_modified(future).unwrap();
    if Path::new(executable).is_file() {
        set_future(executable);
    }
    let modified = || fs::metadata(object).unwrap().modified().unwrap();
    let cached = modified();
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge; fn main() -> void { out::write_i64(answer() + 2); }",
    );
    assert_eq!(build("app"), b"2");
    assert_eq!(modified(), cached);
    // Ninja can legitimately rebuild an object when its timestamp changes.
    // Check cache reuse above before manipulating the object itself.
    set_future(object);
    assert_eq!(build("other"), b"1");
    assert_eq!(build("app"), b"2");
    set_future(object);
    write(
        &bridge,
        "bridge.c",
        "int64_t sample_answer(void) { return 3; }",
    );
    assert_eq!(build("app"), b"5");

    // Changing only the generated ABI must recheck the C prototype.
    write(
        &bridge,
        "api.lang",
        r#"extern "C" fn sample_answer() -> i32 model { model_unknown::<i32>() }
        export fn answer() -> i64 { unsafe { sample_answer() as i64 } }"#,
    );
    let mismatch = cli(dir, &["build", "-o", "app"]);
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("conflicting types"));
    assert_eq!(
        success(Command::new(dir.join("app")).output().unwrap()),
        b"5"
    );
}

#[cfg(feature = "native")]
#[test]
fn cmake_switches_package_prefix_for_the_same_output() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    write(dir, "some.toml", PROJECT);
    write(
        dir,
        "src/app.lang",
        "import /fmt/raw as out; import bridge; fn main() -> void { out::write_i64(answer()); }",
    );
    let bridge = dir.join("packages/bridge");
    write(&bridge, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &bridge,
        "api.lang",
        r#"extern "C" fn sample_answer() -> i64 model { model_unknown::<i64>() }
        export fn answer() -> i64 { unsafe { sample_answer() } }"#,
    );
    write(
        &bridge,
        "CMakeLists.txt",
        r#"
        find_package(SomeFixture CONFIG REQUIRED)
        some_add_c_shim(bridge bridge.c)
        target_compile_definitions(bridge PRIVATE ANSWER=${SomeFixture_VALUE})
        "#,
    );
    write(
        &bridge,
        "bridge.c",
        "int64_t sample_answer(void) { return ANSWER; }",
    );
    for value in ["1", "2"] {
        write(
            &dir.join(value),
            "SomeFixtureConfig.cmake",
            &format!("set(SomeFixture_VALUE {value})"),
        );
    }
    for value in ["1", "2", "1"] {
        success(
            Command::new(env!("CARGO_BIN_EXE_some-lang"))
                .current_dir(dir)
                .env_remove("SOME_LANG_TARGET")
                .env("CMAKE_PREFIX_PATH", dir.join(value))
                .args(["build", "-o", "app"])
                .output()
                .unwrap(),
        );
        assert_eq!(
            success(Command::new(dir.join("app")).output().unwrap()),
            value.as_bytes()
        );
    }
}

#[cfg(feature = "native")]
#[test]
fn cmake_links_transitive_cpp_and_shared_libraries_for_the_selected_target() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().join("native project");
    write(&dir, "some.toml", PROJECT);
    write(
        &dir,
        "src/app.lang",
        r#"import /fmt/raw as out;
        import bridge as b;
        fn main() -> void { let t = spawn(b::answer); out::write_i64(join(move t) as i64); }"#,
    );
    write(&dir, "other.lang", "fn main() -> void {}");
    let lib = dir.join("packages/bridge");
    write(&lib, "some.toml", &format!("{LIBRARY}{NATIVE_TARGETS}"));
    write(
        &lib,
        "api.lang",
        r#"extern "C" fn sample_answer() -> i32 model { model_unknown::<i32>() }
        export fn answer() -> i32 { unsafe { sample_answer() } }"#,
    );
    // An entry that never imports the package can build before its CMake project exists.
    success(cli(&dir, &["build", "--entry", "other"]));
    success(cli(&dir, &["build", "--emit-llvm"]));
    assert!(dir.join("build/app.ll").is_file());

    write(
        &lib,
        "CMakeLists.txt",
        r#"
        add_library(leaf SHARED leaf.cpp)
        add_library(backend STATIC backend.cpp)
        target_link_libraries(backend PRIVATE leaf)
        some_add_c_shim(bridge bridge.c)
        target_link_libraries(bridge PRIVATE backend)
    "#,
    );
    write(&lib, "leaf.cpp", "int count() { return 42; }");
    write(
        &lib,
        "backend.cpp",
        r#"#include <string>
        int count();
        extern "C" int answer() { return static_cast<int>(std::string(count(), 'x').size()); }
    "#,
    );
    write(
        &lib,
        "bridge.c",
        "int answer(void); int32_t sample_answer(void) { return answer(); }",
    );
    let run = || success(Command::new(dir.join("build/app")).output().unwrap());
    success(cli(&dir.join("src"), &["build"]));
    assert_eq!(run(), b"42");
    let collision = cli(&dir, &["build", "-o", "packages/bridge/bridge.c"]);
    assert!(!collision.status.success());
    assert!(String::from_utf8_lossy(&collision.stderr).contains("overwrite C shim"));

    let (triple, arch) = if cfg!(target_os = "linux") {
        ("x86_64-unknown-linux-gnu", "x86_64")
    } else if cfg!(target_arch = "aarch64") {
        ("x86_64-apple-darwin", "x86_64")
    } else {
        ("aarch64-apple-darwin", "arm64")
    };
    let os = std::env::consts::OS;
    let condition = format!("\n[[native.cmake]]\npath = \"cross/CMakeLists.txt\"\ntarget = \"arch_check\"\nwhen = {{ os = [\"{os}\"], arch = [\"{arch}\"] }}\n");
    write(
        &lib,
        "some.toml",
        &format!("{LIBRARY}{NATIVE_TARGETS}{condition}"),
    );
    let missing = cli(&dir, &["build", "--target", triple, "-o", "cross-app"]);
    assert!(String::from_utf8_lossy(&missing.stderr).contains("cross/CMakeLists.txt"));
    write(
        &lib,
        "cross/CMakeLists.txt",
        "add_library(arch_check INTERFACE)",
    );
    success(cli(&dir, &["build", "--target", triple, "-o", "cross-app"]));
    use object::Object;
    let bytes = fs::read(dir.join("cross-app")).unwrap();
    let executable = object::File::parse(bytes.as_slice()).unwrap();
    let architecture = match arch {
        "arm64" => object::Architecture::Aarch64,
        _ => object::Architecture::X86_64,
    };
    assert_eq!(executable.architecture(), architecture);
    write(&lib, "bridge.c", "double sample_answer(void) { return 0; }");
    let mismatch = cli(&dir, &["build"]);
    assert!(!mismatch.status.success());
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("conflicting types"));
    assert_eq!(run(), b"42");
    write(
        &lib,
        "bridge.c",
        "int32_t sample_answer(void) { return 21; }",
    );
    success(cli(&dir, &["build"]));
    assert_eq!(run(), b"21");
}

#[test]
fn owned_operations_allow_receiver_package_impls_and_reject_downstream_impls() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(root, "some.toml", PROJECT);
    write(root, "packages/bridge/some.toml", LIBRARY);
    write(
        root,
        "packages/bridge/model.lang",
        r#"
        export struct Cursor { position: i64; }
        impl !Copy for Cursor;
    "#,
    );
    write(
        root,
        "packages/bridge/api.lang",
        r#"
        export import ./model;
        impl clone(value: &Cursor) -> Cursor { Cursor { position: (*value).position } }
    "#,
    );
    write(
        root,
        "src/app.lang",
        r#"
        import /fmt/raw as out;
        import bridge;
        fn main() -> void {
            let cursor = Cursor { position: 17 };
            let second = cursor.clone();
            out::write_i64(second.position);
        }
    "#,
    );
    assert_eq!(success(cli(root, &["run"])), b"17");

    write(root, "packages/bridge/api.lang", "export import ./model;");
    write(
        root,
        "src/app.lang",
        r#"
        import bridge as b;
        impl clone(value: &b::Cursor) -> b::Cursor { b::Cursor { position: (*value).position } }
        fn main() -> void {}
    "#,
    );
    let output = cli(root, &["check"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("package"),
        "{output:?}"
    );

    write(
        root,
        "src/app.lang",
        "import bridge as b; unsafe impl Send for b::Cursor; fn main() -> void {}",
    );
    let output = cli(root, &["check"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("receiver's package"),
        "{output:?}"
    );
}
