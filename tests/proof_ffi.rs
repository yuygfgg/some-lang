//! The prover sees the C ABI and the selected Lean shadows. The runtime calls C.

use std::fs;
use std::path::Path;
use std::process::Command;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

// Reopen just the proof as an editor would. The checked sibling cache
// must supply the selected implementations and their certificates.
fn reopen(dir: &Path) {
    let output = Command::new(Path::new(env!("SOME_LEAN_SYSROOT")).join("bin/lean"))
        .current_dir(dir)
        .env("LEAN_PATH", env!("SOME_LEAN_MODULES"))
        .env("LEAN_NUM_THREADS", "1")
        .arg("main.lean")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

fn proof(preamble: &str) -> String {
    format!(
        "import SomeLang\n{preamble}\nsome_lang assertions\n\
         open SomeLang SomeLang.Proof\n\
         theorem main.program.assertion_ok_proof : main.program.assertion_ok := by some_auto\n"
    )
}

fn program(source: &str, preamble: &str) -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    fs::write(
        temp.path().join("main.lang"),
        format!("{source}\nprove {{ holds main#ok; }}\n"),
    )
    .unwrap();
    fs::write(temp.path().join("main.lean"), proof(preamble)).unwrap();
    temp
}

const MILLIS: &str = r#"
def millis (seconds : UInt32) : UInt64 := seconds.toUInt64 * 1000
some_lang refine "device::interval_ms" using millis
"#;

const DEVICE: &str = r#"export extern "C" fn interval_ms(seconds: u32) -> u64 no_park;"#;
const DEVICE_SHADOW: &str = r#"import SomeLang
def deviceMillis (seconds : UInt32) : UInt64 := seconds.toUInt64 * 1000
some_lang refine "interval_ms" using deviceMillis
"#;

fn device(preamble: &str) -> tempfile::TempDir {
    let temp = program(
        r#"import ./device as hw;
        extern "C" fn noise() -> i32;
        fn main() -> void {
            let _ = unsafe { noise() };
            #ok assert unsafe { hw::interval_ms(3) } == 3000;
        }"#,
        preamble,
    );
    fs::write(temp.path().join("device.lang"), DEVICE).unwrap();
    temp
}

#[test]
fn list_reports_assumptions_and_execution_calls_the_shim_once() {
    let temp = device(MILLIS);
    let dir = temp.path();
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(list.contains("interval_ms (trusted: millis)"), "{list}");
    assert!(list.contains("noise (unconstrained)"), "{list}");
    assert!(
        list.contains("declared  main.program.assertion_ok_proof"),
        "{list}"
    );

    // Only the real implementation prints this byte.
    fs::write(
        dir.join("device.c"),
        r#"#include <stdint.h>
        #include <stdio.h>
        int32_t noise(void) { return -1; }
        uint64_t interval_ms(uint32_t seconds) {
            putchar('C');
            fflush(stdout);
            return (uint64_t)seconds * 1000;
        }"#,
    )
    .unwrap();
    let run = cli(
        dir,
        &[
            "run",
            "--interpreter",
            "rust",
            "main.lang",
            "--c-shim",
            "device.c",
        ],
    );
    assert_eq!(accept(run), "C");
    #[cfg(feature = "native")]
    {
        accept(cli(dir, &["build", "main.lang", "--c-shim", "device.c"]));
        assert_eq!(
            accept(Command::new(dir.join("main")).output().unwrap()),
            "C"
        );
    }
}

#[cfg(feature = "native")]
#[test]
fn debug_builds_check_a_proved_assertion_against_the_actual_foreign_result() {
    let temp = device(MILLIS);
    let dir = temp.path();
    // The proof uses 1000. This shim deliberately disagrees with its shadow.
    fs::write(
        dir.join("device.c"),
        r#"#include <stdint.h>
        int32_t noise(void) { return 0; }
        uint64_t interval_ms(uint32_t seconds) { return (uint64_t)seconds * 1001; }"#,
    )
    .unwrap();
    for opt in ["-O0", "-O2"] {
        accept(cli(dir, &["build", "-g", opt, "--emit-llvm", "main.lang"]));
        let ir = fs::read_to_string(dir.join("main.ll")).unwrap();
        assert!(!ir.contains("@llvm.assume("));
        assert!(ir.contains("proof assertion failed"));
        accept(cli(
            dir,
            &["build", "-g", opt, "main.lang", "--c-shim", "device.c"],
        ));
        let out = Command::new(dir.join("main")).output().unwrap();
        assert_eq!(out.status.code(), Some(3), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("proof assertion failed"));
    }
}

#[test]
fn refinements_must_select_one_declaration_with_its_exact_abi() {
    for (preamble, message) in [
        (
            MILLIS.replace("UInt32", "UInt16"),
            "refinement millis for 'interval_ms' has type",
        ),
        (
            MILLIS.replace("device::interval_ms", "missing"),
            "unknown foreign function 'missing'",
        ),
        (
            format!("{MILLIS}\nsome_lang refine \"interval_ms\" using millis"),
            "conflicting refinements for foreign function 'interval_ms'",
        ),
    ] {
        let temp = device(&preamble);
        reject(cli(temp.path(), &["check", "main.lang"]), "P002", message);
    }
}

#[test]
fn ownership_models_cannot_fix_or_correlate_external_replies() {
    let check = |body: &str| {
        let source = format!(
            r#"extern "C" fn read_num() -> i32 model {{ 42 }}
            fn main() -> void {{
                let n = unsafe {{ read_num() }};
                {body}
            }}"#
        );
        let temp = program(&source, "");
        cli(temp.path(), &["check", "main.lang"])
    };
    accept(check("if (n > 0) { #ok assert n >= 0; }"));
    // Calls precede the assertion. Possible blocking cannot explain failure.
    for body in [
        "#ok assert n == 42;",
        "let next = unsafe { read_num() }; #ok assert n == next;",
    ] {
        reject(check(body), "P002", "assertionFailed");
    }
}

#[test]
fn no_park_does_not_guarantee_completion_inside_a_visit() {
    let temp = program(
        r#"extern "C" fn wait_external() -> void no_park;
        fn main() -> void { #ok assert { unsafe { wait_external(); } true }; }"#,
        "",
    );
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "must also finish",
    );
}

#[test]
fn unconstrained_float_replies_are_valid_for_either_word_size() {
    for ty in ["f32", "f64"] {
        let temp = program(
            &format!(
                r#"extern "C" fn measurement() -> {ty};
                fn main() -> void {{
                    let _ = unsafe {{ measurement() }};
                    #ok assert true;
                }}"#,
            ),
            "",
        );
        accept(cli(temp.path(), &["check", "main.lang"]));
    }
}

#[test]
fn foreign_writes_are_confined_to_the_borrowed_slice() {
    let unrefined = program(
        r#"extern "C" fn fill(dst: &mut [u8]) -> void;
        fn main() -> void {
            let @dst: [u8; 2] = [1, 2];
            unsafe { fill(&mut dst[1..]); }
            #ok assert dst[0] == 1;
        }"#,
        "",
    );
    accept(cli(unrefined.path(), &["check", "main.lang"]));

    let source = r#"extern "C" fn mark(dst: &mut [u8]) -> i32;
        fn main() -> void {
            let @dst: [u8; 3] = [1, 2, 3];
            let n = unsafe { mark(&mut dst[1..]) };
            #ok assert n == 1 && dst[0] == 1 && dst[1] == 65 && dst[2] == 3;
        }"#;
    let shadow = r#"
def mark : SomeLang.FFI.Shadow [.bytes true] (.int .i32) where
  run input _ := match input.args with
    | [.bytes (_ :: _)] => .ret (.int 1) [(0, [65])]
    | _ => .ret (.int (-1))
some_lang refine "mark" using mark"#;
    let good = program(source, shadow);
    accept(cli(good.path(), &["check", "main.lang"]));
    let shared = program(
        &source.replace("&mut ", "&"),
        &shadow.replace("bytes true", "bytes false"),
    );
    // The adapter stops before the marker when the shadow writes to a
    // shared buffer or supplies more bytes than the destination can hold.
    accept(cli(shared.path(), &["check", "main.lang"]));
    let oversized = shadow.replace("[65]", "[65, 66, 67]");
    let too_long = program(source, &oversized);
    accept(cli(too_long.path(), &["check", "main.lang"]));

    // Moving that same call into the expression requires a result.
    let inside = program(
        r#"extern "C" fn mark(dst: &mut [u8]) -> i32;
        fn main() -> void {
            let @dst: [u8; 3] = [1, 2, 3];
            #ok assert unsafe { mark(&mut dst[1..]) } == 1;
        }"#,
        &oversized,
    );
    reject(
        cli(inside.path(), &["check", "main.lang"]),
        "P002",
        "invalid foreign shadow",
    );
}

#[test]
fn callback_writes_back_its_capture_and_returns_to_the_shadow() {
    let temp = program(
        r#"extern "C" fn visit(f: fn(i64) -> i64) -> i64;
        fn main() -> void {
            let @sum = 0;
            #ok assert {
                let n = unsafe { visit(|x| with (p = &mut sum) { *p += x; *p }) };
                sum == 5 && n == 6
            };
        }"#,
        r#"
def visit : SomeLang.FFI.Shadow [.callback [.int .i64] (.int .i64)] (.int .i64) where
  run input _ := match input.results with
    | [] => .call 0 [.int 5]
    | [.int n] => .ret (.int (n + 1))
    | _ => .invalid
some_lang refine "visit" using visit"#,
    );
    accept(cli(temp.path(), &["check", "main.lang"]));
}

#[test]
fn opaque_handles_retain_identity_across_calls() {
    let temp = program(
        r#"extern "C" type Counter;
        extern "C" fn open_counter() -> Counter;
        extern "C" fn peek(c: Counter) -> u32;
        fn main() -> void {
            let c = unsafe { open_counter() };
            #ok assert !ffi_is_null(c) && unsafe { peek(c) } == 9;
        }"#,
        r#"
def openCounter : SomeLang.FFI.Handle := ⟨9⟩
def peek (c : SomeLang.FFI.Handle) : UInt32 := c.id.toUInt32
some_lang refine "open_counter" using openCounter
some_lang refine "peek" using peek"#,
    );
    accept(cli(temp.path(), &["check", "main.lang"]));
}

#[test]
fn the_os_binding_automatically_supplies_its_process_shadow() {
    let temp = program(
        "import /os as os; fn main() -> void { #ok assert os::pid() == os::pid(); }",
        "",
    );
    let list = accept(cli(temp.path(), &["proof", "list", "main.lang"]));
    assert!(list.contains("some_os_pid (trusted:"), "{list}");
    accept(cli(temp.path(), &["check", "main.lang"]));
    let cached = proofs::configured(temp.path(), &["check", "main.lang"], |cmd| {
        cmd.env("SOME_PROOF_TRACE", "1");
    });
    let log = String::from_utf8_lossy(&cached.stderr).into_owned();
    accept(cached);
    assert!(log.contains("proof: reused "), "{log}");
    reopen(temp.path());

    // An entry override also changes the proposition when the assertion
    // source and the proof file stay byte-for-byte identical.
    let shadow = temp.path().join("main.ffi.lean");
    fs::write(
        &shadow,
        r#"import SomeLang
def anyProcess : SomeLang.FFI.Shadow [] (.int .u32) := .unknown
some_lang refine "some_os_pid" using anyProcess
"#,
    )
    .unwrap();
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "assertionFailed",
    );
    fs::remove_file(&shadow).unwrap();

    // A caller can remove an SDK assumption without editing the SDK.
    fs::write(
        temp.path().join("main.lean"),
        proof(
            r#"def anyPid : SomeLang.FFI.Shadow [] (.int .u32) := .unknown
some_lang refine "some_os_pid" using anyPid"#,
        ),
    )
    .unwrap();
    let list = accept(cli(temp.path(), &["proof", "list", "main.lang"]));
    assert!(list.contains("some_os_pid (unconstrained)"), "{list}");
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "assertionFailed",
    );
}

#[test]
fn selecting_a_foreign_graph_exposes_its_mir_without_executing_c() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("input.lang"),
        r#"extern "C" fn reply() -> i32;
           fn read() -> i32 { unsafe { reply() } }"#,
    )
    .unwrap();
    fs::write(
        dir.join("inspect.lean"),
        r#"import SomeLang
some_lang program from "input.lang" function "read"
#guard program.bodies.any fun b => b.blocks.any fun block =>
  match block.term with
  | .external decl => decl.symbol == "reply"
  | _ => false
"#,
    )
    .unwrap();
    accept(cli(dir, &["check", "inspect.lean"]));
}

#[test]
fn clock_and_write_shadows_keep_their_bounds_visible_to_proofs() {
    let temp = program(
        r#"import /time as time;
        fn main() -> void {
            let start = time::now();
            let n = time::elapsed_ns(start);
            #ok assert n >= 0;
        }"#,
        "",
    );
    accept(cli(temp.path(), &["check", "main.lang"]));
    let source = r#"import /io/bytes as io;
        fn main() -> void {
            let n = io::some_async_fd_write(1, "hello");
            #ok assert n <= 5;
        }"#;
    let temp = program(source, "");
    accept(cli(temp.path(), &["check", "main.lang"]));
    reopen(temp.path());
    fs::write(
        temp.path().join("main.lang"),
        format!(
            "{}\nprove {{ holds main#ok; }}\n",
            source.replace("<=", "==")
        ),
    )
    .unwrap();
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "assertionFailed",
    );
}

#[test]
fn the_generated_proof_of_a_short_read_preserves_the_remaining_bytes() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        r#"import /io as io;
        fn main() -> void {
            let @buf: [u8; 2] = [7, 8];
            match (io::read(io::stdin(), &mut buf[..])) {
                Result::Ok(n) => { #ok assert n <= 2 && (n == 2 || buf[1] == 8); },
                Result::Err(_) => {},
            };
        }
        prove { holds main#ok; }"#,
    )
    .unwrap();
    accept(cli(dir, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(dir.join("main.lean")).unwrap();
    assert!(template.contains("sl_std_fd_read (trusted: SomeLang.FFI.IO.read) [declaration]"));
    assert!(!dir.join("main.ffi.lean").exists());
    accept(cli(dir, &["check", "main.lang"]));
}

#[test]
fn local_proofs_can_establish_lemmas_before_the_refinement_boundary() {
    let temp = device("");
    let dir = temp.path();
    // A helper can share the spelling of a generated theorem's prefix.
    let preamble = format!("theorem assertion_helper_proof : (1 : UInt32) = 1 := rfl\n{MILLIS}");
    fs::write(dir.join("main.lean"), proof(&preamble)).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    let late = proof("").replace(
        "some_lang assertions",
        &format!("some_lang assertions\n{MILLIS}"),
    );
    fs::write(dir.join("main.lean"), late).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "place refinements before",
    );
}

#[test]
fn library_commands_generate_conservative_shadows_without_an_entry() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("device.lang"), DEVICE).unwrap();
    let path = dir.join("device.ffi.lean");
    let preview = accept(cli(dir, &["proof", "show", "device.lang"]));
    assert!(preview.contains("interval_ms.shadow"), "{preview}");
    assert!(preview.contains(".unknown"), "{preview}");
    assert!(!path.exists());

    accept(cli(dir, &["proof", "init", "device.lang"]));
    assert!(!dir.join("device.lean").exists());
    let generated = fs::read_to_string(&path).unwrap();
    assert!(generated.contains("some_lang refine \"interval_ms\""));
    assert!(generated.contains("FFI.Shadow"));
    let list = accept(cli(dir, &["proof", "list", "device.lang"]));
    assert!(list.contains("interval_ms (unconstrained)"), "{list}");

    let custom = DEVICE_SHADOW.replace('\n', "\r\n");
    fs::write(&path, &custom).unwrap();
    let added = r#"extern "C" fn poll_data(dst: &mut [u8], notify: fn(u8) -> bool) -> i32;"#;
    fs::write(dir.join("device.lang"), format!("{DEVICE}\n{added}")).unwrap();
    accept(cli(dir, &["proof", "add", "device.lang"]));
    let updated = fs::read_to_string(&path).unwrap();
    let suffix = updated.strip_prefix(custom.as_str()).unwrap();
    assert!(suffix.contains("poll_data.shadow") && suffix.contains(".unknown"));
    assert!(!suffix.contains("interval_ms"));
    assert!(!suffix.replace("\r\n", "").contains('\n'));
    let list = accept(cli(dir, &["proof", "list", "device.lang"]));
    assert!(
        list.contains("interval_ms (trusted: deviceMillis)"),
        "{list}"
    );
    assert!(list.contains("poll_data (unconstrained)"), "{list}");
    accept(cli(dir, &["proof", "add", "device.lang"]));
    assert_eq!(fs::read_to_string(path).unwrap(), updated);
}

#[test]
fn an_existing_shadow_prevents_partial_init_and_a_stub_does_not_prove_a_result() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("device.lang"), DEVICE).unwrap();
    accept(cli(dir, &["proof", "init", "device.lang"]));
    fs::write(
        dir.join("main.lang"),
        "import ./device;
         fn main() -> void {
             let n = unsafe { interval_ms(3) };
             #ok assert n == 3000;
         }
         prove { holds main#ok; }",
    )
    .unwrap();
    reject(
        cli(dir, &["proof", "init", "main.lang"]),
        "P003",
        "proof add",
    );
    assert!(!dir.join("main.lean").exists());
    accept(cli(dir, &["proof", "add", "main.lang"]));
    // The return value is still unknown after both templates are complete.
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn a_caller_can_override_a_changed_library_shadow() {
    let temp = device("");
    let dir = temp.path();
    let shadow = dir.join("device.ffi.lean");
    fs::write(&shadow, DEVICE_SHADOW).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    // Only the implementation changes, with the same byte count and ABI.
    let changed = DEVICE_SHADOW.replace("1000", "1001");
    fs::write(&shadow, &changed).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");

    fs::write(dir.join("main.lean"), proof(MILLIS)).unwrap();
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(list.contains("interval_ms (trusted: millis)"), "{list}");
    accept(cli(dir, &["check", "main.lang"]));
    assert_eq!(fs::read_to_string(shadow).unwrap(), changed);
}

#[test]
fn entry_overrides_apply_to_assertions_in_every_module() {
    let temp = device("");
    let dir = temp.path();
    fs::write(
        dir.join("device.ffi.lean"),
        DEVICE_SHADOW.replace("1000", "1001"),
    )
    .unwrap();
    fs::write(
        dir.join("use.lang"),
        "import ./device as hw;
         export fn verify() -> void { #ok assert unsafe { hw::interval_ms(3) } == 3000; }
         prove { holds verify#ok; }",
    )
    .unwrap();
    fs::write(
        dir.join("main.lang"),
        "import ./use;
         fn main() -> void { verify(); #ok assert true; }
         prove { holds main#ok; }",
    )
    .unwrap();
    let overrides = format!("import SomeLang.FFI.Refine\n{MILLIS}");
    fs::write(dir.join("main.ffi.lean"), &overrides).unwrap();
    accept(cli(dir, &["check", "main.ffi.lean"]));
    accept(cli(dir, &["proof", "add", "main.lang"]));
    assert_eq!(
        fs::read_to_string(dir.join("main.ffi.lean")).unwrap(),
        overrides
    );
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(
        list.contains("interval_ms (trusted: deviceMillis)"),
        "{list}"
    );
    assert_eq!(
        list.matches("interval_ms (trusted: millis)").count(),
        3,
        "{list}"
    );
    accept(cli(dir, &["check", "main.lang"]));
    reopen(dir);
    fs::remove_file(dir.join("main.ffi.lean")).unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn a_library_shadow_must_belong_to_the_declaration_and_match_its_abi() {
    let temp = device("");
    let dir = temp.path();
    let shadow = dir.join("device.ffi.lean");
    fs::write(&shadow, DEVICE_SHADOW).unwrap();
    accept(cli(dir, &["check", "main.lang"]));
    // A cached proof module cannot mask a change to the declaration.
    fs::write(dir.join("device.lang"), DEVICE.replace("u32", "u16")).unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "for 'interval_ms' has type",
    );

    // The caller defines noise, but device.ffi.lean does not own it.
    fs::write(dir.join("device.lang"), DEVICE).unwrap();
    fs::write(
        &shadow,
        r#"import SomeLang
def noiseResult : Int32 := 0
some_lang refine "noise" using noiseResult
"#,
    )
    .unwrap();
    reject(
        cli(dir, &["check", "main.lang"]),
        "P002",
        "unknown foreign function 'noise'",
    );
}

#[test]
fn a_terminal_output_call_does_not_block_the_proof_or_disappear_at_run_time() {
    let temp = program(
        r#"import /fmt as fmt;
        fn main() -> void {
            let x = 42;
            #ok assert x == 42;
            @(fmt::println) { "done" };
        }"#,
        "",
    );
    let dir = temp.path();
    // This budget reaches the assertion, but cannot execute the formatter.
    fs::write(
        dir.join("main.lean"),
        proof("").replace("some_auto", "some_auto fuel 48"),
    )
    .unwrap();
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(!list.contains("assertion prefix"), "{list}");
    assert!(
        list.contains("declared  main.program.assertion_ok_proof"),
        "{list}"
    );
    assert!(list.contains("sl_std_fd_write (trusted:"), "{list}");
    assert_eq!(accept(cli(dir, &["run", "main.lang"])), "done\n");
    reopen(dir);
}

#[test]
fn a_slice_can_forget_an_unused_quotient_of_an_external_reply() {
    let temp = program(
        r#"extern "C" fn raw() -> i32;
        fn main() -> void {
            let x: i32 = 42;
            let y = unsafe { raw() };
            let _ = 42 / y;
            let _ = unsafe { raw() };
            #ok assert x == 42;
        }"#,
        "",
    );
    fs::write(
        temp.path().join("main.lean"),
        proof("").replace("some_auto", "mir_slice"),
    )
    .unwrap();
    accept(cli(temp.path(), &["check", "main.lang"]));
}

#[test]
fn a_later_shadow_can_read_a_discarded_reply() {
    // The caller discards the first result. The second shadow can still read it.
    let shadow = r#"
def first : Int32 := 7
def previous : SomeLang.FFI.Shadow [] (.int .i32) where
  run input _ := match input.history with
    | record :: _ => .ret record.result
    | [] => .invalid
some_lang refine "raw" using first
some_lang refine "last" using previous"#;
    let temp = program(
        r#"extern "C" fn raw() -> i32;
        extern "C" fn last() -> i32;
        fn main() -> void {
            let _ = unsafe { raw() };
            #ok assert unsafe { last() } == 7;
        }"#,
        shadow,
    );
    accept(cli(temp.path(), &["check", "main.lang"]));
    fs::write(
        temp.path().join("main.lean"),
        proof(&shadow.replace(":= 7", ":= 8")),
    )
    .unwrap();
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "assertionFailed",
    );
}

#[test]
fn a_stopping_shadow_matters_only_during_evaluation() {
    let shadow = r#"
def invalid : SomeLang.FFI.Shadow [] .unit where
  run _ _ := .invalid
some_lang refine "finish" using invalid"#;
    let check = |statements: &str, handler: &str| {
        let temp = program(
            &format!(
                r#"extern "C" fn finish() -> void;
                fn main() -> void {{ {statements} }}"#
            ),
            handler,
        );
        cli(temp.path(), &["check", "main.lang"])
    };
    accept(check("unsafe { finish(); } #ok assert false;", shadow));
    accept(check("#ok assert 1 < 2; unsafe { finish(); }", shadow));
    reject(
        check("#ok assert { unsafe { finish(); } true };", shadow),
        "P002",
        "invalid foreign shadow",
    );
    // Only one reply needs to reach the false assertion.
    let partial = shadow.replace(
        "run _ _ := .invalid",
        "run _ s := if s.flag then .invalid else .ret .unit",
    );
    reject(
        check("unsafe { finish(); } #ok assert false;", &partial),
        "P002",
        "assertionFailed",
    );
}

#[test]
fn a_call_cannot_hide_a_later_visit() {
    let temp = program(
        r#"extern "C" fn observe() -> void;
        fn main() -> void {
            let @n = 0;
            while (n < 2) {
                #ok assert n == 0;
                unsafe { observe(); }
                n += 1;
            }
        }"#,
        "",
    );
    reject(
        cli(temp.path(), &["check", "main.lang"]),
        "P002",
        "assertionFailed",
    );
}

#[test]
fn a_wider_c_callback_signature_keeps_the_never_returning_target() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.lang"),
        r#"extern "C" fn visit(f: fn() -> i64) -> void model { let _ = f(); }
        fn stop() -> never { #ok assert false; abort() }
        prove { holds stop#ok; }
        fn main() -> void {
            let f: fn() -> never = stop;
            unsafe { visit(move f); }
        }"#,
    )
    .unwrap();
    // Only the C parameter has the wider type. The last call can visit stop.
    let list = accept(cli(dir, &["proof", "list", "main.lang"]));
    assert!(!list.contains("assertion prefix"), "{list}");
    accept(cli(dir, &["proof", "add", "main.lang"]));
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
    fs::write(
        dir.join("main.lean"),
        r#"import SomeLang
open SomeLang SomeLang.Proof
def once : FFI.Shadow [.callback [] (.int .i64)] .unit where
  run input _ := match input.results with
    | [] => .call 0 []
    | _ => .ret .unit
some_lang refine "visit" using once
some_lang assertions
theorem stop.program.assertion_ok_proof : stop.program.assertion_ok := by some_auto
"#,
    )
    .unwrap();
    reject(cli(dir, &["check", "main.lang"]), "P002", "assertionFailed");
}

#[test]
fn record_templates_keep_nominal_types_fields_array_lengths_and_borrows() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = r#"
        extern "C" struct Packet { coords: [Point; 2]; ready: bool; }
        extern "C" struct Point { x: f32; y: f32; }
        export extern "C" fn sample(p: &Packet, out: &mut [Point], n: &mut usize,
            rows: &[[i16; 3]], visit: fn(Point) -> Point) -> Packet;
    "#;
    let path = dir.join("sensor.lang");
    fs::write(&path, source).unwrap();
    accept(cli(dir, &["proof", "init", "sensor.lang"]));
    let shadow = fs::read_to_string(dir.join("sensor.ffi.lean")).unwrap();
    for text in [
        ".ref false (.record \"Packet\"",
        "(\"coords\", (.array (.record \"Point\"",
        ".slice true (.record \"Point\"",
        ".ref true (.int .usize)",
        ".slice false (.array (.int .i16) 3)",
        ".callback [(.record \"Point\"",
    ] {
        assert!(shadow.contains(text), "{shadow}");
    }
    accept(cli(dir, &["check", "sensor.ffi.lean"]));
    for changed in [
        source.replace("Point", "Other"),
        source.replace("x: f32; y: f32;", "y: f32; x: f32;"),
        source.replace("Point; 2", "Point; 3"),
        source.replace("&mut usize", "&usize"),
    ] {
        fs::write(&path, changed).unwrap();
        reject(
            cli(dir, &["check", "sensor.ffi.lean"]),
            "P002",
            "for 'sample' has type",
        );
    }
}

#[test]
fn record_results_and_typed_updates_preserve_borrowed_storage() {
    let source = r#"
        extern "C" struct Point { x: i32; y: i32; }
        extern "C" struct Segment { ends: [Point; 2]; }
        extern "C" fn paint(s: Segment, origin: &Point, points: &mut [Point], n: &mut i32) -> Segment;
        fn main() -> void {
            let a = Point { x: 1, y: 2 };
            let b = Point { x: 3, y: 4 };
            let @ps = [a, b, a];
            let @count: i32 = 0;
            #ok assert {
                let line = unsafe { paint(Segment { ends: [a,b] }, &b, &mut ps[1..], &mut count) };
                count == 1 && ps[0].x == 1 && ps[1].y == 9 && ps[2].x == 1 &&
                    line.ends[0].x == 3 && line.ends[1].y == 2
            };
        }
    "#;
    let spec = r#"
open SomeLang.FFI
def point : Scalar := .record "Point" [("x", .int .i32), ("y", .int .i32)]
def segment : Scalar := .record "Segment" [("ends", .array point 2)]
def paint : Shadow [.scalar segment, .ref false point, .slice true point, .ref true (.int .i32)] segment where
  run input _ := match input.args with
    | [.record [.array [a, b]], .record [.int 3, .int 4], .slice [_, _], .int 0] =>
      .ret (.record [.array [b, a]]) (updates := [(2, .slice [.record [.int 7, .int 9]]), (3, .int 1)])
    | _ => .invalid
some_lang refine "paint" using paint"#;
    let temp = program(source, spec);
    accept(cli(temp.path(), &["check", "main.lang"]));
    reopen(temp.path());
}

#[test]
fn record_callbacks_return_snapshots_to_the_next_interaction() {
    let temp = program(
        r#"
        extern "C" struct Pair { a: i32; b: i32; }
        extern "C" fn visit(slot: &mut Pair, f: fn(Pair) -> Pair) -> Pair;
        fn main() -> void {
            let @slot = Pair { a: 7, b: 11 };
            #ok assert {
                let result = unsafe { visit(&mut slot, |p: Pair| Pair { a: p.b, b: p.a }) };
                result.a == 11 && result.b == 7 && slot.a == 3 && slot.b == 4
            };
        }"#,
        r#"
open SomeLang.FFI
def pair : Scalar := .record "Pair" [("a", .int .i32), ("b", .int .i32)]
def visit : Shadow [.ref true pair, .callback [pair] pair] pair where
  run input _ := match input.args, input.results with
    | [p, .callback], [] =>
      .call 1 [p] (updates := [(0, .record [.int 1, .int 2])])
    | [.record [.int 1, .int 2], .callback], [p] =>
      .ret p (updates := [(0, .record [.int 3, .int 4])])
    | _, _ => .invalid
some_lang refine "visit" using visit"#,
    );
    accept(cli(temp.path(), &["check", "main.lang"]));
}

#[test]
fn record_writes_reject_wrong_shapes_ranges_permissions_and_lengths() {
    let source = r#"
        extern "C" struct Block { items: [u8; 2]; }
        extern "C" fn fill(dst: &mut [Block]) -> bool;
        fn main() -> void {
            let @blocks = [Block { items: [1, 2] }];
            #ok assert unsafe { fill(&mut blocks[..]) };
        }"#;
    let spec = r#"
open SomeLang.FFI
def blockType : Scalar := .record "Block" [("items", .array (.int .u8) 2)]
def fill : Shadow [.slice true blockType] .bool where
  run _ _ := .ret (.bool true) (updates := [(0, .slice [VALUES])])
some_lang refine "fill" using fill"#;
    let valid = ".record [.array [.int 5, .int 8]]";
    for (src, shadow) in [
        (
            source.to_owned(),
            spec.replace("VALUES", ".record [.array [.int 5]]"),
        ),
        (
            source.to_owned(),
            spec.replace("VALUES", ".record [.array [.int 256, .int 8]]"),
        ),
        (
            source.to_owned(),
            spec.replace("VALUES", &format!("{valid}, {valid}")),
        ),
        (
            source.replace("&mut ", "&"),
            spec.replace("VALUES", valid)
                .replace(".slice true", ".slice false"),
        ),
    ] {
        let temp = program(&src, &shadow);
        reject(
            cli(temp.path(), &["check", "main.lang"]),
            "P002",
            "invalid foreign shadow",
        );
    }
}

#[test]
fn unknown_record_effects_are_independent_and_confined_to_the_borrow() {
    let source = r#"
        extern "C" struct Pair { a: i32; b: i32; }
        extern "C" fn update(dst: &mut [Pair]) -> Pair;
        fn main() -> void {
            let p = Pair { a: 1, b: 2 };
            let @ps = [p, p];
            let result = unsafe { update(&mut ps[1..]) };
            #ok assert CONDITION;
        }"#;
    let check = |condition: &str| {
        let temp = program(&source.replace("CONDITION", condition), "");
        cli(temp.path(), &["check", "main.lang"])
    };
    accept(check("ps[0].a == 1"));
    for condition in ["result.a == result.b", "ps[1].a == result.a"] {
        reject(check(condition), "P002", "assertionFailed");
    }
}
