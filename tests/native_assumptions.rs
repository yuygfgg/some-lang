#![cfg(feature = "native")]

use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::native::{build, BuildOptions};

#[path = "support/native.rs"]
mod native;

// Each claim is also statically provable, so the control can omit it without
// changing the program. Keep the selections dynamic even under optimization.
const SOURCE: &str = r#"
    import /os as os;

    fn pair(a: &mut [i64], i: usize, j: usize) -> void {
        if (i >= j) { return; }
        let x = &mut a[i];
        let y = unsafe { assume_disjoint(x, &mut a[j]) };
        *x += 10;
        *y += 20;
    }

    fn triple(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
        if (i >= j || j >= k) { return; }
        let x = &mut a[i];
        let y = &mut a[j];
        let z = unsafe { assume_disjoint(x, y, &mut a[k]) };
        *x += 10;
        *y += 20;
        *z += 30;
    }

    fn split(a: &mut [i64], k: usize) -> void {
        let first = &mut a[..k];
        let last = unsafe { assume_disjoint(first, &mut a[k..]) };
        first[0] += last[0];
    }

    fn update(@a: Array<i64>, i: usize) -> i64 {
        let s = &mut a[..];
        let z = unsafe { assume_target(a, &mut s[i]) };
        *z += 100;
        a[i]
    }

    fn initialized(@a: Array<i64>, i: usize, j: usize) -> i64 {
        if (i == j) { return 0; }
        let check = unsafe { assume_initialized(&a[i]) };
        if (*check == 0) { abort(); }
        let first = move a[i];
        let read = unsafe { assume_initialized(a[j]) };
        let item = unsafe { assume_initialized(&mut a[j]) };
        *item += 1;
        let last = unsafe { assume_initialized(move a[j]) };
        first + read + last
    }

    fn separate(@a: Array<i64>, i: usize, j: usize) -> i64 {
        if (i == j) { return 0; }
        let x = &mut a[i];
        let read = unsafe { assume_disjoint(x, a[j]) };
        let last = unsafe { assume_disjoint(x, move a[j]) };
        *x + read + last
    }

    fn tail(@a: Array<i64>, i: usize) -> i64 {
        let s = &mut a[..];
        let rest = unsafe { assume_target(a, &mut s[i..]) };
        rest[0] += 3;
        a[i]
    }

    fn combined(@a: Array<i64>, i: usize, j: usize, k: usize) -> i64 {
        if (i >= j || j >= k) { return 0; }
        let x = &mut a[i];
        let y = move a[j];
        let z = unsafe { assume_disjoint(x, assume_initialized(move a[k])) };
        *x + y + z
    }

    fn main() -> void {
        let i = os::cpu_count() % 2;
        let @items: [i64; 4] = [1, 2, 3, 4];
        pair(&mut items[..], i, i + 2);
        #pair assert items[i] == 11 + i as i64 && items[i + 2] == 23 + i as i64;
        let @three: [i64; 4] = [1, 2, 3, 4];
        triple(&mut three[..], i, i + 1, i + 2);
        #triple assert three[i] == 11 + i as i64 && three[i + 1] == 22 + i as i64 && three[i + 2] == 33 + i as i64;
        let @other: [i64; 4] = [1, 2, 3, 4];
        split(&mut other[..], i + 1);
        #split assert other[0] == 3 + i as i64;
        #initialized assert initialized([5, 6], i, 1 - i) == 18 - i as i64;
        #separate assert separate([5, 6], i, 1 - i) == 17 - i as i64;
        #tail assert tail([5, 6], i) == 8 + i as i64;
        #target assert update([5, 6], i) == 105 + i as i64;
        #both assert combined([2, 3, 4, 5], i, i + 1, i + 2) == 9 + 3 * i as i64;
    }
"#;

fn checked(source: &str) -> CheckedProgram {
    let program = compile_source("assumptions.lang", source).unwrap();
    check_main(program, &Default::default()).unwrap()
}

fn instructions(program: &CheckedProgram, optimize: bool) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("assumptions.ll");
    build(
        program,
        &path,
        BuildOptions {
            optimize,
            emit_llvm: true,
            ..Default::default()
        },
    )
    .unwrap();
    let ir = std::fs::read_to_string(path).unwrap();
    // Compare generated code on this target, excluding the runtime, LLVM
    // metadata, and declarations that can vary between builds.
    let mut instructions = Vec::new();
    for function in ir.split("\ndefine ").skip(1) {
        let (signature, body) = function.split_once('\n').unwrap();
        if !["@sl_body_", "@sl_native_", "@sl_scalar_"]
            .iter()
            .any(|name| signature.contains(name))
        {
            continue;
        }
        let body = body.split_once("\n}").unwrap().0;
        for line in body.lines().filter(|line| line.starts_with("  ")) {
            let code = line.split_once(", !").map_or(line, |(code, _)| code);
            instructions.push(code.to_owned());
        }
    }
    assert!(!instructions.is_empty());
    instructions
}

#[test]
fn dynamic_layout_and_owner_selection_work_in_both_profiles() {
    for source in [
        include_str!("fixtures/borrow_assumptions.lang"),
        include_str!("fixtures/assumption_table.lang"),
    ] {
        native::expect(&checked(source), &[false, true], 0, b"");
    }
}

#[test]
fn local_assumptions_add_no_native_instructions() {
    let program = checked(SOURCE);
    native::expect(&program, &[false, true], 0, b"");
    let annotated = [false, true].map(|opt| (opt, instructions(&program, opt)));
    // Remove one annotation at a time. Check that every wrapper has
    // exactly one corresponding operation, including implicit reads.
    let sources = &program.program.sources;
    let operations = program
        .program
        .bodies
        .iter()
        .flat_map(|body| body.iter_blocks())
        .flat_map(|(_, block)| &block.operations);
    let mut compared = 0;
    for op in operations {
        let Some(claim) = op.assumptions.last() else {
            continue;
        };
        let call = sources.span_text(claim.span).unwrap();
        let access = sources.span_text(op.source.primary).unwrap();
        let wrapper = format!("unsafe {{ {call} }}");
        assert_eq!(SOURCE.matches(&wrapper).count(), 1);
        let control = checked(&SOURCE.replace(&wrapper, access));
        for (optimize, expected) in &annotated {
            assert_eq!(
                &instructions(&control, *optimize),
                expected,
                "{wrapper}, optimize={optimize}"
            );
        }
        compared += 1;
    }
    assert_eq!(compared, SOURCE.matches("unsafe {").count());
}
