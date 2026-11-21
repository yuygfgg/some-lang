//! Runtime fixes for matrix row-view cleanup, allocation release cost, and
//! program-lifetime byte-string constants.

mod support;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    build_runtime_program, check_main, compile_mir_test_source, execute_checked, CompiledProgram,
    DEFAULT_CLI_INSTRUCTION_LIMIT,
};
use some_lang::ids::BodyId;
use some_lang::mir::{BodyKind, NumericType, Operand, Projection};
use some_lang::runtime::{
    ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, ResourceErrorKind,
    RuntimeLayouts, RuntimePrelude, RuntimeProgram,
};
use some_lang::types::{IntType, RefMode};

use support::mir_builder::ProgramBuilder;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    *program
        .body_of
        .get(&definition)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

fn run_checked(name: &str, text: &str, limits: ExecutionLimits) -> (ExecutionOutcome, Vec<u8>) {
    let program = compile(name, text);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program: {diagnostics:?}"));
    match execute_checked(&checked, limits) {
        ExecutionOutcome::Returned { output, .. } => (
            ExecutionOutcome::Returned {
                value: ObservedValue::Unit,
                output: output.clone(),
            },
            output,
        ),
        ExecutionOutcome::Incomplete {
            limit,
            point,
            output,
        } => (
            ExecutionOutcome::Incomplete {
                limit,
                point,
                output: output.clone(),
            },
            output,
        ),
        other => (other, Vec::new()),
    }
}

fn run_direct(name: &str, text: &str) -> (ExecutionOutcome, Vec<u8>) {
    let program = compile(name, text);
    let runtime = build_runtime_program(&program);
    let main = body_id(&program, "main");
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    let output = machine.output().to_vec();
    (outcome, output)
}

fn returned_output(outcome: &ExecutionOutcome) -> &[u8] {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

#[test]
fn consumed_view_descriptors_and_layout_fields_have_bounded_storage() {
    for body in [
        "let @a: Array<i64> = []; while (i < LIMIT) {
             let (l, r) = split_at(&mut a[..], 0);
             match (recombine_slices(move l, move r)) {
                 Result::Ok(view) => { drop view; }, Result::Err(pair) => { drop pair; },
             } i += 1;
         }",
        "let @a = [1, 2]; while (i < LIMIT) {
             let (l, r) = split_at(&mut a[..], 2); drop l; drop r; i += 1;
         }",
        "let @m = matrix_from_values(1, 1, [7]); while (i < LIMIT) {
             let view = matrix_rows(&mut m);
             match (try_row_layout(move view, RowLayout { first: i as usize, count: 1, step: 1 })) {
                 Result::Ok(v) => { drop v; }, Result::Err(pair) => { drop pair; },
             } i += 1;
         }",
    ] {
        let live_cells = |limit: &str| {
            let source = format!(
                "fn main() -> void {{ let @i = 0; {} }}",
                body.replace("LIMIT", limit)
            );
            let program = compile("repeated.lang", &source);
            let runtime = build_runtime_program(&program);
            let mut machine = Machine::without_trace(&runtime, ExecutionLimits::unlimited());
            let outcome = machine.execute(body_id(&program, "main"));
            returned_output(&outcome);
            machine
                .storage()
                .iter_cells()
                .filter(|(cell, _)| machine.storage().is_live(*cell))
                .count()
        };
        assert_eq!(live_cells("2"), live_cells("64"), "{body}");
    }
}

fn finish(builder: ProgramBuilder, layouts: RuntimeLayouts) -> RuntimeProgram {
    let program = builder.finish();
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        layouts,
        program.bodies,
    )
}

const MATRIX_BLOCK_DROP: &str = "\
fn main() -> void {
    {
        let @m = matrix_from_values(2, 1, [10, 20]);
        let @v = matrix_rows(&mut m);
        print_i64(row_count(&v) as i64);
        print(\" \");
    }
    print(\"\\n\");
}
";

const MATRIX_GENERATOR_DROP: &str = "\
gen mg() -> i64 {
    let @m = matrix_from_values(2, 1, [10, 20]);
    let @v = matrix_rows(&mut m);
    let n = row_count(&v) as i64;
    yield n;
}
fn main() -> void {
    let @g = mg();
    let a = next(&mut g);
    drop a;
    drop g;
    print_i64(7);
    print(\"\\n\");
}
";

#[test]
fn matrix_and_row_view_scope_cleanup_has_no_external_survivor() {
    let (outcome, output) = run_checked(
        "fix2_matrix_block_drop.lang",
        MATRIX_BLOCK_DROP,
        ExecutionLimits::unlimited(),
    );
    assert_eq!(returned_output(&outcome), b"2 \n");
    assert_eq!(output, b"2 \n");
}

#[test]
fn suspended_generator_frame_drops_matrix_and_row_view_cleanly() {
    let (outcome, output) = run_checked(
        "fix2_matrix_generator_drop.lang",
        MATRIX_GENERATOR_DROP,
        ExecutionLimits::unlimited(),
    );
    assert_eq!(returned_output(&outcome), b"7\n");
    assert_eq!(output, b"7\n");
}

const CALL_LOOP: &str = "\
fn increment(@x: &mut i64) -> i64 { *x += 1; *x }
fn main() -> void {
    let @i: i64 = 0;
    let @s: i64 = 0;
    while (i < 5000) { i = increment(&mut i); s += 1; }
    print_i64(s);
}
";

#[test]
fn repeatedly_appending_scalars_uses_a_linear_number_of_cells() {
    let source = "fn main() -> void {
        let @a: Array<i64> = [];
        let @i: usize = 0;
        while (i < 128) { push(&mut a, i as i64); i += 1; }
        print_i64(len(&a[..]) as i64);
    }";
    let limits = ExecutionLimits {
        max_cells: Some(1024),
        ..ExecutionLimits::unlimited()
    };
    let (outcome, _) = run_checked("append_cell_budget.lang", source, limits);
    assert_eq!(returned_output(&outcome), b"128");
}

#[test]
fn repeated_tuple_destructuring_releases_component_storage() {
    let retained = |iterations: usize| {
        let source = format!(
            "fn main() -> void {{
            for (i in 0..{iterations}) {{
                let (a, (b, c)) = (i, (i, i));
                let sum = a + b + c;
            }}
        }}"
        );
        let compiled = compile("tuple_storage.lang", &source);
        let runtime = build_runtime_program(&compiled);
        let mut machine = Machine::without_trace(&runtime, ExecutionLimits::unlimited());
        let outcome = machine.execute(body_id(&compiled, "main"));
        assert!(
            matches!(outcome, ExecutionOutcome::Returned { .. }),
            "{outcome:?}"
        );
        machine.storage().iter_cells().count()
    };
    assert_eq!(retained(2), retained(32));
}

#[test]
fn release_is_proportional_to_one_call_allocation() {
    let (outcome, output) = run_checked(
        "fix2_call_loop.lang",
        CALL_LOOP,
        ExecutionLimits::with_instruction_limit(DEFAULT_CLI_INSTRUCTION_LIMIT),
    );
    assert_eq!(returned_output(&outcome), b"5000");
    assert_eq!(output, b"5000");
}

#[test]
fn runaway_call_loop_is_an_instruction_limit_not_a_resource_violation() {
    let source = "\
fn increment(@x: &mut i64) -> i64 { *x += 1; *x }
fn main() -> void {
    let @i: i64 = 0;
    while (true) { i = increment(&mut i); }
}
";
    let (outcome, _) = run_checked(
        "fix2_runaway_call_loop.lang",
        source,
        ExecutionLimits::with_instruction_limit(20_000),
    );
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Instructions)
        }
        other => panic!("expected an instruction-limit outcome, got {other:?}"),
    }
}

#[test]
fn inferred_string_literal_from_call_supports_indexing() {
    let source = "\
fn id<T>(x: T) -> T { move x }
fn main() -> void {
    let s = id(\"abc\");
    print_i64(s[0] as i64);
    print(\"\\n\");
}
";
    let (outcome, output) = run_checked(
        "fix2_string_call_index.lang",
        source,
        ExecutionLimits::unlimited(),
    );
    assert_eq!(returned_output(&outcome), b"97\n");
    assert_eq!(output, b"97\n");
}

#[test]
fn string_literal_from_if_and_closure_supports_indexing() {
    let if_source = "\
fn main() -> void {
    let s = if (true) { \"abc\" } else { \"xyz\" };
    print_i64(s[0] as i64);
}
";
    let (if_outcome, if_output) = run_checked(
        "fix2_string_if_index.lang",
        if_source,
        ExecutionLimits::unlimited(),
    );
    assert_eq!(returned_output(&if_outcome), b"97");
    assert_eq!(if_output, b"97");

    let closure_source = "\
fn main() -> void {
    let f = || \"abc\";
    let t = f();
    print_i64(t[0] as i64);
}
";
    let (closure_outcome, closure_output) = run_checked(
        "fix2_string_closure_index.lang",
        closure_source,
        ExecutionLimits::unlimited(),
    );
    assert_eq!(returned_output(&closure_outcome), b"97");
    assert_eq!(closure_output, b"97");
}

#[test]
fn constant_byte_string_slice_and_index_are_runtime_supported() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let u8_ty = builder.integer_type(IntType::U8);
    let usize_ty = builder.integer_type(IntType::Usize);
    let slice_ty = builder.slice_type(u8_ty);
    let shared_ty = builder.reference_type(RefMode::Shared, slice_ty);
    let bytes = builder.byte_string_constant(b"abcdef");
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let bytes_local = body.temporary(shared_ty, scope);
    let bytes_place = body.direct_place(bytes_local);
    let start = body.temporary(usize_ty, scope);
    let start_place = body.direct_place(start);
    let end = body.temporary(usize_ty, scope);
    let end_place = body.direct_place(end);
    let index = body.temporary(usize_ty, scope);
    let index_place = body.direct_place(index);
    let byte = body.temporary(u8_ty, scope);
    let byte_place = body.direct_place(byte);
    let one = body.int_constant(usize_ty, 1);
    let four = body.int_constant(usize_ty, 4);
    let zero = body.int_constant(usize_ty, 0);
    body.block();
    for local in [ret, bytes_local, start, end, index, byte] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, start_place);
    body.emit_constant(four, end_place);
    body.emit_constant(zero, index_place);
    body.emit_constant(bytes, bytes_place);
    let sliced_byte = body.place(
        bytes_local,
        vec![
            Projection::Subslice {
                start: Some(start),
                end: Some(end),
            },
            Projection::Index(index),
        ],
    );
    body.emit_copy(sliced_byte, byte_place);
    body.emit_convert(
        Operand::Local(byte),
        NumericType::Integer(IntType::I64),
        ret_place,
    );
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let mut runtime = finish(builder, RuntimeLayouts::new());
    runtime.set_prelude(RuntimePrelude {
        u8_type: Some(u8_ty),
        ..RuntimePrelude::default()
    });

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(body_id) {
        ExecutionOutcome::Returned { value, .. } => assert!(matches!(
            value,
            ObservedValue::Integer {
                ty: IntType::I64,
                bits: 98,
            }
        )),
        other => panic!("expected the sliced byte 98, got {other:?}"),
    }
}

const SAME_BODY_SIBLING_FRAMES: &str = "\
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @g = each_mut(&mut xs);
    let @h = each_mut(&mut ys);
    let a = next(&mut g);
    drop a;
    let b = next(&mut h);
    drop b;
    let c = next(&mut g);
    drop c;
    drop h;
    drop g;
}
";

#[test]
fn same_body_sibling_frames_are_not_over_blocked() {
    let (outcome, _) = run_checked(
        "fix2_same_body_sibling_frames.lang",
        SAME_BODY_SIBLING_FRAMES,
        ExecutionLimits::unlimited(),
    );
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
}

const SHARED_YIELD_RESUME: &str = "\
gen one(r: &i64) -> &i64 { yield r; }
fn main() -> void {
    let x: i64 = 5;
    let r = &x;
    let @g = one(r);
    match (next(&mut g)) {
        Option::Some(v) => { print_i64(*v); drop v; },
        Option::None => { abort(); },
    }
    match (next(&mut g)) {
        Option::Some(v) => { drop v; print_i64(-1); },
        Option::None => { print_i64(-1); },
    }
    print_i64(x);
    print(\"\\n\");
}
";

#[test]
fn yielded_shared_reference_allows_resume_after_item_drop() {
    let (outcome, output) = run_direct("fix2_shared_yield_resume.lang", SHARED_YIELD_RESUME);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"5-15\n");
}

const LIVE_EXCLUSIVE_YIELD: &str = "\
gen scratch() -> &mut i64 {
    let @x: i64 = 5;
    yield &mut x;
}
fn main() -> void {
    let @g = scratch();
    let @item: &mut i64;
    match (next(&mut g)) {
        Option::Some(v) => { item = move v; },
        Option::None => { return; },
    }
    match (next(&mut g)) {
        Option::Some(v) => { drop v; },
        Option::None => { print_i64(1); },
    }
    *item = 9;
    drop item;
}
";

#[test]
fn live_yielded_exclusive_reference_still_blocks_resume() {
    let (outcome, _) = run_direct("fix2_live_exclusive_yield.lang", LIVE_EXCLUSIVE_YIELD);
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => {
            assert_eq!(violation.kind, ResourceErrorKind::ExternalSurvivor);
        }
        other => panic!("expected an external-survivor violation, got {other:?}"),
    }
}
