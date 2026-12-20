//! Deterministic differential and crash regression coverage.
//!
//! Generated source programs come from small templates with a logged PRNG seed.
//! Every valid program must compile, check, run deterministically, and finish
//! with a structured outcome. Invalid variants must be rejected with a
//! structured diagnostic class. Typed-MIR sequences are built with the shared
//! test builder and executed through the runtime test entry directly.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::{
    analyze_program, prepare_body_shape, AnalysisFailure, PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::{Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_source, dump_program, execute_checked, run_cli};
use some_lang::dump::DumpMode;
use some_lang::ids::BodyId;
use some_lang::mir::{BodyKind, CleanupReason, Operand, TypedBody};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind, RuntimeLayouts, RuntimeProgram,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions as TypeDefinitions;
use some_lang::types::{IntType, RefMode};

use support::mir_builder::{ProgramBuilder, TestProgram};

const VALID_PROGRAMS: usize = 168;
const INVALID_PROGRAMS: usize = 48;
const MIR_SEQUENCES: usize = 120;
const MIR_BRANCH_SEQUENCES: usize = 60;

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        value ^ (value >> 31)
    }

    fn range(&mut self, low: i64, high: i64) -> i64 {
        debug_assert!(high > low);
        let span = (high - low) as u64;
        low + (self.next_u64() % span) as i64
    }

    fn index(&mut self, length: usize) -> usize {
        debug_assert!(length > 0);
        (self.next_u64() % length as u64) as usize
    }

    fn boolean(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
}

fn execution_limits() -> ExecutionLimits {
    ExecutionLimits {
        max_instructions: Some(100_000),
        max_activations: Some(128),
        max_cells: Some(100_000),
    }
}

fn pipeline(name: &str, text: &str, seed: u64) -> (String, ExecutionOutcome) {
    let program = compile_source(name, text).unwrap_or_else(|diagnostics| {
        panic!("seed {seed}: generated program failed to compile\n{text}\n{diagnostics:#?}")
    });
    let mut dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut dump)
        .unwrap_or_else(|error| panic!("seed {seed}: MIR dump failed: {error}"));
    let checked = check_main(program, &AnalysisLimits::default()).unwrap_or_else(|diagnostics| {
        panic!("seed {seed}: generated program failed to check\n{text}\n{diagnostics:#?}")
    });
    let outcome = execute_checked(&checked, execution_limits());
    (dump, outcome)
}

fn generate_valid(template: usize, rng: &mut Rng) -> String {
    match template {
        0 => {
            let n = rng.range(0, 6);
            let limit = rng.range(0, 20);
            let subtract = rng.range(0, 9);
            let addend = rng.range(0, 9);
            format!(
                "import /fmt/raw as out;\n\
             fn compute(n: i64) -> i64 {{\n\
                 let @acc: i64 = 0;\n\
                 let @i: i64 = 0;\n\
                 while (i < n) {{ acc += i; i += 1; }}\n\
                 if (acc > {limit}) {{ return acc - {subtract}; }}\n\
                 let result: i64 = {{ let extra: i64 = acc + {addend}; extra }};\n\
                 result\n\
                 }}\n\
                 fn main() -> void {{\n\
                 let v: i64 = compute({n});\n\
                 out::write_i64(v);\n\
                 }}\n"
            )
        }
        1 => {
            let a = rng.range(0, 30);
            let b = rng.range(0, 30);
            let fallback = rng.range(0, 30);
            format!(
                "import /fmt/raw as out;\n\
                 struct Pair {{ left: i64; right: i64; }}\n\
                 enum Maybe {{ Some(i64), None }}\n\
                 fn choose(flag: bool, a: i64, b: i64) -> i64 {{\n\
                 let p = Pair {{ left: a, right: b }};\n\
                 let v = if (flag) {{ Maybe::Some(p.left + p.right) }} else {{ Maybe::None }};\n\
                 match (move v) {{\n\
                 Maybe::Some(n) => n,\n\
                 Maybe::None => {fallback},\n\
                 }}\n\
                 }}\n\
                 fn main() -> void {{\n\
                 let first: i64 = choose(true, {a}, {b});\n\
                 let second: i64 = choose(false, {a}, {b});\n\
                 out::write_i64(first + second);\n\
                 }}\n"
            )
        }
        2 => {
            let start = rng.range(0, 30);
            let written = rng.range(0, 30);
            format!(
                "import /fmt/raw as out;\n\
                 fn read(r: &i64) -> i64 {{ *r }}\n\
                 fn set(p: &mut i64, v: i64) -> void {{ *p = v; }}\n\
                 fn main() -> void {{\n\
                 let @x: i64 = {start};\n\
                 let p = &mut x;\n\
                 set(move p, {written});\n\
                 let r = &x;\n\
                 let before: i64 = read(r);\n\
                 drop r;\n\
                 let after: i64 = move x;\n\
                 out::write_i64(before + after);\n\
                 }}\n"
            )
        }
        3 => {
            let n = rng.range(0, 7);
            let m = rng.range(0, 9);
            format!(
                "import /fmt/raw as out;\n\
             fn fact(n: i64) -> i64 {{\n\
                 if (n <= 1) {{ 1 }} else {{ n * fact(n - 1) }}\n\
                 }}\n\
                 fn even(n: i64) -> bool {{ if (n == 0) {{ true }} else {{ odd(n - 1) }} }}\n\
                 fn odd(n: i64) -> bool {{ if (n == 0) {{ false }} else {{ even(n - 1) }} }}\n\
                 fn add(a: i64, b: i64) -> i64 {{ a + b }}\n\
                 fn main() -> void {{\n\
                 let f: i64 = fact({n});\n\
                 let e: i64 = if (even({m})) {{ 1 }} else {{ 0 }};\n\
                 let g: i64 = add(f, e);\n\
                 out::write_i64(g);\n\
                 }}\n"
            )
        }
        4 => {
            let x = rng.range(0, 30);
            let flag = rng.boolean();
            format!(
                "import /fmt/raw as out;\n\
                 fn identity<T>(value: T) -> T {{ move value }}\n\
                 fn main() -> void {{\n\
                 let x: i64 = {x};\n\
                 let y: i64 = identity::<i64>(x);\n\
                 let b: bool = identity::<bool>({flag});\n\
                 let z: i64 = if (b) {{ y + 1 }} else {{ y }};\n\
                 out::write_i64(z);\n\
                 }}\n"
            )
        }
        5 => {
            let ok = rng.range(0, 30);
            let addend = rng.range(0, 30);
            let fallback = rng.range(0, 30);
            let flag = rng.boolean();
            format!(
                "import /fmt/raw as out;\n\
                 enum E {{ Bad }}\n\
                 fn get(ok: bool) -> Result<i64, E> {{\n\
                 if (ok) {{ Result::Ok({ok}) }} else {{ Result::Err(E::Bad) }}\n\
                 }}\n\
                 fn run(ok: bool) -> Result<i64, E> {{\n\
                 let value = get(ok)?;\n\
                 Result::Ok(value + {addend})\n\
                 }}\n\
                 fn main() -> void {{\n\
                 let r = run({flag});\n\
                 let out: i64 = match (move r) {{\n\
                 Result::Ok(n) => n,\n\
                 Result::Err(E::Bad) => {fallback},\n\
                 }};\n\
                 out::write_i64(out);\n\
                 }}\n"
            )
        }
        _ => {
            let value = rng.range(0, 30);
            format!(
                "import /fmt/raw as out;\n\
             fn main() -> void {{\n\
                 out::write_bytes(\"seed:\");\n\
                 out::write_i64({value});\n\
                 out::write_bytes(\"\\n\");\n\
                 }}\n"
            )
        }
    }
}

fn generate_invalid(kind: usize, rng: &mut Rng) -> (String, &'static str) {
    let value = rng.range(0, 30);
    match kind {
        0 => (
            "fn main() -> void { let x: i64 = true; }\n".to_owned(),
            "Type",
        ),
        1 => (
            format!("fn main() -> void {{ let x: bool = {value}; }}\n"),
            "Type",
        ),
        2 => (
            format!(
                "fn set(p: &mut i64, v: i64) -> void {{ *p = v; }}\n\
                 fn main() -> void {{\n\
                 let @x: i64 = {value};\n\
                 let r = &mut x;\n\
                 set(r, {value});\n\
                 }}\n"
            ),
            "Type",
        ),
        3 => (
            format!(
                "enum Maybe {{ Some(i64), None }}\n\
                 fn main() -> void {{\n\
                 let v = Maybe::Some({value});\n\
                 let x: i64 = match (move v) {{ Maybe::Some(n) => n }};\n\
                 }}\n"
            ),
            "Type",
        ),
        4 => {
            let too_many = rng.boolean();
            let call = if too_many {
                format!("pick({value}, {value})")
            } else {
                "pick()".to_owned()
            };
            (
                format!(
                    "fn pick(x: i64) -> i64 {{ x }}\n\
                     fn main() -> void {{ let y: i64 = {call}; }}\n"
                ),
                "Type",
            )
        }
        _ => (
            format!(
                "fn main() -> void {{\n\
                 let @x: i64 = {value};\n\
                 let r = &mut x;\n\
                 let s = move r;\n\
                 let t = move r;\n\
                 }}\n"
            ),
            "Capability",
        ),
    }
}

fn diagnostic_class(code: DiagnosticCode) -> &'static str {
    match code {
        DiagnosticCode::Syntax(_) => "Syntax",
        DiagnosticCode::Type(_) => "Type",
        DiagnosticCode::Capability(_) => "Capability",
        DiagnosticCode::Proof(_) => "Proof",
        DiagnosticCode::ResourceLimit(_) => "ResourceLimit",
        DiagnosticCode::Internal(_) => "Internal",
    }
}

fn reject(kind: usize, name: &str, text: &str, seed: u64) -> Vec<Diagnostic> {
    let diagnostics = match compile_source(name, text) {
        Ok(program) => match check_main(program, &AnalysisLimits::default()) {
            Ok(_) => panic!("seed {seed}: invalid program (kind {kind}) was accepted\n{text}"),
            Err(diagnostics) => diagnostics,
        },
        Err(diagnostics) => diagnostics,
    };
    for diagnostic in &diagnostics {
        let class = diagnostic_class(diagnostic.code);
        assert!(
            matches!(class, "Syntax" | "Type" | "Capability" | "ResourceLimit"),
            "seed {seed}: invalid program (kind {kind}) produced an unstructured {class} diagnostic\n{text}\n{diagnostics:#?}"
        );
    }
    diagnostics
}

#[test]
fn generated_source_programs_are_deterministic_and_structured() {
    for index in 0..VALID_PROGRAMS {
        let seed = 0x5EED_5EED_D15E_A5E5_u64 ^ (index as u64).wrapping_mul(0x9E37_79B9);
        let mut rng = Rng::new(seed);
        let template = index % 7;
        let text = generate_valid(template, &mut rng);
        let name = format!("generated_{index}.lang");

        let (first_dump, first_outcome) = pipeline(&name, &text, seed);
        let (second_dump, second_outcome) = pipeline(&name, &text, seed);
        assert_eq!(
            first_dump, second_dump,
            "seed {seed} template {template}: MIR dump is not deterministic\n{text}"
        );
        assert_eq!(
            first_outcome, second_outcome,
            "seed {seed} template {template}: execution is not deterministic\n{text}"
        );
        match &first_outcome {
            ExecutionOutcome::Returned { .. }
            | ExecutionOutcome::Aborted { .. }
            | ExecutionOutcome::Incomplete { .. } => {}
            other => panic!(
                "seed {seed} template {template}: accepted generated program produced {other:?}\n{text}"
            ),
        }
    }
}

#[test]
fn generated_invalid_programs_are_structured_rejections() {
    for index in 0..INVALID_PROGRAMS {
        let seed = 0xA11C_E5A5_5EED_0001_u64 ^ (index as u64).wrapping_mul(0xC2B2_AE3D);
        let mut rng = Rng::new(seed);
        let kind = index % 6;
        let (text, expected) = generate_invalid(kind, &mut rng);
        let name = format!("invalid_generated_{index}.lang");
        let diagnostics = reject(kind, &name, &text, seed);
        assert!(
            !diagnostics.is_empty(),
            "seed {seed}: invalid program (kind {kind}) produced no diagnostics\n{text}"
        );
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic_class(diagnostic.code) == expected),
            "seed {seed}: invalid program (kind {kind}) expected a {expected} diagnostic, got {diagnostics:#?}\n{text}"
        );
    }
}

fn build_linear_sequence(seed: u64) -> (support::mir_builder::TestProgram, BodyId, String) {
    let mut rng = Rng::new(seed);
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);

    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let y = body.binding(i64_ty, scope);
    let t0 = body.temporary(i64_ty, scope);
    let t1 = body.temporary(i64_ty, scope);
    let t2 = body.temporary(i64_ty, scope);
    let b0 = body.temporary(bool_ty, scope);
    let b1 = body.temporary(bool_ty, scope);
    let shared = body.binding(shared_ty, scope);
    let exclusive = body.binding(exclusive_ty, scope);

    let ints = [x, y, t0, t1, t2];
    let int_places = [
        body.direct_place(x),
        body.direct_place(y),
        body.direct_place(t0),
        body.direct_place(t1),
        body.direct_place(t2),
    ];
    let mut int_live = [true, false, false, false, false];
    let bools = [b0, b1];
    let bool_places = [body.direct_place(b0), body.direct_place(b1)];
    let mut bool_live = [false, false];
    let ref_places = [body.direct_place(shared), body.direct_place(exclusive)];
    let ref_modes = [RefMode::Shared, RefMode::Exclusive];
    let mut ref_live = [false, false];

    body.block();
    for local in [ret, x, y, t0, t1, t2, b0, b1, shared, exclusive] {
        body.emit_storage_live(local);
    }
    let one = body.int_constant(i64_ty, 1);
    body.emit_constant(one, int_places[0]);

    let mut description = String::new();
    let steps = 1 + rng.index(6);
    for _ in 0..steps {
        match rng.index(5) {
            0 | 1 => {
                let want_bool = rng.boolean();
                let is_move = rng.boolean();
                if want_bool {
                    let sources: Vec<usize> = (0..2).filter(|index| bool_live[*index]).collect();
                    let destinations: Vec<usize> =
                        (0..2).filter(|index| !bool_live[*index]).collect();
                    if sources.is_empty() || destinations.is_empty() {
                        let destination = rng.index(2);
                        let constant = body.bool_constant(rng.boolean());
                        body.emit_store(bools[destination], Operand::constant(constant));
                        bool_live[destination] = true;
                        description.push_str("store-bool; ");
                    } else {
                        let source = sources[rng.index(sources.len())];
                        let destination = destinations[rng.index(destinations.len())];
                        if is_move {
                            body.emit_move(bool_places[source], bool_places[destination]);
                            bool_live[source] = false;
                            description.push_str("move-bool; ");
                        } else {
                            body.emit_copy(bool_places[source], bool_places[destination]);
                            description.push_str("copy-bool; ");
                        }
                        bool_live[destination] = true;
                    }
                } else {
                    let sources: Vec<usize> = (0..5).filter(|index| int_live[*index]).collect();
                    let destinations: Vec<usize> =
                        (0..5).filter(|index| !int_live[*index]).collect();
                    if sources.is_empty() || destinations.is_empty() {
                        let destination = rng.index(2);
                        let constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
                        body.emit_store(ints[destination], Operand::constant(constant));
                        int_live[destination] = true;
                        description.push_str("store-int; ");
                    } else {
                        let source = sources[rng.index(sources.len())];
                        let destination = destinations[rng.index(destinations.len())];
                        if is_move {
                            body.emit_move(int_places[source], int_places[destination]);
                            int_live[source] = false;
                            description.push_str("move-int; ");
                        } else {
                            body.emit_copy(int_places[source], int_places[destination]);
                            description.push_str("copy-int; ");
                        }
                        int_live[destination] = true;
                    }
                }
            }
            2 => {
                let sources: Vec<usize> = (0..5).filter(|index| int_live[*index]).collect();
                let mode_index = rng.index(2);
                if sources.is_empty() || ref_live[mode_index] {
                    let destination = rng.index(2);
                    let constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
                    body.emit_store(ints[destination], Operand::constant(constant));
                    int_live[destination] = true;
                    description.push_str("store-int; ");
                } else {
                    let source = sources[rng.index(sources.len())];
                    body.emit_borrow(
                        int_places[source],
                        ref_modes[mode_index],
                        ref_places[mode_index],
                    );
                    ref_live[mode_index] = true;
                    description.push_str(if mode_index == 0 {
                        "borrow-shared; "
                    } else {
                        "borrow-exclusive; "
                    });
                }
            }
            3 => {
                let destination = rng.index(2);
                let constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
                body.emit_store(ints[destination], Operand::constant(constant));
                int_live[destination] = true;
                description.push_str("store-int; ");
            }
            _ => {
                let mut candidates: Vec<(u8, usize)> = Vec::new();
                for (index, live) in int_live.iter().enumerate() {
                    if *live {
                        candidates.push((0, index));
                    }
                }
                for (index, live) in bool_live.iter().enumerate() {
                    if *live {
                        candidates.push((1, index));
                    }
                }
                for (index, live) in ref_live.iter().enumerate() {
                    if *live {
                        candidates.push((2, index));
                    }
                }
                if candidates.is_empty() {
                    let destination = rng.index(2);
                    let constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
                    body.emit_store(ints[destination], Operand::constant(constant));
                    int_live[destination] = true;
                    description.push_str("store-int; ");
                } else {
                    let (family, index) = candidates[rng.index(candidates.len())];
                    let place = match family {
                        0 => {
                            int_live[index] = false;
                            int_places[index]
                        }
                        1 => {
                            bool_live[index] = false;
                            bool_places[index]
                        }
                        _ => {
                            ref_live[index] = false;
                            ref_places[index]
                        }
                    };
                    body.emit_drop(place, CleanupReason::ExplicitDrop);
                    description.push_str("drop; ");
                }
            }
        }
    }

    let final_value = body.int_constant(i64_ty, rng.range(0, 100) as u128);
    body.emit_constant(final_value, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    (builder.finish(), body_id, description)
}

fn analyze_verified_program(
    program: &mut support::mir_builder::TestProgram,
    root: BodyId,
    seed: u64,
    description: &str,
) {
    if !program.verify().is_empty() {
        return;
    }
    let definitions = TypeDefinitions::new();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        match prepare_body_shape(body, &program.types, &definitions, &mut allocator) {
            Ok(shape) => {
                prepared.insert(shape);
            }
            Err(error) => panic!(
                "seed {seed}: verified MIR sequence failed preparation ({description}): {error:?}"
            ),
        }
    }
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    match analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        &AnalysisLimits::default(),
    ) {
        Ok(analysis) => assert!(
            !analysis.roots.is_empty(),
            "seed {seed}: analysis produced no roots ({description})"
        ),
        Err(AnalysisFailure::Incomplete(_) | AnalysisFailure::Unsupported(_) | AnalysisFailure::Preparation { .. }) => {}
        Err(AnalysisFailure::Internal(error)) => panic!(
            "seed {seed}: verified MIR sequence produced an internal analysis error ({description}): {error:?}"
        ),
    }
}

fn execute_test_program(program: TestProgram, body_id: BodyId) -> ExecutionOutcome {
    let TestProgram {
        signatures,
        constants,
        types,
        bodies,
        ..
    } = program;
    let runtime = RuntimeProgram::new(signatures, constants, types, RuntimeLayouts::new(), bodies);
    let mut machine = Machine::new(&runtime, execution_limits());
    machine.execute_verified(body_id)
}

#[test]
fn typed_mir_operation_sequences_are_structured() {
    for index in 0..MIR_SEQUENCES {
        let seed = 0x4D49_5253_4551_0001_u64 ^ (index as u64).wrapping_mul(0x9E37_79B9);
        let (mut program, body_id, description) = build_linear_sequence(seed);
        analyze_verified_program(&mut program, body_id, seed, &description);
        let outcome = execute_test_program(program, body_id);
        match &outcome {
            ExecutionOutcome::Returned { .. }
            | ExecutionOutcome::Aborted { .. }
            | ExecutionOutcome::Incomplete { .. }
            | ExecutionOutcome::ResourceViolation { .. } => {}
            other => panic!("seed {seed}: legal MIR sequence ({description}) produced {other:?}"),
        }
    }
}

fn build_branch_sequence(seed: u64) -> (support::mir_builder::TestProgram, BodyId, String) {
    let mut rng = Rng::new(seed);
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);

    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let y = body.binding(i64_ty, scope);
    let y_place = body.direct_place(y);
    let temp = body.temporary(i64_ty, scope);
    let temp_place = body.direct_place(temp);
    let condition = body.temporary(bool_ty, scope);
    let condition_place = body.direct_place(condition);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    let condition_value = body.bool_constant(rng.boolean());
    let then_constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
    let else_constant = body.int_constant(i64_ty, rng.range(0, 100) as u128);
    let then_copy = rng.boolean();
    let else_copy = rng.boolean();

    let entry = body.block();
    let then_block = body.block();
    let else_block = body.block();
    let join = body.block();

    body.set_current(entry);
    for local in [ret, x, y, temp, condition] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_constant(two, y_place);
    body.emit_constant(condition_value, condition_place);
    body.branch(Operand::local(condition), then_block, else_block);

    body.set_current(then_block);
    if then_copy {
        body.emit_copy(x_place, temp_place);
    } else {
        body.emit_constant(then_constant, temp_place);
    }
    body.goto(join);

    body.set_current(else_block);
    if else_copy {
        body.emit_copy(y_place, temp_place);
    } else {
        body.emit_constant(else_constant, temp_place);
    }
    body.goto(join);

    body.set_current(join);
    body.emit_move(temp_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let description = format!("branch then_copy={then_copy} else_copy={else_copy}");
    (builder.finish(), body_id, description)
}

#[test]
fn typed_mir_branch_sequences_are_structured() {
    for index in 0..MIR_BRANCH_SEQUENCES {
        let seed = 0x4252_414E_4348_0001_u64 ^ (index as u64).wrapping_mul(0xC2B2_AE3D);
        let (mut program, body_id, description) = build_branch_sequence(seed);
        analyze_verified_program(&mut program, body_id, seed, &description);
        let outcome = execute_test_program(program, body_id);
        match &outcome {
            ExecutionOutcome::Returned { .. }
            | ExecutionOutcome::Aborted { .. }
            | ExecutionOutcome::Incomplete { .. }
            | ExecutionOutcome::ResourceViolation { .. } => {}
            other => panic!("seed {seed}: branch MIR sequence ({description}) produced {other:?}"),
        }
    }
}

enum InvalidMir {
    UseAfterMove,
    MoveBorrowed,
    DoubleBorrow,
}

fn build_invalid_mir(
    kind: InvalidMir,
) -> (support::mir_builder::TestProgram, BodyId, &'static str) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    body.emit_storage_live(ret);
    body.emit_storage_live(x);
    body.emit_constant(one, x_place);

    let label = match kind {
        InvalidMir::UseAfterMove => {
            let temp = body.temporary(i64_ty, scope);
            let temp_place = body.direct_place(temp);
            body.emit_storage_live(temp);
            body.emit_move(x_place, ret_place);
            body.emit_copy(x_place, temp_place);
            "use-after-move"
        }
        InvalidMir::MoveBorrowed => {
            let shared = body.binding(shared_ty, scope);
            let shared_place = body.direct_place(shared);
            body.emit_storage_live(shared);
            body.emit_borrow(x_place, RefMode::Shared, shared_place);
            body.emit_move(x_place, ret_place);
            "move-borrowed"
        }
        InvalidMir::DoubleBorrow => {
            let shared = body.binding(shared_ty, scope);
            let shared_place = body.direct_place(shared);
            let exclusive = body.binding(exclusive_ty, scope);
            let exclusive_place = body.direct_place(exclusive);
            body.emit_storage_live(shared);
            body.emit_storage_live(exclusive);
            body.emit_borrow(x_place, RefMode::Shared, shared_place);
            body.emit_borrow(x_place, RefMode::Exclusive, exclusive_place);
            body.emit_move(x_place, ret_place);
            "double-borrow"
        }
    };
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    (builder.finish(), body_id, label)
}

fn analysis_bad_or_structured(program: &mut TestProgram, root: BodyId) -> bool {
    let definitions = TypeDefinitions::new();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        match prepare_body_shape(body, &program.types, &definitions, &mut allocator) {
            Ok(shape) => {
                prepared.insert(shape);
            }
            Err(_) => return false,
        }
    }
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    match analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        &AnalysisLimits::default(),
    ) {
        Ok(analysis) => analysis
            .contexts
            .get(analysis.roots[0])
            .map(|data| data.bad)
            .unwrap_or(false),
        Err(_) => true,
    }
}

#[test]
fn deliberately_invalid_mir_sequences_are_structured() {
    for kind in [
        InvalidMir::UseAfterMove,
        InvalidMir::MoveBorrowed,
        InvalidMir::DoubleBorrow,
    ] {
        let (mut program, body_id, label) = build_invalid_mir(kind);
        assert!(
            analysis_bad_or_structured(&mut program, body_id),
            "{label}: analysis neither rejected nor marked the invalid sequence Bad"
        );
        let outcome = execute_test_program(program, body_id);
        match &outcome {
            ExecutionOutcome::ResourceViolation { violation, .. } => {
                let allowed = matches!(
                    violation.kind,
                    ResourceErrorKind::UseAfterMove
                        | ResourceErrorKind::MoveBlockedByLoan
                        | ResourceErrorKind::ExternalSurvivor
                        | ResourceErrorKind::LoanConflict
                        | ResourceErrorKind::SharedConflict
                        | ResourceErrorKind::ExclusiveConflict
                );
                assert!(
                    allowed,
                    "{label}: unexpected resource violation {:?}",
                    violation.kind
                );
            }
            other => panic!("{label}: expected a resource violation, got {other:?}"),
        }
    }
}

#[test]
fn known_user_programs_check_successfully() {
    let fixtures = [
        "valid/touch1.lang",
        "valid/refcall.lang",
        "valid/reuse2.lang",
        "valid/reuse3.lang",
        "valid/reuse4.lang",
        "valid/set2.lang",
    ];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/regression");
    for fixture in fixtures {
        let path = root.join(fixture);
        let path_text = path.to_string_lossy().into_owned();
        let mut sources = SourceMap::new();
        let outcome = run_cli(
            ["check".to_owned(), path_text.clone()].into_iter(),
            &mut sources,
        );
        assert_eq!(
            outcome.code, 0,
            "{fixture}: expected check exit 0, got {} with {:#?}",
            outcome.code, outcome.diagnostics
        );
        assert!(
            outcome.diagnostics.is_empty(),
            "{fixture}: expected no diagnostics, got {:#?}",
            outcome.diagnostics
        );
    }
}

#[test]
fn repro_generated_seed_6840227780730312343_shared_drop_then_exclusive() {
    let seed = 6_840_227_780_730_312_343_u64;
    let text = "fn main() -> void {\n\
                let @x: i64 = 1;\n\
                let r = &x;\n\
                drop r;\n\
                let p = &mut x;\n\
                drop p;\n\
                }\n";
    let program =
        compile_source(&format!("repro_{seed}.lang"), text).unwrap_or_else(|diagnostics| {
            panic!("seed {seed}: source failed to compile: {diagnostics:#?}")
        });
    match check_main(program, &AnalysisLimits::default()) {
        Ok(_) => {}
        Err(diagnostics) => panic!(
            "DEFECT seed {seed}: dropping the only shared borrow still blocks a later exclusive borrow\n{text}\n{diagnostics:#?}"
        ),
    }
}
