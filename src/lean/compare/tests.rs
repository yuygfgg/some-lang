//! The Rust host drives both executions. Lean checks every frame before
//! each instruction and the final outcome, including aborts and pauses.

use super::{capture, lean, list, nat, run_checked, Captured, Owned, Result};
use crate::driver::CompiledProgram;
use crate::lean::proof::{load, prepare_entry};
use crate::runtime::{
    AbortReasonKind, ExecutionLimit, ExecutionOutcome, ObservedValue, RuntimeProgram,
};
use crate::types::{IntType, TypeKind};
use std::path::Path;
use AbortReasonKind::*;
use End::*;

const FUEL: u32 = 500_000;

type Value = Owned<lean::Value>;

#[derive(Debug, Clone, Copy)]
enum End {
    Unit,
    Returns,
    Aborts(AbortReasonKind, Option<usize>),
    Paused(u32),
}

fn source(file: &str, project_entry: &str) -> Result<CompiledProgram> {
    lean::initialize()?;
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("lean/Tests")
        .join(file);
    load(&path, project_entry)
}

struct Entry {
    runtime: RuntimeProgram,
    image: Captured,
    selector: String,
}

impl Entry {
    fn compile(program: &CompiledProgram, selector: &str) -> Result<Self> {
        let (mut runtime, root) = prepare_entry(program, capture::select(program, selector)?)?;
        let image = capture::compile(program, &mut runtime, root)?;
        let source = program
            .sources
            .file_name(program.file)
            .unwrap_or("<fixture>");
        Ok(Self {
            runtime,
            image,
            selector: format!("{source} {selector}"),
        })
    }

    fn from_file(file: &str, selector: &str) -> Self {
        source(file, "")
            .and_then(|p| Self::compile(&p, selector))
            .unwrap_or_else(|e| panic!("{file} {selector}: {e}"))
    }

    fn compare(&mut self, args: Owned<lean::Arguments>, expected: End) -> Result<String> {
        let fuel = match expected {
            Paused(limit) => limit,
            _ => FUEL,
        };
        let comparison = run_checked(
            &mut self.runtime,
            &self.image,
            args,
            fuel,
            |outcome, machine| {
                let matched = match (expected, outcome) {
                    (
                        Unit,
                        ExecutionOutcome::Returned {
                            value: ObservedValue::Unit,
                            ..
                        },
                    )
                    | (Returns, ExecutionOutcome::Returned { .. })
                    | (
                        Paused(_),
                        ExecutionOutcome::Incomplete {
                            limit: ExecutionLimit::Instructions,
                            ..
                        },
                    ) => true,
                    (Aborts(kind, body), ExecutionOutcome::Aborted { reason, .. }) => {
                        let mut ids = super::Identities::new(&self.image);
                        let actual = ids.body(machine, machine.activations().len() - 1).unwrap();
                        reason.kind == kind && body.is_none_or(|id| actual == id)
                    }
                    _ => false,
                };
                assert!(
                    matched,
                    "{} expected {expected:?}, got {outcome:?}",
                    self.selector
                );
            },
        )?;
        let report = lean::report(comparison).result()?.text();
        if let Paused(limit) = expected {
            assert_eq!(report, format!("Matched {limit} MIR steps."));
        }
        Ok(report)
    }

    #[track_caller]
    fn text(&mut self, args: &[&str], expected: End) {
        self.compare(
            lean::text_arguments(list(args.iter().map(|s| lean::string(s)))),
            expected,
        )
        .unwrap_or_else(|e| panic!("{} {args:?}: {e}", self.selector));
    }

    #[track_caller]
    fn values<const N: usize>(&mut self, args: [Value; N], expected: End) {
        self.compare(lean::value_arguments(list(args.into_iter())), expected)
            .unwrap_or_else(|e| panic!("{}: {e}", self.selector));
    }
}

#[test]
fn complete_programs() {
    for file in [
        "scalars.lang",
        "programs/aggregates.lang",
        "programs/arrays.lang",
        "programs/generic.lang",
        "programs/shared.lang",
        "programs/parameters.lang",
        "programs/exclusive.lang",
        "programs/calls.lang",
        "programs/slices.lang",
        "programs/relocate.lang",
        "programs/vacant_array.lang",
        "programs/split.lang",
        "../Examples/swap.lang",
        "../Examples/parse.lang",
        "../Examples/nested.lang",
        "../Examples/reverse.lang",
        "../Examples/closures.lang",
        "../Examples/reuse.lang",
        "../Examples/order.lang",
        "../Examples/disjoint.lang",
        "../Examples/owned.lang",
        "../Examples/arrays.lang",
        "../Examples/variants.lang",
        "../Examples/count.lang",
        "../Examples/ascii.lang",
        "../Examples/arithmetic.lang",
        "../Examples/floating.lang",
        "../Examples/search.lang",
        "../Examples/vacancy.lang",
        "programs/captured.lang",
    ] {
        Entry::from_file(file, "main").text(&[], Unit);
    }
    let project = source("programs/some.toml", "all-bytes").unwrap();
    Entry::compile(&project, "main").unwrap().text(&[], Unit);
}

#[test]
fn strided_views_preserve_physical_coordinates_and_lane_authority() {
    let program = source("programs/strided.lang", "").unwrap();
    let entry = |name| Entry::compile(&program, name).unwrap();
    entry("main").text(&[], Unit);
    let bounds = Aborts(BoundsFailure, None);
    let overflow = Aborts(ArithmeticOverflow, None);
    let max = "18446744073709551615";
    let mut read = entry("read_sample");
    read.text(&["[1,2,3,4]", "1", "2", "1"], Returns);
    read.text(&["[1,2]", "1", max, "0"], Returns);
    read.text(&["[1,2]", "2", "1", "0"], bounds);
    read.text(&["[1,2]", max, "1", "0"], bounds);
    let mut lanes = entry("first_two");
    for xs in ["[]", "[8]", "[4,5]", "[4,5,6]", "[4,5,6,7,8]"] {
        lanes.text(&[xs, "2"], Returns);
        lanes.text(&[xs, "5"], Returns);
    }
    lanes.text(&["[1]", "0"], bounds);
    lanes.text(&["[1]", "1"], bounds);
    lanes.text(&["[1]", max], Returns);
    let mut reborrow = entry("reborrow");
    reborrow.text(&["[2,4,6,8,10]", "2", "2"], Unit);
    reborrow.text(&["[1]", max, "1"], Unit);
    reborrow.text(&["[]", max, "1"], Unit);
    reborrow.text(&["[1]", max, "2"], overflow);
    reborrow.text(&["[1]", max, "0"], bounds);
    let mut partition = entry("partition");
    partition.text(&["[]", "0"], Returns);
    partition.text(&["[1,2,3,4,5]", "2"], Returns);
    partition.text(&["[1,2,3,4,5]", "3"], bounds);
    let mut slice = entry("run_length");
    slice.text(&["[1,2,3]", "2", "1", "1"], Returns);
    slice.text(&["[1,2,3]", "2", "0", "2"], bounds);
    slice.text(&["[1,2,3]", "2", "2", "1"], bounds);
    slice.text(&["[1]", max, "1", max], bounds);
    let mut select = entry("select");
    select.text(&["[]", "0", "0", "0", "1"], bounds);
    select.text(&["[1]", "1", "0", "1", "0"], bounds);
    select.text(&["[1]", "1", "1", "0", "1"], bounds);
    select.text(&["[1]", max, "1", "1", "1"], Returns);
    select.text(&["[]", max, "0", "0", "2"], overflow);
}

#[test]
fn assertion_visits_use_the_executing_machine() {
    for name in [
        "atomic",
        "closure",
        "effects",
        "generator",
        "generic",
        "loop",
        "main",
        "scalar",
        "sort_by",
        "stable_key",
        "stable_sort_by",
        "task",
    ] {
        Entry::from_file(&format!("assertions/{name}.lang"), "main").text(&[], Unit);
    }

    // The executable supplies only true. A separate entry lets us
    // compare the failing instruction and its abort reason as well.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("visits.lang");
    std::fs::write(
        &path,
        "fn visit(b: bool) -> void { #ok assert b; } fn main() -> void { visit(true); } prove { holds visit#ok; }",
    )
    .unwrap();
    let program = load(&path, "").unwrap();
    Entry::compile(&program, "main").unwrap().text(&[], Unit);
    Entry::compile(&program, "visit")
        .unwrap()
        .text(&["false"], Aborts(ProofAssertion, Some(0)));
}

#[test]
fn independent_calls() {
    let calls: &[(&str, &str, &[&str])] = &[
        ("../Examples/manual.lang", "keep", &["-9223372036854775808"]),
        ("programs/standalone.lang", "choose", &["false", "12", "21"]),
        ("programs/unsupported.lang", "maybe", &["true"]),
        ("programs/boundaries.lang", "guarded", &["42"]),
        ("programs/boundaries.lang", "escape", &["[8,21]"]),
        ("programs/overloads.lang", "switches", &[]),
        ("../Examples/disjoint.lang", "swap_ends", &["-3", "4", "7"]),
        ("programs/calls.lang", "swap", &["-6", "99"]),
        ("programs/calls.lang", "forward", &["91", "2"]),
        ("programs/calls.lang", "first_two", &["[3,6,5]"]),
        ("programs/arrays.lang", "read", &["[4,5,6]", "2"]),
        ("programs/relocate.lang", "unwrap_box", &["-8"]),
        ("programs/relocate.lang", "update_box", &["1", "42"]),
        ("../Examples/owned.lang", "positives", &["[-6,9,3,11]"]),
        ("../Examples/owned.lang", "mutate", &["[10,20]"]),
        ("../Examples/owned.lang", "mutate", &["[]"]),
        (
            "../Examples/parse.lang",
            "sum_decimal",
            &["-9223372036854775808", "+1"],
        ),
        (
            "../Examples/parse.lang",
            "sum_decimal",
            &["9223372036854775807", "-1"],
        ),
        (
            "../Examples/parse.lang",
            "sum_decimal",
            &["+1", "-9223372036854775809"],
        ),
        ("../Examples/parse.lang", "sum_decimal", &["", "1"]),
        ("../Examples/parse.lang", "parse_or", &["-000042", "9"]),
        ("../Examples/parse.lang", "parse_or", &["9.5", "9"]),
        (
            "../Examples/closures.lang",
            "adjusted",
            &["10", "2", "true", "true"],
        ),
        (
            "../Examples/closures.lang",
            "choose",
            &["10", "false", "true"],
        ),
        (
            "../Examples/closures.lang",
            "choose",
            &["10", "false", "false"],
        ),
        ("../Examples/floating.lang", "raw", &["0x7ff0000000000002"]),
        (
            "../Examples/floating.lang",
            "narrow_float",
            &["1.000000059604645"],
        ),
        (
            "../Examples/floating.lang",
            "quotient_f64",
            &["-1.0", "0.0"],
        ),
        (
            "../Examples/floating.lang",
            "truncate",
            &["-9223372036854775808"],
        ),
        ("../Examples/vacancy.lang", "replace", &["7", "true"]),
        ("../Examples/vacancy.lang", "replace", &["-1", "false"]),
        ("programs/vacant_array.lang", "finish", &["[]"]),
        ("programs/vacant_array.lang", "finish", &["[1,2]"]),
        ("programs/slices.lang", "add", &["[1,2]", "[-1,4]"]),
        ("programs/slices.lang", "remove_first", &["[13,5]"]),
        ("programs/slices.lang", "adjust", &["[]"]),
        ("programs/split.lang", "assign", &["[1,2,3]", "1"]),
        ("programs/parameters.lang", "at", &["[9,-4,7]", "1"]),
        (
            "../Examples/ascii.lang",
            "ascii::equal_ignore_case",
            &["Proof", "PROOF"],
        ),
        (
            "../Examples/ascii.lang",
            "ascii::equal_ignore_case",
            &["", ""],
        ),
        ("../Examples/ascii.lang", "ascii::digit_value", &["255"]),
        ("programs/captured.lang", "consume_box", &["-17"]),
        ("programs/captured.lang", "tick_box", &["40"]),
        ("programs/captured.lang", "grow_rows", &["12", "13"]),
        ("programs/captured.lang", "grow_rows", &["-3", "2"]),
        ("programs/captured.lang", "view_row", &["17"]),
        ("programs/captured.lang", "mixed", &["7", "-3"]),
    ];
    for group in calls.chunk_by(|a, b| a.0 == b.0) {
        let program = source(group[0].0, "").unwrap();
        for repeated in group.chunk_by(|a, b| a.1 == b.1) {
            let mut entry = Entry::compile(&program, repeated[0].1).unwrap();
            for &(_, _, args) in repeated {
                entry.text(args, Returns);
            }
        }
    }
}

#[test]
fn stop_reasons() {
    for (file, reason) in [
        ("programs/overflow.lang", ArithmeticOverflow),
        ("programs/abort.lang", SourceAbort),
        ("programs/bounds.lang", BoundsFailure),
    ] {
        Entry::from_file(file, "main").text(&[], Aborts(reason, Some(1)));
    }
    Entry::from_file("programs/loop.lang", "main").text(&[], Paused(500));
    Entry::from_file("programs/split.lang", "assign")
        .text(&["[1]", "2"], Aborts(BoundsFailure, None));
    let overflow = Aborts(ArithmeticOverflow, None);
    Entry::from_file("../Examples/parse.lang", "sum_decimal")
        .text(&["9223372036854775807", "1"], overflow);
    Entry::from_file("../Examples/closures.lang", "counter")
        .text(&["9223372036854775806"], overflow);
    Entry::from_file("../Examples/closures.lang", "adjusted")
        .text(&["9223372036854775806", "1", "false", "true"], overflow);
    Entry::from_file("programs/captured.lang", "tick_box").text(&["9223372036854775806"], overflow);
    let arithmetic = source("../Examples/arithmetic.lang", "").unwrap();
    for (selector, args, reason) in [
        ("narrow", &["-1"][..], ConversionFailure),
        ("quotient", &["10", "0"], DivisionByZero),
        ("residue", &["-128", "-1"], ArithmeticOverflow),
        ("shift_left", &["-2", "7"], ArithmeticOverflow),
        ("shift_right", &["1", "-1"], InvalidShift),
    ] {
        Entry::compile(&arithmetic, selector)
            .unwrap()
            .text(args, Aborts(reason, Some(0)));
    }
    let mut truncate = Entry::from_file("../Examples/floating.lang", "truncate");
    for value in ["nan", "inf", "-inf", "1e9999", "9223372036854775808"] {
        truncate.text(&[value], Aborts(ConversionFailure, None));
    }
}

#[test]
fn source_selectors() {
    let program = source("programs/overloads.lang", "").unwrap();
    for selector in ["swap", "algorithm::swap"] {
        let error = capture::select(&program, selector).unwrap_err();
        assert!(error.contains("ambiguous function"), "{error}");
    }
    for name in ["switches", "clone"] {
        let entry = capture::select(&program, name).unwrap();
        for prefix in ["overloads", "overloads.lang"] {
            let qualified = format!("{prefix}::{name}");
            assert_eq!(capture::select(&program, &qualified).unwrap(), entry);
        }
    }
}

#[test]
fn rejected_roots() {
    // The entry with an unconstrained Boolean must fail even if main passes true.
    for (file, selector, expected) in [
        ("scalars.lang", "absent", "unknown MIR function"),
        ("programs/invalid.lang", "read", "C004"),
        ("programs/cyclic.lang", "start", "specialization budget"),
        ("programs/boundaries.lang", "probe", "foreign model"),
        (
            "programs/boundaries.lang",
            "pretend",
            "foreign implementation",
        ),
        ("programs/generic.lang", "id", "non-generic"),
        ("programs/missing.lang", "missing", "missing.lang"),
    ] {
        let result = source(file, "").and_then(|p| Entry::compile(&p, selector));
        let Err(error) = result else {
            panic!("{file} unexpectedly accepted {selector}")
        };
        assert!(
            error.contains(expected),
            "{file} {selector} expected {expected}: {error}"
        );
    }
}

#[test]
fn full_runtime_roots() {
    for (file, selector) in [
        ("programs/unsupported.lang", "maybe"),
        ("programs/cyclic.lang", "children"),
        ("programs/boundaries.lang", "guarded"),
        ("programs/boundaries.lang", "escape"),
    ] {
        Entry::from_file(file, selector);
    }
    for file in [
        "programs/unsupported.lang",
        "programs/cyclic.lang",
        "programs/boundaries.lang",
        "programs/runtime_callables.lang",
        "programs/runtime_cells.lang",
        "programs/capture_loans.lang",
        "programs/runtime_extensions.lang",
        "programs/runtime_layouts.lang",
    ] {
        Entry::from_file(file, "main").text(&[], Unit);
    }
}

#[test]
fn finite_types_can_be_deeper_than_a_source_expression() {
    // Repeated assignments can build a type deeper than any single AST.
    // Exercise the two concrete type passes without an enormous fixture.
    let program = source("programs/cyclic.lang", "").unwrap();
    let mut runtime = crate::driver::build_runtime_program(&program);
    let boxed = program.definitions.prelude_type_ids().unwrap().boxed;
    let count = crate::mir::DEFAULT_MAX_LOWER_DEPTH + 6;
    let mut ty = runtime.types.i64();
    for _ in 0..count {
        ty = runtime.types.nominal(boxed, vec![ty]);
    }
    let concrete = crate::lean::callable::concrete(&mut runtime, ty, &Default::default()).unwrap();
    let mut layouts = crate::lean::layout::Layouts::new(&program.definitions).unwrap();
    let depth = layouts
        .check_type(&runtime.types, &program.definitions, concrete)
        .unwrap();
    assert_eq!(depth, count + 1);
    layouts.ty(&runtime.types, concrete).unwrap();
}

// Build host inputs with the same checked constructors as captured values.
// This includes bytes that cannot be represented by UTF-8 text arguments.
fn fields(values: impl DoubleEndedIterator<Item = Value>) -> Owned<lean::Fields> {
    values.rfold(lean::fields_nil(), |tail, head| {
        lean::fields_present(head, tail)
    })
}

fn integer(ty: IntType, bits: u64) -> Value {
    lean::value_int(ty.into(), bits)
}

fn byte_fields(xs: &[u8]) -> Owned<lean::Fields> {
    fields(xs.iter().map(|&x| integer(IntType::U8, x.into())))
}

fn bytes(xs: &[u8]) -> Value {
    lean::frozen_slice(lean::type_int(IntType::U8.into()), byte_fields(xs))
}

fn mutable_bytes(xs: &[u8]) -> Value {
    lean::unique_slice(lean::type_int(IntType::U8.into()), byte_fields(xs))
}

#[test]
fn byte_operations() {
    let program = source("../../std/bytes/bytes.lang", "").unwrap();
    let mut compare = Entry::compile(&program, "compare").unwrap();
    let samples: &[&[u8]] = &[&[], &[0], &[0, 128], &[0, 127, 255], &[255]];
    for xs in samples {
        for ys in samples {
            compare.values([bytes(xs), bytes(ys)], Returns);
        }
    }

    let mut append = Entry::compile(&program, "append").unwrap();
    let cases: &[(&[u8], usize, &[u8])] = &[
        (&[], 0, &[]),
        (&[], 0, &[255]),
        (&[], 0, &[1, 3, 7, 11, 19]),
        (&[255], 4, &[0, 128]),
        (&[1, 2], 3, &[3, 4]),
        (&[0, 0, 0], 3, &[0]),
    ];
    for &(xs, capacity, extra) in cases {
        let buffer = lean::value_array(
            lean::type_int(IntType::U8.into()),
            nat(capacity),
            byte_fields(xs),
        );
        append.values([lean::unique(buffer), bytes(extra)], Unit);
    }
}

#[test]
fn endian_conversions() {
    let program = source("../../std/bytes/bytes.lang", "").unwrap();
    for little in [true, false] {
        let mut read =
            Entry::compile(&program, if little { "read_le" } else { "read_be" }).unwrap();
        let mut write =
            Entry::compile(&program, if little { "write_le" } else { "write_be" }).unwrap();
        let values = [
            0xffu64,
            0x0080,
            0x123456,
            0x00800001,
            0x1020304050,
            0x123456789abc,
            0xfedcba98765432,
            0x8000000000000001,
            u64::MAX,
        ];
        for (i, value) in values.into_iter().enumerate() {
            let len = (i + 1).min(8);
            let data = if little {
                value.to_le_bytes()
            } else {
                value.to_be_bytes()
            };
            let xs = if little {
                &data[..len]
            } else {
                &data[8 - len..]
            };
            read.values([bytes(xs)], Returns);
            write.values(
                [
                    mutable_bytes(&[0xa5; 8][..len]),
                    integer(IntType::U64, value),
                ],
                Returns,
            );
            if len < 8 {
                write.values(
                    [mutable_bytes(xs), integer(IntType::U64, 1 << (len * 8))],
                    Returns,
                );
            }
        }
        for xs in [&[][..], &[0, 1, 2, 3, 4, 5, 6, 7, 8]] {
            read.values([bytes(xs)], Returns);
            write.values([mutable_bytes(xs), integer(IntType::U64, 0)], Returns);
        }
    }
}

#[test]
fn reversals() {
    let program = source("../Examples/reverse.lang", "").unwrap();
    let mut reverse = Entry::compile(&program, "reverse_bytes").unwrap();
    for n in 0..=32 {
        let xs = (0..n).map(|i| (57 * i + 127 * n) as u8).collect::<Vec<_>>();
        reverse.values([mutable_bytes(&xs)], Unit);
    }
    let mut window = Entry::compile(&program, "reverse_window").unwrap();
    let xs = [0, 128, 0, 255, 17];
    let len = xs.len() as u64;
    for start in 0..=len + 1 {
        for stop in 0..=len + 1 {
            let expected = if start <= stop && stop <= len {
                Unit
            } else {
                Aborts(BoundsFailure, None)
            };
            window.values(
                [
                    mutable_bytes(&xs),
                    integer(IntType::Usize, start),
                    integer(IntType::Usize, stop),
                ],
                expected,
            );
        }
    }
}

#[test]
fn searching_and_sorting() {
    let program = source("../Examples/order.lang", "").unwrap();
    let mut locate = Entry::compile(&program, "locate").unwrap();
    let samples: &[(&[u8], u8)] = &[
        (&[], 0),
        (&[0], 0),
        (&[1, 3], 0),
        (&[0, 3, 3, 127, 255], 3),
        (&[0, 3, 3, 127, 255], 4),
        (&[0, 3, 3, 127], 255),
        (&[255, 255], 255),
    ];
    for &(xs, key) in samples {
        locate.values([bytes(xs), integer(IntType::U8, key.into())], Returns);
    }
    let mut order = Entry::compile(&program, "order").unwrap();
    let mixed = (0..39).map(|i| ((i * 137 + 23) % 19) as u8).collect();
    for xs in [
        vec![],
        vec![0],
        vec![1, 0, 3, 0, 255],
        (0..24).collect(),
        (0..24).rev().collect(),
        mixed,
    ] {
        order.values([mutable_bytes(&xs)], Unit);
    }
}

// The checked graph owns the type and variant indices. Each fixture uses
// exactly one instantiation of every nominal type named below.
impl Entry {
    fn layout(&self, program: &CompiledProgram, name: &str) -> usize {
        let definition = program.definitions.type_def_id(name).unwrap();
        let mut layouts = self
            .image
            .layouts
            .indices
            .iter()
            .filter_map(|(&ty, &layout)| {
                matches!(self.runtime.types.resolve(ty),
                TypeKind::Nominal { definition: def, .. } if *def == definition)
                .then_some(layout)
            });
        let id = layouts
            .next()
            .unwrap_or_else(|| panic!("missing {name} layout"));
        assert!(layouts.next().is_none(), "ambiguous {name} layout");
        id
    }
}

fn record<const N: usize>(id: usize, values: [Value; N]) -> Value {
    lean::value_aggregate(nat(id), lean::no_tag(), fields(values.into_iter()))
}

fn int(n: i64) -> Value {
    integer(IntType::I64, n as u64)
}

fn row(n: i64, capacity: usize) -> Value {
    lean::value_array(
        lean::type_int(IntType::I64.into()),
        nat(capacity),
        fields([int(n)].into_iter()),
    )
}

fn boxed(n: i64) -> Value {
    lean::value_box(
        lean::type_int(IntType::I64.into()),
        fields([int(n)].into_iter()),
    )
}

#[test]
fn structured_inputs() {
    let inputs = source("../Examples/inputs.lang", "").unwrap();
    let mut choose = Entry::compile(&inputs, "choose").unwrap();
    let option = choose.layout(&inputs, "Option");
    let item = choose.layout(&inputs, "Item");
    let fallback = {
        let body = choose.runtime.body(choose.image.entry).unwrap();
        let sig = choose.runtime.signatures.get(body.signature).unwrap();
        choose.image.layouts.indices[&sig.parameters[1].passing_type]
    };
    let pair = || record(fallback, [int(1), int(2)]);
    let tags = choose.runtime.prelude().option.unwrap();
    let some = tags.some_variant.index();
    let none = tags.none_variant.index();
    let variant = |tag, xs| lean::value_aggregate(nat(option), lean::tag(nat(tag)), xs);
    let payload = fields([record(item, [int(27)])].into_iter());
    choose.values([variant(some, payload), pair()], Returns);
    choose.values([variant(none, lean::fields_nil()), pair()], Returns);

    // Invalid inputs must fail before Rust can read a vacant or missing field.
    for malformed in [
        variant(some, lean::fields_nil()),
        variant(9999, lean::fields_nil()),
        variant(some, lean::fields_vacant(lean::fields_nil())),
        pair(),
    ] {
        let args = lean::value_arguments(list([malformed, pair()].into_iter()));
        let error = choose.compare(args, Returns).unwrap_err();
        assert!(error.contains("invalid call"), "{error}");
    }

    let mut update = Entry::compile(&inputs, "update").unwrap();
    let item = update.layout(&inputs, "Item");
    let rows = lean::frozen_slice(
        lean::type_aggregate(nat(item)),
        fields([record(item, [int(3)])].into_iter()),
    );
    update.values([lean::unique(record(item, [int(1)])), rows], Returns);

    let mut sum = Entry::compile(&inputs, "sum").unwrap();
    let bundle = record(sum.layout(&inputs, "Bundle"), [row(6, 5), boxed(9)]);
    sum.values([bundle], Returns);
    Entry::compile(&inputs, "parse_tag")
        .unwrap()
        .values([bytes(&[0, 45, 51])], Returns);

    let mut grow = Entry::compile(&inputs, "grow").unwrap();
    let item = grow.layout(&inputs, "Item");
    for capacity in [1, 5] {
        let first = fields([record(item, [int(3)])].into_iter());
        let items = lean::value_array(lean::type_aggregate(nat(item)), nat(capacity), first);
        grow.values([lean::unique(items), record(item, [int(4)])], Returns);
    }

    let vacancy = source("../Examples/vacancy.lang", "").unwrap();
    let mut consume = Entry::compile(&vacancy, "consume").unwrap();
    let pair = record(consume.layout(&vacancy, "Pair"), [int(4), int(8)]);
    consume.values([lean::unique(pair)], Returns);
}

#[test]
fn nested_handles() {
    let nested = source("../Examples/nested.lang", "").unwrap();
    let mut get = Entry::compile(&nested, "get").unwrap();
    let ty = || lean::type_array(lean::type_int(IntType::I64.into()));
    let rows = || fields([row(11, 1), row(12, 1)].into_iter());
    let invalid = Aborts(BoundsFailure, None);
    for (i, j, end) in [(1, 0, Returns), (2, 0, invalid), (0, 1, invalid)] {
        get.values(
            [
                lean::frozen_slice(ty(), rows()),
                integer(IntType::Usize, i),
                integer(IntType::Usize, j),
            ],
            end,
        );
    }
    let table = lean::value_array(ty(), nat(4), rows());
    Entry::compile(&nested, "table_value")
        .unwrap()
        .values([table], Returns);
    let payload = lean::type_box(lean::type_int(IntType::I64.into()));
    let value = lean::value_box(payload, fields([boxed(12)].into_iter()));
    Entry::compile(&nested, "take_box")
        .unwrap()
        .values([value], Returns);
}
