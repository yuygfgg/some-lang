//! Regression coverage for analysis fixes:
//!
//! - Ending the last loan on a slot restores write authority.
//! - Intrinsic analysis dispatches through the prelude `IntrinsicKind`
//!   registry instead of names or hard-coded primitive `TypeId`s.
//! - Closure environment construction and callable calls are structured
//!   unsupported features rather than capability failures.

#[path = "support/program.rs"]
pub mod program;
mod support;

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use program::{checked as check_ok, compile};
use some_lang::analysis::{analyze_body, AnalysisLimits, ContextShape};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{analyze_main, check_main, run_cli, CompiledProgram, EXIT_SUCCESS};
use some_lang::ids::{CallSiteId, IntrinsicId};
use some_lang::mir::{BodyKind, CallTarget, TerminatorKind};
use some_lang::source::SourceMap;
use some_lang::types::prelude::{IntrinsicKind, Prelude};
use some_lang::types::{IntType, TypeInterner};
use support::mir_builder::ProgramBuilder;

fn has_capability(diagnostics: &[Diagnostic], code: CapabilityCode) -> bool {
    diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(code))
}

fn intrinsic_ids(program: &CompiledProgram) -> Vec<IntrinsicId> {
    let mut ids = Vec::new();
    for body in &program.bodies {
        for (_, block) in body.iter_blocks() {
            if let TerminatorKind::Call {
                target: CallTarget::Intrinsic(intrinsic),
                ..
            } = &block.terminator.kind
            {
                ids.push(*intrinsic);
            }
        }
    }
    ids
}

fn prelude_for_analysis() -> Prelude {
    let mut types = TypeInterner::new();
    Prelude::new(&mut types)
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-analysis-fix-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

#[test]
fn dropping_the_only_shared_borrow_restores_write_authority() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let r = &x;\n\
                      drop r;\n\
                      let p = &mut x;\n\
                      drop p;\n\
                  }\n";
    let program = compile("analysis_fix_drop_shared.lang", source);
    check_main(program, &AnalysisLimits::default())
        .expect("dropping the only shared borrow must restore exclusive access");
}

#[test]
fn scope_exit_shared_borrow_restores_write_authority() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      {\n\
                          let r = &x;\n\
                          let y: i64 = *r;\n\
                      }\n\
                      let p = &mut x;\n\
                      drop p;\n\
                  }\n";
    let program = compile("analysis_fix_scope_shared.lang", source);
    check_main(program, &AnalysisLimits::default())
        .expect("scope-exit cleanup must restore exclusive access");
}

#[test]
fn surviving_shared_borrow_blocks_exclusive_borrow() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let r = &x;\n\
                      let s = &x;\n\
                      drop r;\n\
                      let p = &mut x;\n\
                      drop p;\n\
                      drop s;\n\
                  }\n";
    let program = compile("analysis_fix_surviving_shared.lang", source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("a surviving shared loan must still block an exclusive borrow");
    assert!(
        has_capability(&diagnostics, CapabilityCode::ConflictingBorrow),
        "expected a borrow conflict for the blocked exclusive borrow, got {diagnostics:?}"
    );
}

#[test]
fn intrinsic_kind_registry_covers_every_registered_name() {
    let prelude = prelude_for_analysis();
    let expected = [
        ("array", IntrinsicKind::Array),
        ("len", IntrinsicKind::Len),
        ("push", IntrinsicKind::Push),
        ("remove", IntrinsicKind::Remove),
        ("clear", IntrinsicKind::Clear),
        ("boxed", IntrinsicKind::Boxed),
        ("unbox", IntrinsicKind::Unbox),
        ("matrix_from_values", IntrinsicKind::MatrixFromValues),
        ("matrix_rows", IntrinsicKind::MatrixRows),
        ("row_count", IntrinsicKind::RowCount),
        ("column_count", IntrinsicKind::ColumnCount),
        ("split_rows", IntrinsicKind::SplitRows),
        ("take_row", IntrinsicKind::TakeRow),
        ("append_rows", IntrinsicKind::AppendRows),
        ("try_row_layout", IntrinsicKind::TryRowLayout),
        ("element_mut", IntrinsicKind::ElementMut),
        ("recombine_rows", IntrinsicKind::RecombineRows),
        ("bit_cast", IntrinsicKind::BitCast),
        ("parse_i64", IntrinsicKind::ParseI64),
        ("abort", IntrinsicKind::Abort),
        ("split_at", IntrinsicKind::SplitAt),
        ("recombine_slices", IntrinsicKind::RecombineSlices),
        ("atomic", IntrinsicKind::AtomicNew),
        ("atomic_load", IntrinsicKind::AtomicLoad),
        ("atomic_store", IntrinsicKind::AtomicStore),
        ("atomic_exchange", IntrinsicKind::AtomicExchange),
        (
            "atomic_compare_exchange",
            IntrinsicKind::AtomicCompareExchange,
        ),
        ("atomic_fetch_add", IntrinsicKind::AtomicFetchAdd),
        ("atomic_fetch_sub", IntrinsicKind::AtomicFetchSub),
        ("spawn", IntrinsicKind::Spawn),
        ("task_group", IntrinsicKind::TaskGroupNew),
        ("spawn_in", IntrinsicKind::SpawnIn),
        ("join_group", IntrinsicKind::TaskGroupWait),
        ("join", IntrinsicKind::Join),
        ("request_cancel", IntrinsicKind::RequestCancel),
        ("cancel_requested", IntrinsicKind::CancelRequested),
        ("shared", IntrinsicKind::SharedNew),
        ("retain", IntrinsicKind::SharedRetain),
        ("try_claim", IntrinsicKind::SharedTryClaim),
        ("claim_mut", IntrinsicKind::ClaimMut),
        ("publish", IntrinsicKind::SharedPublish),
        ("release", IntrinsicKind::SharedRelease),
        ("model_unknown", IntrinsicKind::ModelUnknown),
        ("__meta_exchange", IntrinsicKind::HostExchange),
        ("__mem_replace", IntrinsicKind::MemReplace),
        ("__append_bytes", IntrinsicKind::AppendBytes),
        ("__strided", IntrinsicKind::Strided),
        ("__strided_mut", IntrinsicKind::StridedMut),
        ("__strided_len", IntrinsicKind::StridedLen),
        ("__strided_stride", IntrinsicKind::StridedStride),
        ("__strided_select", IntrinsicKind::StridedSelect),
        ("__strided_select_mut", IntrinsicKind::StridedSelectMut),
        ("__strided_slice", IntrinsicKind::StridedSlice),
        ("__strided_slice_mut", IntrinsicKind::StridedSliceMut),
        ("__split_strided", IntrinsicKind::SplitStrided),
        ("__lanes_mut", IntrinsicKind::LanesMut),
        ("__lane_count", IntrinsicKind::LaneCount),
        ("__split_lane", IntrinsicKind::SplitLane),
        ("ffi_is_null", IntrinsicKind::FfiIsNull),
    ];
    assert_eq!(prelude.intrinsics.len(), expected.len());
    for (name, kind) in expected {
        let definition = prelude
            .intrinsic_by_name(name)
            .unwrap_or_else(|| panic!("missing registered intrinsic {name}"));
        assert_eq!(definition.intrinsic_kind, kind, "kind for {name}");
        assert_eq!(
            prelude.kind(definition.id),
            Some(kind),
            "registry kind for {name}"
        );
        assert_eq!(
            prelude.kind_by_name(name),
            Some(kind),
            "name lookup kind for {name}"
        );
        assert_eq!(
            IntrinsicKind::from_registered_name(name),
            kind,
            "explicit name registry kind for {name}"
        );
    }
    assert_eq!(
        IntrinsicKind::from_registered_name("not_a_registered_intrinsic"),
        IntrinsicKind::Other
    );
}

#[test]
fn len_and_abort_are_dispatched_by_intrinsic_id() {
    let prelude = prelude_for_analysis();

    let len_program = compile(
        "analysis_fix_len_id.lang",
        "fn main() -> void { let n = len(\"ok\"); }\n",
    );
    let len_ids = intrinsic_ids(&len_program);
    assert_eq!(len_ids.len(), 1);
    assert_eq!(prelude.kind(len_ids[0]), Some(IntrinsicKind::Len));
    let len_report = analyze_main(&len_program, &AnalysisLimits::default())
        .expect("len analysis via its intrinsic id");
    assert!(!len_report.analysis.bad);
    assert!(!len_report.analysis.may_abort);

    let abort_program = compile(
        "analysis_fix_abort_id.lang",
        "fn main() -> void { abort(); }\n",
    );
    let abort_ids = intrinsic_ids(&abort_program);
    assert_eq!(abort_ids.len(), 1);
    assert_eq!(prelude.kind(abort_ids[0]), Some(IntrinsicKind::Abort));
    let abort_report = analyze_main(&abort_program, &AnalysisLimits::default())
        .expect("abort analysis via its intrinsic id");
    assert!(!abort_report.analysis.bad);
    assert!(abort_report.analysis.may_abort);
}

#[test]
fn supported_intrinsics_are_accepted_and_deferred_ones_are_structured_unsupported() {
    for (name, source) in [
        (
            "array/len/push/remove/clear",
            "fn main() -> void {\n\
                 let @a: Array<i64> = array::<i64>();\n\
                 push(&mut a, 1);\n\
                 let n = len(&a[..]);\n\
                 let removed = remove(&mut a, 0);\n\
                 clear(&mut a);\n\
             }\n",
        ),
        (
            "boxed/unbox",
            "fn main() -> void {\n\
                 let boxed_value = boxed(1);\n\
                 let payload: i64 = unbox(move boxed_value);\n\
             }\n",
        ),
        (
            "raw standard output",
            "import /fmt/raw as out; fn main() -> void { out::write_bytes(\"ok\"); out::write_i64(7); }\n",
        ),
        (
            "parse_i64",
            "fn main() -> void { let v = parse_i64(\"12\"); }\n",
        ),
        ("abort", "fn main() -> void { abort(); }\n"),
    ] {
        check_ok(name, source);
    }

    // Matrix construction, row views, and slice splitting all have checked
    // capability contracts.
    check_ok(
        "matrix_from_values",
        "fn main() -> void {\n\
             let m = matrix_from_values(1, 1, [1]);\n\
             drop m;\n\
         }\n",
    );
    check_ok(
        "split_at",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let pair = split_at(&mut a[..], 1);\n\
             drop pair;\n\
         }\n",
    );
}

#[test]
fn direct_closure_call_is_accepted() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 10;\n\
                      let add = |v: i64| v + offset;\n\
                      let y: i64 = add(2);\n\
                  }\n";
    let program = compile("analysis_fix_closure.lang", source);
    check_main(program, &AnalysisLimits::default()).expect("simple closure dispatch is analyzed");

    let temp = TempSource::new(source);
    let mut sources = SourceMap::new();
    let outcome = run_cli(
        ["check".to_owned(), temp.display()].into_iter(),
        &mut sources,
    );
    assert_eq!(outcome.code, EXIT_SUCCESS, "{:?}", outcome.diagnostics);
    assert!(outcome.diagnostics.is_empty());
}

#[test]
fn prior_bad_before_abort_remains_a_capability_rejection() {
    let source = "fn main() -> void {\n\
                      let @x: i64 = 1;\n\
                      let r = &mut x;\n\
                      let s = move r;\n\
                      let t = move r;\n\
                      abort();\n\
                  }\n";
    let program = compile("analysis_fix_abort_prior_bad.lang", source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("the Bad use-after-move must survive the later abort");
    assert!(
        has_capability(&diagnostics, CapabilityCode::UseAfterMove),
        "the use after move must still be reported even when a later abort may end execution: {diagnostics:?}"
    );
}

#[test]
fn single_body_intrinsic_dispatch_does_not_depend_on_the_destination_type() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let body_id = {
        let mut bb = builder.body_builder(signature, BodyKind::Function);
        let scope = bb.root_scope();
        let _return_local = bb.return_local(void_ty, scope);
        let destination = bb.temporary(i64_ty, scope);
        let destination_place = bb.direct_place(destination);
        let call_block = bb.block();
        let continuation = bb.block();
        bb.set_current(call_block);
        bb.call(
            CallSiteId::from_u32(0),
            CallTarget::Intrinsic(IntrinsicId::from_u32(17)),
            Vec::new(),
            destination_place,
            continuation,
        );
        bb.set_current(continuation);
        bb.return_();
        let body = bb.finish();
        let id = body.id;
        builder.add_body(body);
        id
    };
    let program = builder.finish();
    let body = program.body(body_id).expect("single body");
    let TerminatorKind::Call { destination, .. } = body.block(body.entry).unwrap().terminator.kind
    else {
        panic!("expected an intrinsic call");
    };
    let local = body.place(destination).unwrap().base;
    let shape = ContextShape::builder()
        .direct_local(local, some_lang::ids::SlotId::from_u32(0))
        .build();
    let analysis = analyze_body(body, &shape, &AnalysisLimits::default())
        .expect("single-body dispatch via intrinsic id");
    assert!(!analysis.bad);
    assert_eq!(analysis.return_states.len(), 1);
}

#[test]
fn analysis_outcomes_and_unsupported_reports_are_deterministic() {
    let print_source = "import /fmt/raw as out; fn main() -> void { out::write_i64(7); }\n";
    let first = analyze_main(
        &compile("analysis_fix_deterministic_a.lang", print_source),
        &AnalysisLimits::default(),
    )
    .expect("first analysis");
    let second = analyze_main(
        &compile("analysis_fix_deterministic_b.lang", print_source),
        &AnalysisLimits::default(),
    )
    .expect("second analysis");
    assert_eq!(
        first.analysis.processed_items,
        second.analysis.processed_items
    );
    assert_eq!(
        first.analysis.contexts.len(),
        second.analysis.contexts.len()
    );
    assert_eq!(first.analysis.bad, second.analysis.bad);
    assert_eq!(first.analysis.may_abort, second.analysis.may_abort);

    let closure_source = "fn main() -> void {\n\
                              let offset: i64 = 1;\n\
                              let add = |v: i64| v + offset;\n\
                              let y: i64 = add(2);\n\
                          }\n";
    let first = check_main(
        compile("analysis_fix_deterministic_c.lang", closure_source),
        &AnalysisLimits::default(),
    )
    .expect("first closure analysis");
    let second = check_main(
        compile("analysis_fix_deterministic_d.lang", closure_source),
        &AnalysisLimits::default(),
    )
    .expect("second closure analysis");
    assert_eq!(
        first.report.analysis.processed_items,
        second.report.analysis.processed_items
    );
    assert_eq!(
        first.report.analysis.contexts.len(),
        second.report.analysis.contexts.len()
    );
    assert_eq!(first.report.analysis.bad, second.report.analysis.bad);
    assert_eq!(
        first.report.analysis.may_abort,
        second.report.analysis.may_abort
    );
}
