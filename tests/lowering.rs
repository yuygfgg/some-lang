//! Builder and verifier integration tests.
//!
//! Source lowering is not part of M1. This file exercises the shared MIR
//! contract directly: construct a typed body with the test builder, then run
//! structural verification.

mod support;

use some_lang::ids::{CallSiteId, LocalId};
use some_lang::mir::{BodyKind, CallArgument, CallTarget, Operand};
use some_lang::types::IntType;

use support::fixtures::{
    assert_verified, integer_constant_program, record_field, record_place, verify,
};
use support::mir_builder::ProgramBuilder;

#[test]
fn integer_constant_body_is_built_and_verified() {
    let (program, body_id) = integer_constant_program();
    let body = program.body(body_id).expect("fixture body");
    assert_eq!(body.kind, BodyKind::Function);
    assert_eq!(body.entry, body.blocks.iter().next().unwrap().0);
    assert_verified(&program);
}

#[test]
fn record_place_helpers_are_deterministic() {
    let place = record_place(LocalId::from_u32(3), &[record_field(1), record_field(2)]);
    assert_eq!(place.to_string(), "l3.f1.f2");
}

#[test]
fn verifier_reports_wrong_call_arity_through_the_builder() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);

    let mut body_builder = builder.body_builder(signature, BodyKind::Function);
    let body_id = body_builder.body_id();
    let scope = body_builder.root_scope();
    let return_local = body_builder.return_local(i64_ty, scope);
    let return_place = body_builder.direct_place(return_local);
    let argument = body_builder.temporary(i64_ty, scope);
    let entry = body_builder.block();
    body_builder.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(body_id),
        vec![CallArgument::value(Operand::local(argument))],
        return_place,
        entry,
    );
    let body = body_builder.finish();
    builder.add_body(body);
    let program = builder.finish();

    let diagnostics = verify(&program);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("argument")),
        "{diagnostics:?}"
    );
}
