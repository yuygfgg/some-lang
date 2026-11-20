//! Reusable MIR fixtures and helpers for integration tests.

use some_lang::diagnostic::Diagnostic;
use some_lang::ids::{BodyId, FieldId, LocalId, TypeDefId};
use some_lang::mir::{Place, Projection};
use some_lang::types::IntType;

use super::mir_builder::{ProgramBuilder, TestProgram};

/// A function body that writes an integer constant into its return local.
pub fn integer_constant_program() -> (TestProgram, BodyId) {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature =
        builder.register_signature(Vec::new(), i64_ty, some_lang::mir::BodyKind::Function);
    let body_id = builder.build_body(signature, some_lang::mir::BodyKind::Function, |body| {
        let scope = body.root_scope();
        let return_local = body.return_local(i64_ty, scope);
        let return_place = body.direct_place(return_local);
        body.block();
        let value = body.int_constant(i64_ty, 42);
        body.emit_constant(value, return_place);
        body.return_();
    });
    (builder.finish(), body_id)
}

/// A test-only nominal record identity.
pub fn record_definition(raw: u32) -> TypeDefId {
    TypeDefId::from_u32(raw)
}

/// A test-only record field identity.
pub fn record_field(raw: u32) -> FieldId {
    FieldId::from_u32(raw)
}

/// Build a place that projects the given record fields from a base local.
pub fn record_place(base: LocalId, fields: &[FieldId]) -> Place {
    Place::new(
        base,
        fields
            .iter()
            .copied()
            .map(Projection::Field)
            .collect::<Vec<_>>(),
    )
}

/// Build a place that projects the given tuple components from a base local.
pub fn tuple_place(base: LocalId, indices: &[u32]) -> Place {
    Place::new(
        base,
        indices
            .iter()
            .copied()
            .map(Projection::TupleField)
            .collect::<Vec<_>>(),
    )
}

/// Run MIR verification for a test program.
pub fn verify(program: &TestProgram) -> Vec<Diagnostic> {
    program.verify()
}

/// Assert that a test program verifies under the M1 structural rules.
pub fn assert_verified(program: &TestProgram) {
    let diagnostics = verify(program);
    let mut rendered = String::new();
    for diagnostic in &diagnostics {
        rendered.push_str(&diagnostic.render_plain(&program.sources));
    }
    assert!(diagnostics.is_empty(), "{rendered}");
}
