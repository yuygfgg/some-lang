//! Structural verification for typed MIR.
//!
//! The verifier is read-only. It reports every independently checkable
//! structural problem as a deterministic `Vec<Diagnostic>`; it never deletes an
//! operation or repairs a CFG.
//!
//! Structural checks cover
//! - body entry, return local, signature, scopes, and local/place references;
//! - projection index locals and projection type consistency when a type table
//!   is supplied;
//! - every block target in gotos, branches, switches, calls, and suspensions;
//! - call destination and continuation validity, plus argument count and
//!   conventions when the target signature is known;
//! - generator-only terminators; and
//! - constant references when a constant pool is supplied.
//!
//! Finalization resolves draft operations before verification.

use std::collections::{BTreeMap, BTreeSet};

use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode};
use crate::ids::{BlockId, BodyId, LocalId, PlaceId, SourceRef, Span, TypeId};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::interner::TypeInterner;
use crate::types::{IntTypeExt, InternalType, ParameterContract, TypeKind};

use super::body::{
    ArgumentConvention, BinaryOp, BodyKind, CallArgument, CallTarget, CleanupSetTable, LocalRole,
    Operation, OperationKind, Signature, SignatureTable, TerminatorKind, TypedBody, UnaryOp,
};
use super::frames::{FrameLayout, FrameLayouts};
use super::place::{Operand, Place, Projection};
use super::{Assumption, ConstantPool};

mod cursor;
mod proof;

/// Read-only verification inputs shared by one or more bodies.
#[derive(Debug, Clone, Copy)]
pub struct VerifyContext<'a> {
    signatures: &'a SignatureTable,
    constants: Option<&'a ConstantPool>,
    types: Option<&'a TypeInterner>,
    definitions: Option<&'a Definitions>,
    frames: Option<&'a FrameLayouts>,
    cleanup_sets: Option<&'a CleanupSetTable>,
}

impl<'a> VerifyContext<'a> {
    /// Create a context that can check one body without extra tables.
    pub const fn new(signatures: &'a SignatureTable) -> Self {
        Self {
            signatures,
            constants: None,
            types: None,
            definitions: None,
            frames: None,
            cleanup_sets: None,
        }
    }

    /// Check constant references as well as structure.
    pub const fn with_constants(mut self, constants: &'a ConstantPool) -> Self {
        self.constants = Some(constants);
        self
    }

    /// Check projection types and reference conventions when possible.
    pub const fn with_types(mut self, types: &'a TypeInterner) -> Self {
        self.types = Some(types);
        self
    }

    /// Identify builtin `Box<T>` projections as well as reference types.
    pub const fn with_definitions(mut self, definitions: &'a Definitions) -> Self {
        self.definitions = Some(definitions);
        self
    }

    /// Check generator suspension states and frame layouts.
    pub const fn with_frames(mut self, frames: &'a FrameLayouts) -> Self {
        self.frames = Some(frames);
        self
    }

    /// Check explicit cleanup-set identities, roots, and survivors.
    pub const fn with_cleanup_sets(mut self, cleanup_sets: &'a CleanupSetTable) -> Self {
        self.cleanup_sets = Some(cleanup_sets);
        self
    }

    /// Verify one body. Direct calls to other bodies are not resolved.
    pub fn verify_body(&self, body: &TypedBody) -> Vec<Diagnostic> {
        self.verify_body_inner(body, None)
    }

    /// Verify a set of bodies, resolving direct calls across the set.
    pub fn verify_bodies<'b>(
        &self,
        bodies: impl IntoIterator<Item = &'b TypedBody>,
    ) -> Vec<Diagnostic> {
        let ordered: BTreeMap<BodyId, &'b TypedBody> =
            bodies.into_iter().map(|body| (body.id, body)).collect();
        let mut diagnostics = Vec::new();
        for body in ordered.values() {
            diagnostics.extend(self.verify_body_inner(body, Some(&ordered)));
        }
        diagnostics
    }

    fn verify_body_inner(
        &self,
        body: &TypedBody,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
    ) -> Vec<Diagnostic> {
        let mut issues = Vec::new();
        self.check_body(body, bodies, &mut issues);
        finish_issues(body.id, issues)
    }

    fn check_body(
        &self,
        body: &TypedBody,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        issues: &mut Vec<Issue>,
    ) {
        if body.kind == BodyKind::Generator {
            self.check_generator_body(body, issues);
        }
        if let Some(types) = self.types {
            let mut seen = BTreeSet::new();
            let mut pending = vec![body.entry];
            while let Some(next) = pending.pop() {
                if !seen.insert(next) {
                    continue;
                }
                let Some(block) = body.block(next) else {
                    continue;
                };
                match &block.terminator.kind {
                    TerminatorKind::Unreachable => issues.push(Issue::new(
                        block.terminator.source,
                        "reachable control flow ends in Unreachable",
                    )),
                    TerminatorKind::Call { destination, .. }
                        if self
                            .place_type(body, *destination)
                            .and_then(|ty| types.get(ty))
                            == Some(&TypeKind::Never) => {}
                    kind => pending.extend(super::successors(kind)),
                }
            }
        }

        match self.signatures.get(body.signature) {
            Some(signature) if signature.kind != body.kind => issues.push(Issue::new(
                SourceRef::new(Span::synthetic()),
                format!(
                    "body kind {:?} does not match signature kind {:?}",
                    body.kind, signature.kind
                ),
            )),
            Some(signature) if body.kind == BodyKind::Closure => {
                self.check_closure_signature(body, signature, issues);
            }
            Some(_) => {}
            None => issues.push(Issue::new(
                SourceRef::new(Span::synthetic()),
                format!("signature {} is not declared", body.signature),
            )),
        }

        if body.block(body.entry).is_none() {
            issues.push(Issue::new(
                SourceRef::new(Span::synthetic()),
                format!("entry block {} is not declared", body.entry),
            ));
        }
        if body.local(body.return_local).is_none() {
            issues.push(Issue::new(
                SourceRef::new(Span::synthetic()),
                format!("return local {} is not declared", body.return_local),
            ));
        }

        for (_, decl) in body.iter_locals() {
            if body.scope(decl.scope).is_none() {
                issues.push(Issue::new(
                    decl.source,
                    format!("local scope {} is not declared", decl.scope),
                ));
            }
        }

        for (scope_id, scope) in body.iter_scopes() {
            if let Some(set) = scope.cleanup_set {
                if let Some(table) = self.cleanup_sets {
                    match table.get(set) {
                        Some(data) if data.body == body.id && data.scope == Some(scope_id) => {}
                        Some(_) => issues.push(Issue::new(
                            SourceRef::new(Span::synthetic()),
                            format!("scope {scope_id} names cleanup set {set} owned by a different scope or body"),
                        )),
                        None => issues.push(Issue::new(
                            SourceRef::new(Span::synthetic()),
                            format!("scope {scope_id} names undeclared cleanup set {set}"),
                        )),
                    }
                }
            }
            if let Some(parent) = scope.parent {
                if parent == scope_id {
                    issues.push(Issue::new(
                        SourceRef::new(Span::synthetic()),
                        format!("scope {scope_id} is its own parent"),
                    ));
                } else if body.scope(parent).is_none() {
                    issues.push(Issue::new(
                        SourceRef::new(Span::synthetic()),
                        format!("parent scope {parent} of {scope_id} is not declared"),
                    ));
                }
            }
        }

        for (_, place) in body.iter_places() {
            let source = body
                .local(place.base)
                .map_or_else(|| SourceRef::new(Span::synthetic()), |decl| decl.source);
            self.check_place(body, place, source, issues);
        }

        cursor::verify(self, body, issues);
        proof::verify(body, issues);
        for (_, block) in body.iter_blocks() {
            for operation in &block.operations {
                self.check_operation(body, operation, bodies, issues);
            }
            self.check_terminator(
                body,
                block.terminator.source,
                &block.terminator.kind,
                bodies,
                issues,
            );
        }
    }

    fn check_closure_signature(
        &self,
        body: &TypedBody,
        signature: &Signature,
        issues: &mut Vec<Issue>,
    ) {
        let source = SourceRef::new(Span::synthetic());
        let parameter_locals = body
            .iter_locals()
            .filter(|(_, declaration)| declaration.role == LocalRole::Parameter)
            .count();
        if signature.parameters.len() != parameter_locals + 1 {
            issues.push(Issue::new(
                source,
                format!(
                    "closure signature declares {} parameter(s) but body has {parameter_locals} source parameter(s) plus the environment port",
                    signature.parameters.len()
                ),
            ));
        }
        let environment_local = body
            .iter_locals()
            .find(|(_, declaration)| declaration.role == LocalRole::Environment);
        if environment_local.is_none() {
            issues.push(Issue::new(
                source,
                "closure body has no hidden environment local",
            ));
        }
        if let (Some(types), Some(first)) = (self.types, signature.parameters.first()) {
            if !matches!(
                types.get(first.passing_type),
                Some(TypeKind::Internal(InternalType::CallableEnvironment))
            ) {
                issues.push(Issue::new(
                    source,
                    "closure signature's first parameter is not a callable environment",
                ));
            }

            let mut parameter_index = 1;
            for (_, declaration) in body.iter_locals() {
                if declaration.role != LocalRole::Parameter {
                    continue;
                }
                match signature.parameters.get(parameter_index) {
                    Some(parameter) if parameter.passing_type == declaration.ty => {}
                    Some(_) => issues.push(Issue::new(
                        source,
                        format!(
                            "closure parameter local {parameter_index} does not match the signature"
                        ),
                    )),
                    None => issues.push(Issue::new(
                        source,
                        "closure body has more source parameters than its signature",
                    )),
                }
                parameter_index += 1;
            }

            let return_type = body
                .local(body.return_local)
                .map(|declaration| declaration.ty);
            if return_type != Some(signature.result) {
                issues.push(Issue::new(
                    source,
                    "closure return local type does not match the signature result",
                ));
            }
        }
    }

    fn check_generator_body(&self, body: &TypedBody, issues: &mut Vec<Issue>) {
        let source = SourceRef::new(Span::synthetic());
        match self.signatures.get(body.signature) {
            Some(signature) if signature.yielded.is_none() => issues.push(Issue::new(
                source,
                "generator signature has no yielded type",
            )),
            Some(_) => {}
            None => {}
        }
        if let Some(types) = self.types {
            if let Some(declaration) = body.local(body.return_local) {
                if !matches!(types.get(declaration.ty), Some(TypeKind::Void)) {
                    issues.push(Issue::new(
                        declaration.source,
                        "generator return carrier must have type void",
                    ));
                }
            }
        }
        let Some(frames) = self.frames else {
            return;
        };
        let Some(layout) = frames.get(&body.id) else {
            issues.push(Issue::new(
                source,
                format!("generator body {} has no frame layout", body.id),
            ));
            return;
        };
        self.check_frame_layout(body, layout, issues);
    }

    fn check_frame_layout(&self, body: &TypedBody, layout: &FrameLayout, issues: &mut Vec<Issue>) {
        let source = SourceRef::new(Span::synthetic());
        if layout.generator != body.id {
            issues.push(Issue::new(
                source,
                format!(
                    "frame layout for body {} names generator {}",
                    body.id, layout.generator
                ),
            ));
        }
        for state in [layout.constructor_entry, layout.completed_state] {
            if state.index() >= layout.states.len() {
                issues.push(Issue::new(
                    source,
                    format!("frame state {state} is outside the layout state table"),
                ));
            }
        }
        let local_count = body.locals.iter().count();
        if layout.slots.len() != local_count {
            issues.push(Issue::new(
                source,
                format!(
                    "frame layout has {} slot(s) for {} generator local(s)",
                    layout.slots.len(),
                    local_count
                ),
            ));
        }
        for slot in &layout.slots {
            match body.local(slot.local) {
                Some(declaration) if declaration.ty == slot.ty => {}
                Some(_) => issues.push(Issue::new(
                    source,
                    format!("frame slot for local {} has the wrong type", slot.local),
                )),
                None => issues.push(Issue::new(
                    source,
                    format!("frame slot names undeclared local {}", slot.local),
                )),
            }
        }
        for state in &layout.states {
            if let Some(block) = state.resume_block {
                if body.block(block).is_none() {
                    issues.push(Issue::new(
                        source,
                        format!("frame state resumes at undeclared block {block}"),
                    ));
                }
            }
            for scope in &state.active_scopes {
                if body.scope(*scope).is_none() {
                    issues.push(Issue::new(
                        source,
                        format!("frame state names undeclared active scope {scope}"),
                    ));
                }
            }
        }
    }

    fn check_suspend_state(
        &self,
        body: &TypedBody,
        state: crate::ids::FrameStateId,
        continuation: BlockId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        let Some(frames) = self.frames else {
            return;
        };
        let Some(layout) = frames.get(&body.id) else {
            issues.push(Issue::new(
                source,
                format!("generator body {} has no frame layout", body.id),
            ));
            return;
        };
        let Some(frame_state) = layout.states.get(state.index()) else {
            issues.push(Issue::new(
                source,
                format!("suspend state {state} is outside the frame layout"),
            ));
            return;
        };
        if frame_state.resume_block != Some(continuation) {
            issues.push(Issue::new(
                source,
                format!("suspend state {state} does not resume at its continuation block"),
            ));
        }
    }

    fn check_yielded_type(
        &self,
        body: &TypedBody,
        yielded: Operand,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if self.types.is_none() {
            return;
        }
        let Some(signature) = self.signatures.get(body.signature) else {
            return;
        };
        let Some(expected) = signature.yielded else {
            return;
        };
        let Some(actual) = self.operand_type(body, yielded) else {
            return;
        };
        if actual != expected {
            issues.push(Issue::new(
                source,
                format!(
                    "suspend yields type {actual}, but the generator signature declares {expected}"
                ),
            ));
        }
    }

    fn check_operation(
        &self,
        body: &TypedBody,
        operation: &Operation,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        issues: &mut Vec<Issue>,
    ) {
        let source = operation.source;
        if let Err((span, message)) = Assumption::validate_all(
            &operation.assumptions,
            &operation.kind,
            &body.locals,
            &body.places,
            self.types,
            self.definitions,
        ) {
            issues.push(Issue::new(SourceRef::new(span), message));
        }
        match &operation.kind {
            OperationKind::ProofStart { .. } => {}
            OperationKind::ProofAssert { condition, .. } => {
                self.check_condition(body, *condition, source, "proof assertion", issues);
            }
            OperationKind::StorageLive(local) | OperationKind::StorageDead(local) => {
                self.check_local(body, *local, source, issues);
            }
            OperationKind::CheckPlace(place) => self.check_place_id(body, *place, source, issues),
            OperationKind::Constant { value, destination } => {
                self.check_place_id(body, *destination, source, issues);
                let operand = Operand::Constant(*value);
                self.check_operand(body, operand, source, issues);
                if let (Some(expected), Some(actual)) = (
                    self.place_type(body, *destination),
                    self.operand_type(body, operand),
                ) {
                    if !self.store_type_compatible(expected, actual, bodies) {
                        issues.push(Issue::new(
                            source,
                            "constant type does not match the destination",
                        ));
                    }
                }
            }
            OperationKind::Copy {
                source: from,
                destination,
            }
            | OperationKind::Move {
                source: from,
                destination,
            } => {
                self.check_place_id(body, *from, source, issues);
                self.check_place_id(body, *destination, source, issues);
                if let (Some(expected), Some(actual)) = (
                    self.place_type(body, *destination),
                    self.place_type(body, *from),
                ) {
                    if !self.store_type_compatible(expected, actual, bodies) {
                        issues.push(Issue::new(
                            source,
                            "copy or move source type does not match the destination",
                        ));
                    }
                }
            }
            OperationKind::Borrow {
                source: from,
                destination,
                ..
            } => {
                self.check_place_id(body, *from, source, issues);
                self.check_place_id(body, *destination, source, issues);
            }
            OperationKind::Construct {
                kind,
                fields,
                destination,
            } => {
                self.check_aggregate(body, kind, fields, *destination, bodies, source, issues);
                if let super::body::AggregateKind::ClosureEnvironment { body: closure } = kind {
                    if let Some(bodies) = bodies {
                        match bodies.get(closure) {
                            Some(closure_body) if closure_body.kind == BodyKind::Closure => {}
                            Some(_) => issues.push(Issue::new(
                                source,
                                format!(
                                    "closure environment names body {closure}, which is not a closure"
                                ),
                            )),
                            None => issues.push(Issue::new(
                                source,
                                format!("closure environment names undeclared body {closure}"),
                            )),
                        }
                    }
                }
                match kind {
                    super::body::AggregateKind::InlineArray { element, length } => {
                        if *length != fields.len() as u64 {
                            issues.push(Issue::new(
                                source,
                                format!(
                                    "inline array construction has {} field(s) but length {length}",
                                    fields.len()
                                ),
                            ));
                        }
                        self.check_array_fields(body, *element, fields, bodies, source, issues);
                    }
                    super::body::AggregateKind::Array { element } => {
                        self.check_array_fields(body, *element, fields, bodies, source, issues);
                    }
                    _ => {}
                }
                for field in fields {
                    self.check_operand(body, *field, source, issues);
                }
                self.check_place_id(body, *destination, source, issues);
            }
            OperationKind::Unary {
                op,
                argument,
                destination,
            } => {
                self.check_operand(body, *argument, source, issues);
                self.check_place_id(body, *destination, source, issues);
                if let Some(input) = self.operand_kind(body, *argument) {
                    let valid = match (op, input) {
                        (UnaryOp::Not, TypeKind::Bool)
                        | (UnaryOp::BitNot | UnaryOp::Plus, TypeKind::Integer(_))
                        | (UnaryOp::Neg | UnaryOp::Plus, TypeKind::Float(_)) => true,
                        (UnaryOp::Neg, TypeKind::Integer(ty)) => ty.is_signed(),
                        _ => false,
                    };
                    if valid {
                        self.check_scalar_result(body, *destination, input, source, issues);
                    } else {
                        issues.push(Issue::new(
                            source,
                            "invalid operand type for unary operation",
                        ));
                    }
                }
            }
            OperationKind::Convert {
                argument,
                target,
                destination,
            } => {
                self.check_operand(body, *argument, source, issues);
                self.check_place_id(body, *destination, source, issues);
                if self
                    .operand_kind(body, *argument)
                    .is_some_and(|kind| !matches!(kind, TypeKind::Integer(_) | TypeKind::Float(_)))
                {
                    issues.push(Issue::new(source, "conversion operand is not numeric"));
                }
                self.check_scalar_result(body, *destination, &target.type_kind(), source, issues);
            }
            OperationKind::Binary {
                op,
                left,
                right,
                destination,
                ..
            } => {
                self.check_operand(body, *left, source, issues);
                self.check_operand(body, *right, source, issues);
                self.check_place_id(body, *destination, source, issues);
                if let (Some(lhs), Some(rhs)) = (
                    self.operand_kind(body, *left),
                    self.operand_kind(body, *right),
                ) {
                    match binary_result(*op, lhs, rhs) {
                        Ok(ty) => self.check_scalar_result(body, *destination, ty, source, issues),
                        Err(message) => issues.push(Issue::new(source, message)),
                    }
                }
            }
            OperationKind::Store {
                destination,
                incoming,
            } => {
                self.check_local(body, *destination, source, issues);
                self.check_operand(body, *incoming, source, issues);
                if let (Some(_), Some(destination_ty), Some(incoming_ty)) = (
                    self.types,
                    body.local_type(*destination).copied(),
                    self.operand_type(body, *incoming),
                ) {
                    if !self.store_type_compatible(destination_ty, incoming_ty, bodies) {
                        issues.push(Issue::new(
                            source,
                            "Store operand type does not match the destination local",
                        ));
                    }
                }
            }
            OperationKind::Drop { target, .. } => {
                self.check_place_id(body, *target, source, issues);
            }
            OperationKind::Cleanup { set, .. } => {
                if let Some(table) = self.cleanup_sets {
                    match table.get(*set) {
                        Some(data) => {
                            if data.body != body.id {
                                issues.push(Issue::new(
                                    source,
                                    format!(
                                        "cleanup set {set} belongs to body {}, not {}",
                                        data.body, body.id
                                    ),
                                ));
                            }
                            let mut seen = BTreeSet::new();
                            for root in &data.roots {
                                self.check_place_id(body, *root, source, issues);
                                if !seen.insert(*root) {
                                    issues.push(Issue::new(
                                        source,
                                        format!("cleanup set {set} repeats root place {root}"),
                                    ));
                                }
                                if data.is_survivor(*root) {
                                    issues.push(Issue::new(
                                        source,
                                        format!("cleanup set {set} includes surviving carrier {root} as a root"),
                                    ));
                                }
                            }
                            let mut survivors = BTreeSet::new();
                            for survivor in &data.survivors {
                                self.check_place_id(body, *survivor, source, issues);
                                if !survivors.insert(*survivor) {
                                    issues.push(Issue::new(
                                        source,
                                        format!(
                                            "cleanup set {set} repeats survivor place {survivor}"
                                        ),
                                    ));
                                }
                            }
                            for boundary in &data.scope_boundaries {
                                self.check_scope_id(body, *boundary, source, issues);
                            }
                            if let Some(scope) = data.scope {
                                self.check_scope_id(body, scope, source, issues);
                            }
                        }
                        None => issues.push(Issue::new(
                            source,
                            format!("cleanup operation names undeclared cleanup set {set}"),
                        )),
                    }
                }
            }
        }
    }

    fn check_condition(
        &self,
        body: &TypedBody,
        condition: Operand,
        source: SourceRef,
        context: &str,
        issues: &mut Vec<Issue>,
    ) {
        self.check_operand(body, condition, source, issues);
        if self
            .operand_kind(body, condition)
            .is_some_and(|ty| *ty != TypeKind::Bool)
        {
            issues.push(Issue::new(
                source,
                format!("{context} condition is not Boolean"),
            ));
        }
    }

    fn check_terminator(
        &self,
        body: &TypedBody,
        source: SourceRef,
        kind: &TerminatorKind,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        issues: &mut Vec<Issue>,
    ) {
        match kind {
            TerminatorKind::Goto(target) => self.check_block(body, *target, source, issues),
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } => {
                self.check_condition(body, *condition, source, "branch", issues);
                self.check_block(body, *then_block, source, issues);
                self.check_block(body, *else_block, source, issues);
            }
            TerminatorKind::SwitchTag { value, targets } => {
                self.check_place_id(body, *value, source, issues);
                if let (Some(ty), Some(types), Some(definitions)) =
                    (self.place_type(body, *value), self.types, self.definitions)
                {
                    let variants = match types.get(ty) {
                        Some(TypeKind::Nominal { definition, .. }) => {
                            definitions.type_def(*definition).and_then(|d| d.variants())
                        }
                        _ => None,
                    };
                    if !variants.is_some_and(|variants| {
                        let declared: BTreeSet<_> = variants.iter().map(|v| v.id).collect();
                        targets.iter().all(|(id, _)| declared.contains(id))
                    }) {
                        issues.push(Issue::new(
                            source,
                            "switch targets must belong to the operand's enum",
                        ));
                    }
                }
                let mut seen = BTreeSet::new();
                for (variant, block) in targets {
                    self.check_block(body, *block, source, issues);
                    if !seen.insert(*variant) {
                        issues.push(Issue::new(
                            source,
                            format!("switch target variant {variant} is repeated"),
                        ));
                    }
                }
            }
            TerminatorKind::Call {
                target,
                arguments,
                destination,
                continuation,
                type_arguments,
                ..
            } => {
                self.check_call_target(body, target, source, bodies, issues);
                self.check_parallel_call(
                    body,
                    target,
                    arguments,
                    *destination,
                    type_arguments,
                    bodies,
                    source,
                    issues,
                );
                if matches!(target, CallTarget::Callable(_)) {
                    match arguments.first() {
                        Some(first)
                            if first.convention == ArgumentConvention::CallableEnvironment => {}
                        Some(_) => issues.push(Issue::new(
                            source,
                            "callable call must pass the hidden environment as its first argument",
                        )),
                        None => issues.push(Issue::new(
                            source,
                            "callable call must pass a hidden environment argument",
                        )),
                    }
                }
                for argument in arguments {
                    self.check_operand(body, argument.operand, source, issues);
                }
                self.check_place_id(body, *destination, source, issues);
                self.check_block(body, *continuation, source, issues);

                if let Some(signature) = self.call_signature(body, target, bodies) {
                    self.check_call_arguments(signature, arguments, source, issues);
                    self.check_call_type_arguments(signature, type_arguments, source, issues);
                }
            }
            TerminatorKind::Return => {
                self.check_local(body, body.return_local, source, issues);
            }
            TerminatorKind::Suspend {
                yielded,
                state,
                continuation,
            } => {
                if body.kind != BodyKind::Generator {
                    issues.push(Issue::new(
                        source,
                        "suspend terminator appears outside a generator body",
                    ));
                } else {
                    self.check_suspend_state(body, *state, *continuation, source, issues);
                    self.check_yielded_type(body, *yielded, source, issues);
                }
                self.check_operand(body, *yielded, source, issues);
                self.check_block(body, *continuation, source, issues);
            }
            TerminatorKind::CompleteGenerator => {
                if body.kind != BodyKind::Generator {
                    issues.push(Issue::new(
                        source,
                        "complete-generator terminator appears outside a generator body",
                    ));
                }
            }
            TerminatorKind::Abort | TerminatorKind::Unreachable => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_parallel_call(
        &self,
        body: &TypedBody,
        target: &CallTarget,
        arguments: &[CallArgument],
        destination: PlaceId,
        type_arguments: &[TypeId],
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        use crate::types::infer::TypeTerm;
        use crate::types::prelude::IntrinsicKind;
        let (Some(defs), Some(types)) = (self.definitions, self.types) else {
            return;
        };
        let builtin = |kind| {
            defs.intrinsics()
                .iter()
                .find(|def| def.intrinsic_kind == kind)
        };
        let definition = match target {
            CallTarget::Spawn => builtin(IntrinsicKind::Spawn),
            CallTarget::SpawnIn => builtin(IntrinsicKind::SpawnIn),
            CallTarget::Join => builtin(IntrinsicKind::Join),
            CallTarget::Intrinsic(id) => defs
                .intrinsic(*id)
                .filter(|def| def.intrinsic_kind.is_parallel()),
            _ => None,
        };
        let Some(def) = definition else { return };
        if matches!(target, CallTarget::Intrinsic(_))
            && matches!(
                def.intrinsic_kind,
                IntrinsicKind::Spawn | IntrinsicKind::SpawnIn | IntrinsicKind::Join
            )
        {
            issues.push(Issue::new(
                source,
                "task creation and join require their dedicated call targets",
            ));
            return;
        }
        if type_arguments.len() != def.generics.len() || arguments.len() != def.params.len() {
            issues.push(Issue::new(
                source,
                format!("invalid argument count for {}", def.name),
            ));
            return;
        }
        let bindings = def
            .generics
            .iter()
            .zip(type_arguments)
            .map(|(parameter, ty)| (parameter.id, TypeTerm::from_type(*ty, types)))
            .collect();
        let instantiate =
            |ty| super::lower::substitute_term(TypeTerm::from_type(ty, types), &bindings);
        for (arg, param) in arguments.iter().zip(&def.params) {
            let convention = match types.get(param.ty) {
                Some(TypeKind::Reference { mode, .. }) => ArgumentConvention::Reference(*mode),
                _ => ArgumentConvention::Value,
            };
            if arg.convention != convention {
                issues.push(Issue::new(
                    source,
                    format!("invalid argument convention for {}", def.name),
                ));
            }
            let Some(actual) = self.operand_type(body, arg.operand) else {
                continue;
            };
            let valid = if matches!(target, CallTarget::Spawn | CallTarget::SpawnIn)
                && matches!(types.get(param.ty), Some(TypeKind::Function(_)))
            {
                let expected_result = type_arguments.first().copied().unwrap_or(def.result);
                self.callable_shape(actual, bodies).is_some_and(|shape| {
                    shape.parameters.is_empty()
                        && shape.result.is_none_or(|result| {
                            self.store_type_compatible(expected_result, result, bodies)
                        })
                })
            } else {
                TypeTerm::from_type(actual, types) == instantiate(param.ty)
            };
            if !valid {
                issues.push(Issue::new(
                    source,
                    format!("invalid argument type for {}", def.name),
                ));
            }
        }
        if self
            .place_type(body, destination)
            .is_some_and(|actual| TypeTerm::from_type(actual, types) != instantiate(def.result))
        {
            issues.push(Issue::new(
                source,
                format!("invalid result type for {}", def.name),
            ));
        }
        if let Some(ty) = type_arguments.first() {
            if let Some(integers_only) = def.intrinsic_kind.atomic_integers_only() {
                let valid = matches!(types.get(*ty), Some(TypeKind::Integer(_)))
                    || (!integers_only && matches!(types.get(*ty), Some(TypeKind::Bool)));
                if !valid {
                    issues.push(Issue::new(
                        source,
                        format!("invalid scalar type for {}", def.name),
                    ));
                }
            }
        }
    }

    fn check_call_target(
        &self,
        body: &TypedBody,
        target: &CallTarget,
        source: SourceRef,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        issues: &mut Vec<Issue>,
    ) {
        match target {
            CallTarget::Direct(id) => {
                if *id != body.id {
                    if let Some(bodies) = bodies {
                        if bodies.get(id).is_none() {
                            issues.push(Issue::new(
                                source,
                                format!("call target body {id} is not declared"),
                            ));
                        }
                    }
                }
            }
            CallTarget::GeneratorConstructor(id) => {
                if let Some(bodies) = bodies {
                    match bodies.get(id) {
                        Some(target) if target.kind == BodyKind::Generator => {}
                        Some(_) => issues.push(Issue::new(
                            source,
                            format!("generator constructor target body {id} is not a generator"),
                        )),
                        None => issues.push(Issue::new(
                            source,
                            format!("call target body {id} is not declared"),
                        )),
                    }
                }
            }
            CallTarget::Callable(place) => {
                self.check_place_id(body, *place, source, issues);
            }
            CallTarget::GeneratorResume { frame: place } => {
                self.check_place_id(body, *place, source, issues);
                self.check_resume_frame_type(body, *place, source, issues);
            }
            CallTarget::Spawn
            | CallTarget::SpawnIn
            | CallTarget::Join
            | CallTarget::Intrinsic(_) => {}
        }
    }

    fn check_resume_frame_type(
        &self,
        body: &TypedBody,
        place: PlaceId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        let Some(types) = self.types else {
            return;
        };
        let Some(value) = body.place(place) else {
            return;
        };
        let Some(mut ty) = body.local_type(value.base).copied() else {
            return;
        };
        for projection in &value.projections {
            match projection {
                Projection::Dereference => match types.get(ty) {
                    Some(TypeKind::Reference { target, .. }) => ty = *target,
                    Some(TypeKind::Nominal {
                        definition,
                        arguments,
                    }) if self.is_box_type(*definition) => match arguments.first().copied() {
                        Some(payload) => ty = payload,
                        None => {
                            issues.push(Issue::new(
                                source,
                                "resume frame place dereferences a box without a payload type",
                            ));
                            return;
                        }
                    },
                    Some(TypeKind::Internal(InternalType::CallableEnvironment)) => return,
                    Some(TypeKind::Nominal { .. }) if self.definitions.is_none() => return,
                    _ => {
                        issues.push(Issue::new(
                            source,
                            "resume frame place dereferences a non-reference",
                        ));
                        return;
                    }
                },
                _ => return,
            }
        }
        match types.get(ty) {
            Some(TypeKind::GeneratorFrame { .. }) => {}
            Some(TypeKind::Reference { mode, target }) => match types.get(*target) {
                Some(TypeKind::GeneratorFrame { .. }) => {
                    if *mode != crate::types::RefMode::Exclusive {
                        issues.push(Issue::new(
                            source,
                            "resume requires an exclusive generator reference",
                        ));
                    }
                }
                _ => issues.push(Issue::new(
                    source,
                    "resume argument does not refer to a generator frame",
                )),
            },
            _ => issues.push(Issue::new(
                source,
                "resume argument is not a generator frame or exclusive frame reference",
            )),
        }
    }

    fn call_signature(
        &self,
        body: &TypedBody,
        target: &CallTarget,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
    ) -> Option<&Signature> {
        let signature_id = match target {
            CallTarget::Direct(id) | CallTarget::GeneratorConstructor(id) => {
                if *id == body.id {
                    Some(body.signature)
                } else {
                    bodies
                        .and_then(|bodies| bodies.get(id))
                        .map(|body| body.signature)
                }
            }
            CallTarget::Callable(_)
            | CallTarget::Spawn
            | CallTarget::SpawnIn
            | CallTarget::Join
            | CallTarget::GeneratorResume { .. }
            | CallTarget::Intrinsic(_) => None,
        }?;
        self.signatures.get(signature_id)
    }

    fn check_call_arguments(
        &self,
        signature: &Signature,
        arguments: &[CallArgument],
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if arguments.len() != signature.parameters.len() {
            issues.push(Issue::new(
                source,
                format!(
                    "call passes {} argument(s), signature expects {}",
                    arguments.len(),
                    signature.parameters.len()
                ),
            ));
        }

        for (index, (argument, parameter)) in arguments
            .iter()
            .zip(signature.parameters.iter())
            .enumerate()
        {
            if argument.convention.is_vacant() && !parameter.permits_vacancy_on_error {
                issues.push(Issue::new(
                    source,
                    format!("argument {index} is vacant but the parameter does not permit vacancy"),
                ));
            }

            let Some(types) = self.types else {
                continue;
            };
            let Some(passing_type) = types.get(parameter.passing_type) else {
                continue;
            };
            match passing_type {
                TypeKind::Reference { mode, .. } => {
                    let expected = ArgumentConvention::Reference(*mode);
                    if argument.convention != expected && !argument.convention.is_vacant() {
                        issues.push(Issue::new(
                            source,
                            format!(
                                "argument {index} convention {:?} does not match reference mode {mode:?}",
                                argument.convention
                            ),
                        ));
                    }
                }
                TypeKind::Bool
                | TypeKind::Void
                | TypeKind::Never
                | TypeKind::Integer(_)
                | TypeKind::Float(_)
                | TypeKind::Tuple(_)
                | TypeKind::InlineArray { .. }
                | TypeKind::Slice { .. }
                | TypeKind::Nominal { .. }
                | TypeKind::Function(_)
                | TypeKind::Closure { .. }
                | TypeKind::GeneratorFrame { .. }
                | TypeKind::Parameter(_)
                | TypeKind::Internal(_) => {
                    if argument.convention.reference_mode().is_some() {
                        issues.push(Issue::new(
                            source,
                            format!(
                                "argument {index} passes a reference to a non-reference parameter"
                            ),
                        ));
                    }
                }
            }
        }
    }

    fn check_call_type_arguments(
        &self,
        signature: &Signature,
        type_arguments: &[TypeId],
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        let expected = signature.generic_params.len();
        if type_arguments.len() != expected {
            issues.push(Issue::new(
                source,
                format!(
                    "call passes {} type argument(s), signature expects {}",
                    type_arguments.len(),
                    expected
                ),
            ));
        }

        if let Some(types) = self.types {
            for (index, ty) in type_arguments.iter().enumerate() {
                if types.get(*ty).is_none() {
                    issues.push(Issue::new(
                        source,
                        format!("call type argument {index} refers to undeclared type {ty}"),
                    ));
                }
            }
        }
    }

    fn operand_kind(&self, body: &TypedBody, operand: Operand) -> Option<&'a TypeKind> {
        self.types?.get(self.operand_type(body, operand)?)
    }

    fn check_scalar_result(
        &self,
        body: &TypedBody,
        destination: PlaceId,
        expected: &TypeKind,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if self
            .place_type(body, destination)
            .and_then(|ty| self.types?.get(ty))
            .is_some_and(|actual| actual != expected)
        {
            issues.push(Issue::new(
                source,
                "scalar result type does not match the destination",
            ));
        }
    }

    fn check_operand(
        &self,
        body: &TypedBody,
        operand: Operand,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        match operand {
            Operand::Local(local) => self.check_local(body, local, source, issues),
            Operand::Constant(constant) => {
                if let Some(pool) = self.constants {
                    match pool.get(constant) {
                        None => issues.push(Issue::new(
                            source,
                            format!("constant {constant} is not declared"),
                        )),
                        Some(value)
                            if self.types.is_some_and(|types| {
                                value.type_id(types).and_then(|id| types.get(id)).is_none()
                            }) =>
                        {
                            issues.push(Issue::new(
                                source,
                                format!("constant {constant} has no declared type"),
                            ))
                        }
                        Some(_) => {}
                    }
                }
            }
        }
    }

    fn check_local(
        &self,
        body: &TypedBody,
        local: LocalId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if body.local(local).is_none() {
            issues.push(Issue::new(source, format!("local {local} is not declared")));
        }
    }

    fn check_block(
        &self,
        body: &TypedBody,
        block: BlockId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if body.block(block).is_none() {
            issues.push(Issue::new(source, format!("block {block} is not declared")));
        }
    }

    fn is_box_type(&self, definition: crate::ids::TypeDefId) -> bool {
        self.definitions
            .and_then(|definitions| definitions.type_def(definition))
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Box)
    }

    fn check_scope_id(
        &self,
        body: &TypedBody,
        scope: crate::ids::ScopeId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        if body.scope(scope).is_none() {
            issues.push(Issue::new(source, format!("scope {scope} is not declared")));
        }
    }

    fn check_place_id(
        &self,
        body: &TypedBody,
        place: PlaceId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        let Some(value) = body.place(place) else {
            issues.push(Issue::new(source, format!("place {place} is not declared")));
            return;
        };
        self.check_place(body, value, source, issues);
    }

    fn check_place(
        &self,
        body: &TypedBody,
        place: &Place,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        self.check_local(body, place.base, source, issues);
        let mut current = body.local_type(place.base).copied();
        let mut known = current.is_some();

        for projection in &place.projections {
            match projection {
                Projection::Field(_) | Projection::VariantPayload(..) => {
                    known = false;
                }
                Projection::TupleField(index) => {
                    if known {
                        if let (Some(types), Some(ty)) = (self.types, current) {
                            match types.get(ty) {
                                Some(TypeKind::Tuple(elements)) => {
                                    if let Some(element) = elements.get(*index as usize) {
                                        current = Some(*element);
                                    } else {
                                        issues.push(Issue::new(
                                            source,
                                            format!(
                                                "tuple projection {index} is outside tuple arity {}",
                                                elements.len()
                                            ),
                                        ));
                                        known = false;
                                    }
                                }
                                Some(_) => {
                                    issues.push(Issue::new(
                                        source,
                                        format!(
                                            "tuple projection {index} is applied to a non-tuple"
                                        ),
                                    ));
                                    known = false;
                                }
                                None => known = false,
                            }
                        } else {
                            known = false;
                        }
                    }
                }
                Projection::Dereference => {
                    if known {
                        if let (Some(types), Some(ty)) = (self.types, current) {
                            match types.get(ty) {
                                Some(TypeKind::Reference { target, .. }) => {
                                    current = Some(*target);
                                }
                                Some(TypeKind::Internal(InternalType::CallableEnvironment)) => {
                                    // The hidden environment parameter is a
                                    // package handle. Its capture fields are not
                                    // ordinary tuple components of a source type.
                                    known = false;
                                }
                                Some(TypeKind::Nominal {
                                    definition,
                                    arguments,
                                }) if self.is_box_type(*definition) => {
                                    match arguments.first().copied() {
                                        Some(payload) => current = Some(payload),
                                        None => known = false,
                                    }
                                }
                                Some(_) if self.definitions.is_none() => {
                                    // Without the definition table a nominal
                                    // dereference cannot be classified: it may
                                    // be the builtin `Box<T>` payload access.
                                    known = false;
                                }
                                Some(_) => {
                                    issues.push(Issue::new(
                                        source,
                                        "dereference projection is applied to a non-reference",
                                    ));
                                    known = false;
                                }
                                None => known = false,
                            }
                        } else {
                            known = false;
                        }
                    }
                }
                Projection::Index(local) | Projection::IndexCursor(local) => {
                    self.check_integer_local(body, *local, source, issues);
                    if known {
                        match current.and_then(|ty| self.index_result_type(ty)) {
                            Some(element) => current = Some(element),
                            None => {
                                if self.types.is_some() && current.is_some() {
                                    issues.push(Issue::new(
                                        source,
                                        "index projection is applied to a non-indexable type",
                                    ));
                                }
                                known = false;
                            }
                        }
                    }
                }
                Projection::Subslice { start, end } => {
                    for bound in [start, end].into_iter().flatten() {
                        self.check_integer_local(body, *bound, source, issues);
                    }
                    if known {
                        match current.and_then(|ty| self.sliceable_type(ty)) {
                            Some(true) => {}
                            Some(false) => issues.push(Issue::new(
                                source,
                                "subslice projection is applied to a non-array, non-slice type",
                            )),
                            None => {}
                        }
                        // The result is a sequence view, not an element. The
                        // verifier cannot intern a view type from an immutable
                        // table, so further projection typing stops here.
                        known = false;
                    }
                }
            }
        }
    }

    fn check_integer_local(
        &self,
        body: &TypedBody,
        local: LocalId,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        self.check_local(body, local, source, issues);
        let (Some(types), Some(ty)) = (self.types, body.local_type(local).copied()) else {
            return;
        };
        if !matches!(types.get(ty), Some(TypeKind::Integer(_))) {
            if matches!(types.get(ty), Some(TypeKind::Never)) {
                issues.push(Issue::new(
                    source,
                    format!(
                        "projection bound or index local {local} is not an integer (never index must be rejected before MIR verification)"
                    ),
                ));
            } else {
                issues.push(Issue::new(
                    source,
                    format!("projection bound or index local {local} is not an integer"),
                ));
            }
        }
    }

    fn place_type(&self, body: &TypedBody, place: PlaceId) -> Option<TypeId> {
        let path = body.place(place)?;
        if path.is_direct() {
            return body.local_type(path.base).copied();
        }
        crate::analysis::prepare::resolve_place_value_type(
            self.types?,
            self.definitions?,
            body,
            path,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_aggregate(
        &self,
        body: &TypedBody,
        kind: &super::body::AggregateKind,
        fields: &[Operand],
        destination: PlaceId,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        use super::body::AggregateKind;
        let (Some(types), Some(ty)) = (self.types, self.place_type(body, destination)) else {
            return;
        };
        let projected = |projection: Projection| {
            crate::analysis::prepare::projected_value_type(
                types,
                self.definitions?,
                ty,
                &projection,
            )
        };
        let expected: Option<Vec<Option<TypeId>>> = match (kind, types.get(ty)) {
            (AggregateKind::Tuple(declared), Some(TypeKind::Tuple(items)))
                if declared.len() == items.len()
                    && items.iter().zip(declared).all(|(expected, actual)| {
                        self.store_type_compatible(*expected, *actual, bodies)
                    }) =>
            {
                Some(items.iter().copied().map(Some).collect())
            }
            (AggregateKind::Record(id), Some(TypeKind::Nominal { definition, .. }))
                if id == definition =>
            {
                let Some(defs) = self.definitions else { return };
                defs.type_def(*id).and_then(|d| d.fields()).map(|fields| {
                    fields
                        .iter()
                        .map(|f| projected(Projection::Field(f.id)))
                        .collect()
                })
            }
            (AggregateKind::Variant(id, arity), Some(TypeKind::Nominal { definition, .. })) => {
                let Some(defs) = self.definitions else { return };
                defs.type_def(*definition)
                    .and_then(|d| d.variant(*id))
                    .filter(|v| v.payload.len() == *arity as usize)
                    .map(|v| {
                        (0..v.payload.len())
                            .map(|i| projected(Projection::VariantPayload(*id, i as u32)))
                            .collect()
                    })
            }
            (
                AggregateKind::InlineArray { element, length },
                Some(TypeKind::InlineArray {
                    element: dest,
                    length: len,
                }),
            ) if len == length && self.store_type_compatible(*dest, *element, bodies) => return,
            (
                AggregateKind::Array { element } | AggregateKind::Box(element),
                Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }),
            ) => {
                let boxed = matches!(kind, AggregateKind::Box(_));
                let Some(defs) = self.definitions else { return };
                let builtin = if boxed {
                    BuiltinType::Box
                } else {
                    BuiltinType::Array
                };
                if defs.type_def(*definition).and_then(|d| d.builtin()) == Some(builtin)
                    && arguments
                        .first()
                        .is_some_and(|t| self.store_type_compatible(*t, *element, bodies))
                {
                    if boxed {
                        Some(vec![Some(*element)])
                    } else {
                        return;
                    }
                } else {
                    None
                }
            }
            (AggregateKind::ClosureEnvironment { body: closure }, _) => {
                let Some(defs) = self.definitions else { return };
                let Some(count) = defs.closure_capture_count(*closure) else {
                    return;
                };
                Some(
                    (0..count)
                        .map(|i| defs.closure_capture_type(*closure, i as u32))
                        .collect(),
                )
            }
            _ => None,
        };
        if !expected.is_some_and(|items| {
            items.len() == fields.len()
                && items.iter().zip(fields).all(|(expected, field)| {
                    expected
                        .zip(self.operand_type(body, *field))
                        .is_none_or(|(e, a)| self.store_type_compatible(e, a, bodies))
                })
        }) {
            issues.push(Issue::new(
                source,
                "aggregate fields do not match the destination type",
            ));
        }
    }

    fn check_array_fields(
        &self,
        body: &TypedBody,
        element: TypeId,
        fields: &[Operand],
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        source: SourceRef,
        issues: &mut Vec<Issue>,
    ) {
        let Some(types) = self.types else {
            return;
        };
        if types.get(element).is_none() {
            return;
        }
        for field in fields {
            let Some(field_ty) = self.operand_type(body, *field) else {
                continue;
            };
            if !self.store_type_compatible(element, field_ty, bodies) {
                issues.push(Issue::new(
                    source,
                    "array construction field type does not match the element type",
                ));
            }
        }
    }

    fn operand_type(&self, body: &TypedBody, operand: Operand) -> Option<TypeId> {
        match operand {
            Operand::Local(local) => body.local_type(local).copied(),
            Operand::Constant(constant) => self.constants?.get(constant)?.type_id(self.types?),
        }
    }

    /// Whether an incoming Store operand may initialize the destination.
    ///
    /// The comparison is structural so a nested `never` hole satisfies any
    /// expected component. Callable shapes follow the usual function
    /// subtyping rule: parameters are contravariant, results covariant, and a
    /// callee must permit vacancy wherever the expected shape permits it.
    pub(crate) fn store_type_compatible(
        &self,
        expected: TypeId,
        actual: TypeId,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
    ) -> bool {
        self.type_compatible(expected, actual, bodies, 0)
    }

    fn type_compatible(
        &self,
        expected: TypeId,
        actual: TypeId,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        depth: u32,
    ) -> bool {
        if expected == actual {
            return true;
        }
        if depth > 64 {
            return false;
        }
        let Some(types) = self.types else {
            return false;
        };
        let (Some(expected_kind), Some(actual_kind)) = (types.get(expected), types.get(actual))
        else {
            return false;
        };
        if matches!(actual_kind, TypeKind::Never) {
            return true;
        }
        match (expected_kind, actual_kind) {
            (TypeKind::Tuple(expected), TypeKind::Tuple(actual)) => {
                expected.len() == actual.len()
                    && expected.iter().zip(actual).all(|(expected, actual)| {
                        self.type_compatible(*expected, *actual, bodies, depth + 1)
                    })
            }
            (
                TypeKind::InlineArray {
                    element: expected,
                    length: expected_length,
                },
                TypeKind::InlineArray {
                    element: actual,
                    length: actual_length,
                },
            ) => {
                expected_length == actual_length
                    && self.type_compatible(*expected, *actual, bodies, depth + 1)
            }
            (TypeKind::Slice { element: expected }, TypeKind::Slice { element: actual }) => {
                self.type_compatible(*expected, *actual, bodies, depth + 1)
            }
            (
                TypeKind::Reference {
                    mode: expected_mode,
                    target: expected_target,
                },
                TypeKind::Reference {
                    mode: actual_mode,
                    target: actual_target,
                },
            ) => {
                expected_mode == actual_mode
                    && self.type_compatible(*expected_target, *actual_target, bodies, depth + 1)
            }
            (
                TypeKind::Nominal {
                    definition: expected_definition,
                    arguments: expected_arguments,
                },
                TypeKind::Nominal {
                    definition: actual_definition,
                    arguments: actual_arguments,
                },
            ) => {
                expected_definition == actual_definition
                    && expected_arguments.len() == actual_arguments.len()
                    && expected_arguments
                        .iter()
                        .zip(actual_arguments)
                        .all(|(expected, actual)| {
                            self.type_compatible(*expected, *actual, bodies, depth + 1)
                        })
            }
            (
                TypeKind::Function(_) | TypeKind::Closure { .. },
                TypeKind::Function(_) | TypeKind::Closure { .. },
            ) => self.callable_compatible(expected, actual, bodies, depth + 1),
            _ => false,
        }
    }

    fn callable_compatible(
        &self,
        expected: TypeId,
        actual: TypeId,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
        depth: u32,
    ) -> bool {
        let Some(expected_shape) = self.callable_shape(expected, bodies) else {
            return false;
        };
        let Some(actual_shape) = self.callable_shape(actual, bodies) else {
            return false;
        };
        if expected_shape.parameters.len() != actual_shape.parameters.len() {
            return false;
        }
        for (expected, actual) in expected_shape
            .parameters
            .iter()
            .zip(&actual_shape.parameters)
        {
            // The caller supplies the expected parameter type, so the actual
            // callable must accept it: expected <= actual.
            if !self.type_compatible(actual.passing_type, expected.passing_type, bodies, depth) {
                return false;
            }
            if expected.permits_vacancy_on_error && !actual.permits_vacancy_on_error {
                return false;
            }
        }
        match (expected_shape.result, actual_shape.result) {
            (Some(expected), Some(actual)) => self.type_compatible(expected, actual, bodies, depth),
            // A closure's result lives on its body signature. Without the body
            // set the verifier cannot inspect it, so only the arity and
            // parameter shape are enforced.
            _ => true,
        }
    }

    fn callable_shape(
        &self,
        ty: TypeId,
        bodies: Option<&BTreeMap<BodyId, &TypedBody>>,
    ) -> Option<CallableShape> {
        let types = self.types?;
        match types.get(ty)? {
            TypeKind::Function(signature) => {
                let signature = types.callable(*signature)?;
                Some(CallableShape {
                    parameters: signature.parameters.clone(),
                    result: Some(signature.result),
                })
            }
            TypeKind::Closure {
                body, arguments, ..
            } => {
                if let Some(bodies) = bodies {
                    if let Some(body) = bodies.get(body) {
                        if let Some(signature) = self.signatures.get(body.signature) {
                            let parameters = if signature.kind == BodyKind::Closure {
                                signature.parameters.iter().skip(1).cloned().collect()
                            } else {
                                signature.parameters.clone()
                            };
                            return Some(CallableShape {
                                parameters,
                                result: Some(signature.result),
                            });
                        }
                    }
                }
                Some(CallableShape {
                    parameters: arguments
                        .iter()
                        .map(|passing_type| ParameterContract {
                            passing_type: *passing_type,
                            permits_vacancy_on_error: false,
                        })
                        .collect(),
                    result: None,
                })
            }
            _ => None,
        }
    }

    fn index_result_type(&self, ty: TypeId) -> Option<TypeId> {
        let types = self.types?;
        match types.get(ty)? {
            TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => Some(*element),
            TypeKind::Nominal {
                definition,
                arguments,
            } => {
                let Some(definitions) = self.definitions else {
                    return arguments.first().copied();
                };
                let builtin = definitions
                    .type_def(*definition)
                    .and_then(|definition| definition.builtin());
                match builtin {
                    Some(BuiltinType::Array | BuiltinType::Matrix | BuiltinType::RowView) => {
                        arguments.first().copied()
                    }
                    Some(BuiltinType::Box) => {
                        let payload = arguments.first().copied()?;
                        self.index_result_type(payload)
                    }
                    _ => None,
                }
            }
            // Indexing a reference requires an explicit Dereference projection.
            // Accepting a raw Index here would hide a missing dereference in
            // lowering and let malformed MIR reach the interpreter.
            TypeKind::Reference { .. } => None,
            _ => None,
        }
    }

    fn sliceable_type(&self, ty: TypeId) -> Option<bool> {
        let types = self.types?;
        Some(match types.get(ty)? {
            TypeKind::InlineArray { .. } | TypeKind::Slice { .. } => true,
            TypeKind::Nominal {
                definition,
                arguments,
            } => {
                let Some(definitions) = self.definitions else {
                    return Some(!arguments.is_empty());
                };
                let builtin = definitions
                    .type_def(*definition)
                    .and_then(|definition| definition.builtin());
                match builtin {
                    Some(BuiltinType::Array | BuiltinType::Matrix | BuiltinType::RowView) => true,
                    Some(BuiltinType::Box) => {
                        let payload = arguments.first().copied()?;
                        self.sliceable_type(payload)?
                    }
                    _ => false,
                }
            }
            // Slicing a reference requires an explicit Dereference projection.
            TypeKind::Reference { .. } => false,
            _ => false,
        })
    }
}

struct CallableShape {
    parameters: Vec<ParameterContract>,
    result: Option<TypeId>,
}

fn binary_result<'a>(
    op: BinaryOp,
    lhs: &'a TypeKind,
    rhs: &TypeKind,
) -> Result<&'a TypeKind, &'static str> {
    if op.is_equality() && (lhs == &TypeKind::Bool || rhs == &TypeKind::Bool) {
        return Err("Boolean equality must be lowered to a branch");
    }
    let accepts = |ty: &TypeKind| match ty {
        TypeKind::Integer(_) => true,
        TypeKind::Float(_) => !op.requires_integers(),
        _ => false,
    };
    if !accepts(lhs) || !accepts(rhs) {
        return Err(if op.is_comparison() {
            "comparison operands are not scalar values"
        } else {
            "binary arithmetic operands are not compatible numeric values"
        });
    }
    if lhs != rhs {
        return Err("binary operands have different scalar types");
    }
    Ok(if op.is_comparison() {
        &TypeKind::Bool
    } else {
        lhs
    })
}

#[derive(Debug)]
struct Issue {
    source: SourceRef,
    message: String,
}

impl Issue {
    fn new(source: SourceRef, message: impl Into<String>) -> Self {
        Self {
            source,
            message: message.into(),
        }
    }
}

fn finish_issues(body: BodyId, mut issues: Vec<Issue>) -> Vec<Diagnostic> {
    issues.sort_by(|left, right| {
        left.source
            .primary
            .cmp(&right.source.primary)
            .then_with(|| left.message.cmp(&right.message))
    });
    issues.dedup_by(|left, right| {
        left.source.primary == right.source.primary && left.message == right.message
    });
    issues
        .into_iter()
        .map(|issue| {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                format!("invalid MIR: {}", issue.message),
                issue.source.primary,
            );
            if let Some(generated_from) = issue.source.generated_from {
                diagnostic = diagnostic.with_related(generated_from, "generated from");
            }
            diagnostic.with_note(format!("body {body}"))
        })
        .collect()
}

/// Verify one body without extra tables.
pub fn verify_body(body: &TypedBody, signatures: &SignatureTable) -> Vec<Diagnostic> {
    VerifyContext::new(signatures).verify_body(body)
}

/// Verify one body and return `Err` only when at least one diagnostic exists.
pub fn verify_body_result(
    body: &TypedBody,
    signatures: &SignatureTable,
) -> Result<(), Vec<Diagnostic>> {
    let diagnostics = verify_body(body, signatures);
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

/// Check signatures, types, constants, and direct calls across bodies.
pub fn verify_program<'a>(
    bodies: &'a [&'a TypedBody],
    signatures: &'a SignatureTable,
    types: &'a TypeInterner,
    constants: &'a ConstantPool,
) -> Vec<Diagnostic> {
    VerifyContext::new(signatures)
        .with_types(types)
        .with_constants(constants)
        .verify_bodies(bodies.iter().copied())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{ConstantId, ProgramPoint, TypeId};
    use crate::support::Arena;
    use crate::types::ParameterContract;

    use super::super::body::{
        BasicBlock, BindingMutability, LocalDecl, LocalRole, ScopeData, SignatureKind, Terminator,
    };
    use super::super::place::Place;

    fn source() -> SourceRef {
        SourceRef::new(Span::synthetic())
    }

    struct Fixture {
        body: TypedBody,
        signatures: SignatureTable,
        return_place: PlaceId,
        body_block: BlockId,
    }

    fn fixture(terminator: TerminatorKind) -> Fixture {
        let mut signatures = SignatureTable::new();
        let signature = signatures
            .alloc(Signature::simple(
                Vec::new(),
                TypeId::from_u32(0),
                SignatureKind::Function,
            ))
            .unwrap();

        let mut scopes = Arena::new();
        let scope = scopes.alloc(ScopeData::new(None, None)).unwrap();
        let mut locals = Arena::new();
        let return_local = locals
            .alloc(LocalDecl::new(
                TypeId::from_u32(0),
                source(),
                scope,
                LocalRole::Return,
                BindingMutability::Immutable,
            ))
            .unwrap();
        let mut places = Arena::new();
        let return_place = places.alloc(Place::direct(return_local)).unwrap();
        let mut blocks = Arena::new();
        let body_block = blocks
            .alloc(BasicBlock::new(Terminator::new(source(), terminator)))
            .unwrap();

        Fixture {
            body: TypedBody {
                id: BodyId::from_u32(0),
                signature,
                kind: BodyKind::Function,
                locals,
                places,
                blocks,
                scopes,
                entry: body_block,
                return_local,
            },
            signatures,
            return_place,
            body_block,
        }
    }

    #[test]
    fn well_formed_body_is_accepted() {
        let mut fixture = fixture(TerminatorKind::Return);
        let block = fixture.body.blocks.get_mut(fixture.body_block).unwrap();
        block.operations.push(Operation::new(
            source(),
            OperationKind::Constant {
                value: ConstantId::from_u32(0),
                destination: fixture.return_place,
            },
        ));

        let diagnostics = verify_body(&fixture.body, &fixture.signatures);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(verify_body_result(&fixture.body, &fixture.signatures).is_ok());
    }

    #[test]
    fn missing_target_block_is_rejected() {
        let fixture = fixture(TerminatorKind::Goto(BlockId::from_u32(7)));
        let diagnostics = verify_body(&fixture.body, &fixture.signatures);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("block"));
        assert_eq!(
            diagnostics[0].code,
            DiagnosticCode::Internal(InternalCode::InvariantViolation)
        );
    }

    #[test]
    fn wrong_call_arity_is_rejected() {
        let mut fixture = fixture(TerminatorKind::Return);
        let one_parameter = fixture
            .signatures
            .get(fixture.body.signature)
            .unwrap()
            .clone();
        let mut signatures = SignatureTable::new();
        let signature = signatures
            .alloc(Signature::simple(
                vec![ParameterContract {
                    passing_type: TypeId::from_u32(0),
                    permits_vacancy_on_error: false,
                }],
                one_parameter.result,
                SignatureKind::Function,
            ))
            .unwrap();
        fixture.body.signature = signature;

        let block = fixture.body.blocks.get_mut(fixture.body_block).unwrap();
        block.terminator = Terminator::new(
            source(),
            TerminatorKind::Call {
                site: crate::ids::CallSiteId::from_u32(0),
                target: CallTarget::Direct(fixture.body.id),
                arguments: Vec::new(),
                destination: fixture.return_place,
                continuation: fixture.body.entry,
                type_arguments: Vec::new(),
            },
        );

        let diagnostics = verify_body(&fixture.body, &signatures);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("argument")),
            "{diagnostics:?}"
        );
    }

    #[test]
    fn invalid_local_id_is_rejected() {
        let mut fixture = fixture(TerminatorKind::Return);
        let block = fixture.body.blocks.get_mut(fixture.body_block).unwrap();
        block.operations.push(Operation::new(
            source(),
            OperationKind::StorageLive(LocalId::from_u32(99)),
        ));

        let diagnostics = verify_body(&fixture.body, &fixture.signatures);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("local"));
    }

    #[test]
    fn source_locations_make_diagnostic_order_deterministic() {
        let mut fixture = fixture(TerminatorKind::Return);
        let block = fixture.body.blocks.get_mut(fixture.body_block).unwrap();
        block.operations.push(Operation::new(
            source(),
            OperationKind::StorageLive(LocalId::from_u32(90)),
        ));
        block.operations.push(Operation::new(
            source(),
            OperationKind::StorageDead(LocalId::from_u32(91)),
        ));

        let first = verify_body(&fixture.body, &fixture.signatures);
        let second = verify_body(&fixture.body, &fixture.signatures);
        assert_eq!(first, second);
        assert_eq!(first.len(), 2);
    }

    #[test]
    fn verify_bodies_resolves_direct_calls() {
        let mut fixture = fixture(TerminatorKind::Return);
        let block = fixture.body.blocks.get_mut(fixture.body_block).unwrap();
        block.terminator = Terminator::new(
            source(),
            TerminatorKind::Call {
                site: crate::ids::CallSiteId::from_u32(0),
                target: CallTarget::Direct(fixture.body.id),
                arguments: Vec::new(),
                destination: fixture.return_place,
                continuation: fixture.body.entry,
                type_arguments: Vec::new(),
            },
        );
        let bodies = [&fixture.body];
        let diagnostics = VerifyContext::new(&fixture.signatures).verify_bodies(bodies);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");

        let point = ProgramPoint::terminator(fixture.body_block, 0);
        assert!(fixture.body.terminator_at(point).is_some());
    }
}
