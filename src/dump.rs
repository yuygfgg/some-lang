//! Stable dump-mode vocabulary and writer contract.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::io::{self, Write};

use crate::analysis::context::table_counts;
use crate::analysis::prepare::PreparedBodyShapeTable;
use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode};
use crate::driver::{AnalysisReport, CompiledProgram};
use crate::ids::{
    AllocationRoleId, BodyId, BoundaryPortId, LoanOriginId, LoanRoleId, ProgramPoint,
    StorageOriginId, StorageRoleId, TypeId,
};
use crate::types::{FloatType, IntType, RefMode, TypeInterner, TypeKind};

type LoanRoleRecord = (
    BTreeSet<ProgramPoint>,
    Option<LoanOriginId>,
    Option<RefMode>,
);

/// Compiler dump modes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DumpMode {
    Expanded,
    Mir,
    Schema,
    Analysis,
}

impl DumpMode {
    pub const ALL: [DumpMode; 4] = [
        DumpMode::Expanded,
        DumpMode::Mir,
        DumpMode::Schema,
        DumpMode::Analysis,
    ];

    /// Parse the CLI spelling of a dump mode.
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "expanded" => Some(DumpMode::Expanded),
            "mir" => Some(DumpMode::Mir),
            "schema" => Some(DumpMode::Schema),
            "analysis" => Some(DumpMode::Analysis),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            DumpMode::Expanded => "expanded",
            DumpMode::Mir => "mir",
            DumpMode::Schema => "schema",
            DumpMode::Analysis => "analysis",
        }
    }
}

impl fmt::Display for DumpMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Stable first lines of every dump. Tests may rely on this text.
pub fn dump_header(mode: DumpMode, source_name: &str) -> String {
    let source_name = crate::source::display_name(source_name);
    format!("some-lang dump {mode}\n# source: {source_name}\n# format: some-lang-dump-v1\n")
}

/// A writer that owns the stable framing rules for one dump.
#[derive(Debug)]
pub struct DumpWriter<W: Write> {
    mode: DumpMode,
    out: W,
}

impl<W: Write> DumpWriter<W> {
    pub fn new(mode: DumpMode, out: W) -> Self {
        Self { mode, out }
    }

    pub fn mode(&self) -> DumpMode {
        self.mode
    }

    pub fn write_header(&mut self, source_name: &str) -> io::Result<()> {
        self.out
            .write_all(dump_header(self.mode, source_name).as_bytes())
    }

    /// Write the header for a named section.
    pub fn section(&mut self, name: &str) -> io::Result<()> {
        writeln!(self.out, "[{name}]")
    }

    pub fn write_line(&mut self, line: &str) -> io::Result<()> {
        writeln!(self.out, "{line}")
    }

    pub fn finish(self) -> W {
        self.out
    }
}

/// Structured failure from [`dump_program`].
#[derive(Debug)]
pub enum DumpError {
    /// The output writer failed.
    Writer(fmt::Error),
    /// Schema preparation failed with structured diagnostics.
    Schema(Vec<Diagnostic>),
    /// Analysis needs a completed [`AnalysisReport`], not just a program.
    AnalysisRequiresReport,
}

impl fmt::Display for DumpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DumpError::Writer(_) => f.write_str("dump writer failed"),
            DumpError::Schema(_) => f.write_str("schema dump preparation failed"),
            DumpError::AnalysisRequiresReport => {
                f.write_str("analysis dump requires a completed analysis report")
            }
        }
    }
}

impl std::error::Error for DumpError {}

impl From<fmt::Error> for DumpError {
    fn from(value: fmt::Error) -> Self {
        DumpError::Writer(value)
    }
}

/// Write a deterministic program dump.
///
/// MIR and prepared-schema dumps are produced here. Analysis output cannot be
/// produced from a [`CompiledProgram`] alone; callers must use
/// [`dump_analysis`] or [`dump_analysis_named`] with a completed
/// [`AnalysisReport`]. Schema preparation failures and the analysis mode are
/// reported as `Err`, never as a successful non-dump line.
pub fn dump_program(
    program: &CompiledProgram,
    mode: DumpMode,
    out: &mut dyn fmt::Write,
) -> Result<(), DumpError> {
    match mode {
        DumpMode::Expanded => out
            .write_str(program.sources.text(program.file).expect("compiled source"))
            .map_err(DumpError::Writer),
        DumpMode::Mir => dump_mir(program, out).map_err(DumpError::Writer),
        DumpMode::Schema => dump_schema(program, out),
        DumpMode::Analysis => Err(DumpError::AnalysisRequiresReport),
    }
}

/// Deterministic stdout notice for a failed `dump analysis` run.
///
/// A resource-limit or structured unsupported result is an incomplete
/// analysis, not a rejected program. Neither notice is a checked-result dump:
/// it carries no analysis header, status, context, or exit table.
pub fn analysis_failure_notice(diagnostics: &[Diagnostic]) -> &'static str {
    // A real source finding outranks a co-occurring unsupported/resource
    // result, matching `classify_diagnostics` and `CompileFailure::is_incomplete`.
    if diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::Syntax(_)
                | DiagnosticCode::Type(_)
                | DiagnosticCode::Capability(_)
                | DiagnosticCode::Proof(_)
        )
    }) {
        return "analysis rejected\n";
    }
    if diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::ResourceLimit(_)
                | DiagnosticCode::Internal(InternalCode::NotImplemented)
        )
    }) {
        "analysis incomplete\n"
    } else {
        "analysis rejected\n"
    }
}

/// Label a failed compile with the structured stage/status that stopped it.
///
/// A skipped verification or an explicitly incomplete/unsupported result is
/// never labelled as a checked analysis. Parse, type, lowering, and ordinary
/// finalization rejections remain rejected.
pub(crate) fn analysis_failure_notice_for(failure: &crate::driver::CompileFailure) -> &'static str {
    if failure.is_incomplete() {
        "analysis incomplete\n"
    } else {
        "analysis rejected\n"
    }
}

/// Write a deterministic prepared-schema dump.
///
/// Schema output is prepared-program data. It does not require a successful
/// abstract analysis, but it does require successful preparation.
pub fn dump_schema(program: &CompiledProgram, out: &mut dyn fmt::Write) -> Result<(), DumpError> {
    // Root specialization at `main` when it has a body, matching `check` and
    // `dump analysis`. A schema dump still prepares and emits every body, but
    // an unreachable generic body must not fail the dump with an expansion
    // error that the checked workflow never reaches. Programs without `main`
    // keep the conservative all-bodies roots.
    let roots: Vec<BodyId> = program
        .entry_main()
        .and_then(|value| program.body_of.get(&value.def_id).copied())
        .map(|main| vec![main])
        .unwrap_or_else(|| program.bodies.iter().map(|body| body.id).collect());
    let specializations = crate::driver::check_specializations_for_roots(
        program,
        &roots,
        crate::analysis::specialization::SpecializationLimits::default(),
    )
    .map_err(DumpError::Schema)?;
    let prepared =
        crate::driver::prepare_program(program, &specializations).map_err(DumpError::Schema)?;
    dump_schema_prepared(program, &prepared, out).map_err(DumpError::Writer)
}

fn dump_schema_prepared(
    program: &CompiledProgram,
    prepared: &PreparedBodyShapeTable,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let source = program
        .sources
        .file_name(program.file)
        .unwrap_or("<unknown>");
    out.write_str(&dump_header(DumpMode::Schema, source))?;

    let bodies: BTreeMap<BodyId, _> = program.bodies.iter().map(|body| (body.id, body)).collect();

    for (body_id, prepared_body) in prepared.iter() {
        let Some(body) = bodies.get(&body_id) else {
            continue;
        };
        let definition_name = program
            .body_of
            .iter()
            .find(|(_, candidate)| **candidate == body_id)
            .and_then(|(definition, _)| program.def_name.get(definition))
            .map(String::as_str)
            .unwrap_or("<unnamed>");
        writeln!(
            out,
            "[body {} def {} kind {:?} signature {}]",
            body_id, definition_name, body.kind, body.signature
        )?;
        writeln!(out, "  parameter-slots {:?}", prepared_body.parameter_slots)?;
        writeln!(out, "  parameter-modes {:?}", prepared_body.parameter_modes)?;
        writeln!(out, "  return-slot {}", prepared_body.return_slot)?;
        writeln!(
            out,
            "  return-storage {:?}",
            prepared_body.shape.footprint(prepared_body.return_slot)
        )?;

        writeln!(out, "  locals:")?;
        for (local, declaration) in body.iter_locals() {
            let slot = prepared_body
                .shape
                .direct_locals()
                .get(&local)
                .copied()
                .map(|slot| slot.to_string())
                .unwrap_or_else(|| "<none>".to_owned());
            let ty = prepared_body
                .shape
                .direct_locals()
                .get(&local)
                .and_then(|slot| prepared_body.local_types.get(slot))
                .copied()
                .unwrap_or(declaration.ty);
            writeln!(
                out,
                "    local {} slot {} type {} role {:?} mutability {:?}",
                local,
                slot,
                format_type(&program.types, ty),
                declaration.role,
                declaration.binding_mutability
            )?;
        }

        writeln!(out, "  local-slots:")?;
        for (local, slot) in prepared_body.shape.direct_locals() {
            writeln!(out, "    local {} slot {}", local, slot)?;
        }

        writeln!(out, "  places:")?;
        for (place, slot) in prepared_body.shape.places() {
            writeln!(out, "    place {} slot {}", place, slot)?;
        }

        writeln!(out, "  fields:")?;
        for (slot, path) in prepared_body.shape.field_paths() {
            let ty = prepared_body
                .shape
                .field_value_type(*slot)
                .map(|ty| format_type(&program.types, ty))
                .unwrap_or_else(|| "<none>".to_owned());
            let copyable = prepared_body
                .shape
                .field_copyable(*slot)
                .map(|copyable| copyable.to_string())
                .unwrap_or_else(|| "<none>".to_owned());
            writeln!(
                out,
                "    field {} base {} steps {:?} type {} copyable {}",
                slot, path.base, path.steps, ty, copyable
            )?;
        }
        writeln!(out, "  field-children:")?;
        for (base, children) in prepared_body.shape.field_children_map() {
            writeln!(out, "    base {} children {:?}", base, children)?;
        }
        if !prepared_body.shape.env_fields().is_empty() {
            writeln!(out, "  capture-fields:")?;
            for (owner, fields) in prepared_body.shape.env_fields() {
                writeln!(out, "    owner {owner} captures {fields:?}")?;
            }
        }
        writeln!(out, "  element-children:")?;
        for ((base, index), slot) in prepared_body.shape.element_slots() {
            let ty = prepared_body
                .shape
                .field_value_type(*slot)
                .map(|ty| format_type(&program.types, ty))
                .unwrap_or_else(|| "<none>".to_owned());
            writeln!(
                out,
                "    element base {} index {} slot {} type {}",
                base, index, slot, ty
            )?;
        }
        writeln!(out, "  element-places:")?;
        for (place, element) in prepared_body.shape.element_places() {
            let index = element
                .index
                .map(|index| index.to_string())
                .unwrap_or_else(|| "dynamic".to_owned());
            writeln!(
                out,
                "    element-place {} base {} index {} type {}",
                place,
                element.base,
                index,
                format_type(&program.types, element.element_type)
            )?;
        }

        let mut storage_roles: BTreeSet<StorageRoleId> = BTreeSet::new();
        let mut allocation_roles: BTreeSet<AllocationRoleId> = BTreeSet::new();
        for roles in prepared_body.shape.slot_footprints().values() {
            storage_roles.extend(roles.iter().copied());
        }
        for role in prepared_body.shape.storage_allocations().keys() {
            storage_roles.insert(*role);
        }
        if let Some(roles) = prepared_body.shape.generator_internal_roles() {
            storage_roles.insert(roles.storage);
        }
        for roles in prepared_body.shape.matrix_roles_map().values() {
            storage_roles.extend(roles.storage.iter().copied());
            allocation_roles.insert(roles.allocation);
        }
        for roles in prepared_body.shape.borrows().values() {
            allocation_roles.insert(roles.allocation);
        }
        allocation_roles.extend(prepared_body.shape.storage_allocations().values().copied());

        writeln!(out, "  footprints:")?;
        for (slot, roles) in prepared_body.shape.slot_footprints() {
            let allocations: BTreeSet<AllocationRoleId> = roles
                .iter()
                .filter_map(|role| prepared_body.shape.storage_allocation(*role))
                .collect();
            writeln!(
                out,
                "    slot {} storage {:?} allocations {:?}",
                slot, roles, allocations
            )?;
        }

        writeln!(out, "  storage:")?;
        for role in &storage_roles {
            let allocation = prepared_body
                .shape
                .storage_allocation(*role)
                .map(|role| role.to_string())
                .unwrap_or_else(|| "<none>".to_owned());
            let origin = prepared_body
                .shape
                .storage_origin(*role)
                .map(|origin| origin.to_string())
                .unwrap_or_else(|| "<none>".to_owned());
            writeln!(
                out,
                "    storage {} allocation {} origin {}",
                role, allocation, origin
            )?;
        }

        let mut storage_origin_rows: Vec<(StorageOriginId, StorageRoleId)> = prepared_body
            .shape
            .storage_origins()
            .iter()
            .map(|(storage, origin)| (*origin, *storage))
            .collect();
        storage_origin_rows.sort_by_key(|(origin, _)| *origin);
        writeln!(out, "  storage-origins:")?;
        if storage_origin_rows.is_empty() {
            writeln!(out, "    <none>")?;
        } else {
            for (origin, storage) in storage_origin_rows {
                let site = prepared_body
                    .shape
                    .storage_origin_site(origin)
                    .map(ToString::to_string)
                    .unwrap_or_else(|| "<none>".to_owned());
                writeln!(
                    out,
                    "    origin {} storage {} site {}",
                    origin, storage, site
                )?;
            }
        }

        let mut storage_by_allocation: BTreeMap<AllocationRoleId, BTreeSet<StorageRoleId>> =
            BTreeMap::new();
        for role in &storage_roles {
            if let Some(allocation) = prepared_body.shape.storage_allocation(*role) {
                storage_by_allocation
                    .entry(allocation)
                    .or_default()
                    .insert(*role);
            }
        }
        writeln!(out, "  allocations:")?;
        for role in &allocation_roles {
            let storage = storage_by_allocation.get(role).cloned().unwrap_or_default();
            writeln!(out, "    allocation {} storage {:?}", role, storage)?;
        }

        let mut loan_roles: BTreeMap<LoanRoleId, LoanRoleRecord> = BTreeMap::new();
        for (point, roles) in prepared_body.shape.borrows() {
            let origin = prepared_body.shape.loan_origin(roles.loan);
            let mode = prepared_body.shape.borrow_mode(*point);
            let entry = loan_roles.entry(roles.loan).or_default();
            entry.0.insert(*point);
            entry.1 = origin;
            entry.2 = mode;
        }
        if let Some(roles) = prepared_body.shape.generator_internal_roles() {
            let entry = loan_roles.entry(roles.loan).or_default();
            entry.1 = Some(roles.origin);
        }
        for (point, roles) in prepared_body.shape.resume_loans() {
            let entry = loan_roles.entry(roles.loan).or_default();
            entry.0.insert(*point);
            entry.1 = Some(roles.origin);
        }
        for (point, roles) in prepared_body.shape.matrix_roles_map() {
            for loan in roles.domain_loans.iter().chain(roles.element_loans.iter()) {
                loan_roles.entry(*loan).or_default().0.insert(*point);
            }
        }
        writeln!(out, "  loans:")?;
        for (loan, (points, origin, mode)) in &loan_roles {
            let origin = origin
                .or_else(|| prepared_body.shape.loan_origin(*loan))
                .map(|origin| origin.to_string())
                .unwrap_or_else(|| "<none>".to_owned());
            let mode = mode
                .map(|mode| format!("{mode:?}"))
                .unwrap_or_else(|| "<none>".to_owned());
            writeln!(
                out,
                "    loan {} origin {} mode {} points {:?}",
                loan, origin, mode, points
            )?;
        }

        let mut loan_origin_rows: Vec<(LoanOriginId, LoanRoleId)> = prepared_body
            .shape
            .loan_origins()
            .iter()
            .map(|(loan, origin)| (*origin, *loan))
            .collect();
        loan_origin_rows.sort_by_key(|(origin, _)| *origin);
        writeln!(out, "  loan-origins:")?;
        if loan_origin_rows.is_empty() {
            writeln!(out, "    <none>")?;
        } else {
            for (origin, loan) in loan_origin_rows {
                let site = prepared_body
                    .shape
                    .loan_origin_site(origin)
                    .map(ToString::to_string)
                    .unwrap_or_else(|| "<none>".to_owned());
                writeln!(out, "    origin {} loan {} site {}", origin, loan, site)?;
            }
        }

        writeln!(out, "  domain-ports:")?;
        for (point, roles) in prepared_body.shape.matrix_roles_map() {
            writeln!(
                out,
                "    domain-port {} point block {} operation {}",
                roles.domain_port, point.block, point.operation
            )?;
        }

        writeln!(out, "  group-roles:")?;
        for (slot, role) in prepared_body.shape.group_roles() {
            writeln!(out, "    slot {} group-role {}", slot, role)?;
        }
        writeln!(out, "  group-masks:")?;
        writeln!(
            out,
            "    universe {}",
            crate::analysis::facts::GROUP_MASK_BITS
        )?;
        for (point, roles) in prepared_body.shape.matrix_roles_map() {
            let members = [
                roles.groups.full,
                roles.groups.split_prefix,
                roles.groups.split_suffix,
                roles.groups.take_selected,
                roles.groups.take_residual,
                roles.groups.append_destination,
                roles.groups.recombine,
                roles.groups.element_family,
            ];
            let mask = crate::analysis::facts::GroupMask::from_indices(
                members.iter().map(|role| role.raw()),
            )
            .ok();
            writeln!(
                out,
                "    mask point block {} operation {} roles {:?} mask {:?}",
                point.block, point.operation, members, mask
            )?;
        }

        writeln!(out, "  boundary-ports:")?;
        for (index, slot) in prepared_body.parameter_slots.iter().enumerate() {
            let port = BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
            let obligation = prepared_body
                .shape
                .exit_obligations()
                .iter()
                .find(|obligation| obligation.port == port);
            let kind = obligation
                .map(|obligation| {
                    if obligation.permits_error_vacancy() {
                        "vacant"
                    } else {
                        "full"
                    }
                })
                .unwrap_or("parameter");
            writeln!(out, "    port {} slot {} obligation {}", port, slot, kind)?;
        }
        for obligation in prepared_body.shape.exit_obligations() {
            if !prepared_body
                .parameter_slots
                .iter()
                .enumerate()
                .any(|(index, _)| {
                    BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX))
                        == obligation.port
                })
            {
                writeln!(
                    out,
                    "    port {} slot {} obligation {}",
                    obligation.port,
                    obligation.slot,
                    if obligation.permits_error_vacancy() {
                        "vacant"
                    } else {
                        "full"
                    }
                )?;
            }
        }

        writeln!(out, "  frame:")?;
        if let Some(layout) = program.frame_layouts.get(&body_id) {
            writeln!(
                out,
                "    generator {} constructor-entry {} completed-state {}",
                layout.generator, layout.constructor_entry, layout.completed_state
            )?;
            for slot in &layout.slots {
                let prepared_slot = prepared_body
                    .shape
                    .direct_locals()
                    .get(&slot.local)
                    .map(|slot| slot.to_string())
                    .unwrap_or_else(|| "<none>".to_owned());
                writeln!(
                    out,
                    "    frame-slot local {} slot {} type {}",
                    slot.local,
                    prepared_slot,
                    format_type(&program.types, slot.ty)
                )?;
            }
            for (index, state) in layout.states.iter().enumerate() {
                let id =
                    crate::ids::FrameStateId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
                writeln!(
                    out,
                    "    frame-state {} resume {:?} scopes {:?} cleanup {}",
                    id, state.resume_block, state.active_scopes, state.cleanup_set
                )?;
            }
        } else {
            writeln!(out, "    <none>")?;
        }

        writeln!(out, "  cleanup-sets:")?;
        let mut cleanup_sets: Vec<_> = prepared
            .cleanup_sets()
            .iter()
            .filter(|(_, set)| set.body == body_id)
            .collect();
        cleanup_sets.sort_by_key(|(id, _)| *id);
        if cleanup_sets.is_empty() {
            writeln!(out, "    <none>")?;
        } else {
            for (id, set) in cleanup_sets {
                writeln!(
                    out,
                    "    set {} scope {:?} frame-state {:?} boundaries {:?} roots {:?} survivors {:?}",
                    id,
                    set.scope,
                    set.frame_state,
                    set.scope_boundaries,
                    set.roots,
                    set.survivors,
                )?;
            }
        }

        writeln!(out, "  selections:")?;
        if prepared_body.shape.selections().is_empty() {
            writeln!(out, "    <none>")?;
        } else {
            for (id, selection) in prepared_body.shape.selections() {
                writeln!(
                    out,
                    "    selection {} kind {} slot {} base {} index {} steps {:?} point {:?} group {:?}",
                    id,
                    selection.kind,
                    selection
                        .slot
                        .map(|slot| slot.to_string())
                        .unwrap_or_else(|| "<none>".to_owned()),
                    selection
                        .base
                        .map(|slot| slot.to_string())
                        .unwrap_or_else(|| "<none>".to_owned()),
                    selection
                        .index
                        .map(|index| index.to_string())
                        .unwrap_or_else(|| "<none>".to_owned()),
                    selection.steps,
                    selection.point,
                    selection.group,
                )?;
            }
        }

        writeln!(out, "  reserved:")?;
        for (point, roles) in prepared_body.shape.resume_loans() {
            writeln!(
                out,
                "    resume point block {} operation {} loan {} origin {} generator {}",
                point.block,
                point.operation,
                roles.loan,
                roles.origin,
                roles
                    .generator
                    .map(|body| body.to_string())
                    .unwrap_or_else(|| "<none>".to_owned())
            )?;
        }
        for (point, roles) in prepared_body.shape.matrix_roles_map() {
            writeln!(
                out,
                "    element point block {} operation {} loans {:?}",
                point.block, point.operation, roles.element_loans
            )?;
        }
        writeln!(out, "end body {}", body_id)?;
    }
    Ok(())
}

fn dump_mir(program: &CompiledProgram, out: &mut dyn fmt::Write) -> fmt::Result {
    let source = program
        .sources
        .file_name(program.file)
        .unwrap_or("<unknown>");
    out.write_str(&dump_header(DumpMode::Mir, source))?;

    let bodies: std::collections::BTreeMap<_, _> =
        program.bodies.iter().map(|body| (body.id, body)).collect();

    for (_, body) in bodies {
        let definition_name = program
            .body_of
            .iter()
            .find(|(_, body_id)| **body_id == body.id)
            .and_then(|(definition, _)| program.def_name.get(definition))
            .map(String::as_str)
            .unwrap_or("<unnamed>");
        writeln!(
            out,
            "body {} def {} kind {:?} signature {}",
            body.id, definition_name, body.kind, body.signature
        )?;
        if let Some(signature) = program.signatures.get(body.signature) {
            writeln!(
                out,
                "  signature {} params {} result {} yields {}",
                body.signature,
                signature.parameters.len(),
                format_type(&program.types, signature.result),
                signature
                    .yielded
                    .map(|ty| format_type(&program.types, ty))
                    .unwrap_or_else(|| "<none>".to_owned()),
            )?;
        }
        writeln!(
            out,
            "  entry {} return-local {}",
            body.entry, body.return_local
        )?;

        writeln!(out, "  locals:")?;
        for (local, declaration) in body.iter_locals() {
            writeln!(
                out,
                "    {} type {} role {:?} mutability {:?} scope {} span {}",
                local,
                format_type(&program.types, declaration.ty),
                declaration.role,
                declaration.binding_mutability,
                declaration.scope,
                format_span(declaration.source.primary),
            )?;
        }

        writeln!(out, "  places:")?;
        for (place, path) in body.iter_places() {
            writeln!(out, "    {} = {}", place, path)?;
        }

        writeln!(out, "  blocks:")?;
        for (block_id, block) in body.iter_blocks() {
            writeln!(
                out,
                "    block {} span {}",
                block_id,
                format_span(block.terminator.source.primary)
            )?;
            for (index, operation) in block.operations.iter().enumerate() {
                writeln!(
                    out,
                    "      op {} span {} {:?}",
                    index,
                    format_span(operation.source.primary),
                    operation.kind
                )?;
                for claim in &operation.assumptions {
                    write!(out, "        assumption {}", claim.kind.name())?;
                    for anchor in &claim.anchors {
                        write!(out, " anchor {anchor}")?;
                    }
                    writeln!(out, " span {}", format_span(claim.span))?;
                }
            }
            writeln!(
                out,
                "      terminator span {} {:?}",
                format_span(block.terminator.source.primary),
                block.terminator.kind
            )?;
        }
        writeln!(out, "end body {}", body.id)?;
    }
    Ok(())
}

/// Write a deterministic analysis dump for one completed report.
///
/// [`AnalysisReport`] does not retain the source name, so this entry point
/// emits the frozen header with `<unknown>` as the source. Driver and CLI
/// callers should use [`dump_analysis_named`] to supply the loaded file name.
pub fn dump_analysis(report: &AnalysisReport, out: &mut dyn fmt::Write) -> fmt::Result {
    dump_analysis_named(report, "<unknown>", out)
}

/// Write a deterministic analysis dump with the frozen `# source:` header.
pub fn dump_analysis_named(
    report: &AnalysisReport,
    source_name: &str,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let counts = table_counts(&report.analysis.contexts, &report.analysis.waiters);
    out.write_str(&dump_header(DumpMode::Analysis, source_name))?;
    writeln!(out, "root {}", report.root)?;
    writeln!(
        out,
        "status {}",
        if report.analysis.bad { "bad" } else { "ok" }
    )?;
    writeln!(out, "may-abort {}", report.analysis.may_abort)?;
    writeln!(out, "processed-items {}", report.analysis.processed_items)?;
    writeln!(
        out,
        "counts contexts {} waiters {} facts {}",
        counts.contexts, counts.waiters, counts.facts
    )?;
    writeln!(out, "contexts:")?;
    for (context, data) in report.analysis.contexts.iter() {
        let key = data.key();
        writeln!(
            out,
            "  context {} body {} type-args {:?} entry-facts {} status {} may-abort {}",
            context,
            key.body,
            key.type_arguments,
            key.entry.fact_count(),
            if data.bad { "bad" } else { "ok" },
            data.may_abort,
        )?;
        writeln!(out, "    entry {:?}", key.entry)?;
        writeln!(out, "    bad-points:")?;
        for point in &data.bad_points {
            let mut write_reason = |message: &str| {
                writeln!(
                    out,
                    "      block {} operation {}: {}",
                    point.block, point.operation, message
                )
            };
            if let Some(reasons) = data.bad_reasons.get(point) {
                for reason in reasons {
                    write_reason(&reason.message)?;
                }
            } else {
                write_reason("a callee failed its capability check")?;
            }
        }
        writeln!(out, "    nodes:")?;
        data.nodes.visit(|point, state| {
            writeln!(
                out,
                "      point block {} operation {}: {:?}",
                point.block, point.operation, state
            )
        })?;
        writeln!(out, "    exits:")?;
        for (label, state) in &data.exits {
            writeln!(out, "      exit {label}: {state:?}")?;
        }
        let waiters: Vec<_> = data.waiters.iter().collect();
        writeln!(out, "    waiters {waiters:?}")?;
    }
    writeln!(out, "waiters:")?;
    for (waiter, data) in report.analysis.waiters.iter() {
        writeln!(
            out,
            "  waiter {} caller {} call-site {} call-point block {} operation {} callee {} continuation {} destination {} parameters {:?} shared-storage {:?} shared-loans {:?} suspended-facts {}",
            waiter,
            data.caller,
            data.call_site,
            data.call_point.block,
            data.call_point.operation,
            data.callee,
            data.continuation,
            data.destination,
            data.mapping.parameter_pairs,
            data.mapping.shared_storage,
            data.mapping.shared_loans,
            data.suspended_caller.fact_count(),
        )?;
    }
    Ok(())
}

fn format_span(span: crate::ids::Span) -> String {
    if span.is_synthetic() {
        "<synthetic>".to_owned()
    } else {
        format!("{}:{}..{}", span.file, span.start, span.end)
    }
}

fn format_type(types: &TypeInterner, ty: TypeId) -> String {
    let mut text = String::new();
    write_type(types, ty, &mut text);
    text
}

fn write_type(types: &TypeInterner, ty: TypeId, out: &mut String) {
    let Some(kind) = types.get(ty) else {
        let _ = write!(out, "{ty}");
        return;
    };
    match kind {
        TypeKind::Bool => out.push_str("bool"),
        TypeKind::Void => out.push_str("void"),
        TypeKind::Never => out.push_str("never"),
        TypeKind::Integer(kind) => out.push_str(int_name(*kind)),
        TypeKind::Float(kind) => out.push_str(match kind {
            FloatType::F32 => "f32",
            FloatType::F64 => "f64",
        }),
        TypeKind::Tuple(elements) => {
            out.push('(');
            for (index, element) in elements.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                write_type(types, *element, out);
            }
            if elements.len() == 1 {
                out.push(',');
            }
            out.push(')');
        }
        TypeKind::InlineArray { element, length } => {
            out.push('[');
            write_type(types, *element, out);
            let _ = write!(out, "; {length}]");
        }
        TypeKind::Slice { element } => {
            out.push('[');
            write_type(types, *element, out);
            out.push(']');
        }
        TypeKind::Reference { mode, target } => {
            out.push('&');
            if matches!(mode, crate::types::RefMode::Exclusive) {
                out.push_str("mut ");
            }
            write_type(types, *target, out);
        }
        TypeKind::Nominal {
            definition,
            arguments,
        } => {
            let _ = write!(out, "{definition}");
            if !arguments.is_empty() {
                out.push('<');
                for (index, argument) in arguments.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    write_type(types, *argument, out);
                }
                out.push('>');
            }
        }
        TypeKind::Function(signature) => {
            if let Some(signature) = types.callable(*signature) {
                out.push_str("fn(");
                for (index, parameter) in signature.parameters.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    write_type(types, parameter.passing_type, out);
                }
                out.push_str(") -> ");
                write_type(types, signature.result, out);
            } else {
                out.push_str("fn<?>");
            }
        }
        TypeKind::Closure {
            body, arguments, ..
        } => {
            let _ = write!(out, "closure({body}");
            for argument in arguments {
                out.push_str(", ");
                write_type(types, *argument, out);
            }
            out.push(')');
        }
        TypeKind::GeneratorFrame { body, arguments } => {
            let _ = write!(out, "generator({body}");
            for argument in arguments {
                out.push_str(", ");
                write_type(types, *argument, out);
            }
            out.push(')');
        }
        TypeKind::Parameter(parameter) => {
            let _ = write!(out, "parameter({parameter})");
        }
        TypeKind::Internal(internal) => {
            let _ = write!(out, "internal({internal:?})");
        }
    }
}

fn int_name(kind: IntType) -> &'static str {
    match kind {
        IntType::I8 => "i8",
        IntType::I16 => "i16",
        IntType::I32 => "i32",
        IntType::I64 => "i64",
        IntType::U8 => "u8",
        IntType::U16 => "u16",
        IntType::U32 => "u32",
        IntType::U64 => "u64",
        IntType::Usize => "usize",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Span;

    #[test]
    fn modes_parse_and_display_their_cli_spelling() {
        for mode in DumpMode::ALL {
            assert_eq!(DumpMode::parse(mode.as_str()), Some(mode));
            assert_eq!(mode.to_string(), mode.as_str());
        }
        assert_eq!(DumpMode::parse("trace"), None);
        assert_eq!(DumpMode::parse("MIR"), None);
    }

    #[test]
    fn headers_are_stable_and_name_the_source() {
        assert_eq!(
            dump_header(DumpMode::Mir, "program.lang"),
            "some-lang dump mir\n# source: program.lang\n# format: some-lang-dump-v1\n"
        );
    }

    #[test]
    fn writer_emits_header_and_sections_in_order() {
        let mut writer = DumpWriter::new(DumpMode::Schema, Vec::new());
        writer.write_header("program.lang").unwrap();
        writer.section("roles").unwrap();
        writer.write_line("role 0").unwrap();
        let bytes = writer.finish();

        assert_eq!(
            String::from_utf8(bytes).unwrap(),
            concat!(
                "some-lang dump schema\n",
                "# source: program.lang\n",
                "# format: some-lang-dump-v1\n",
                "[roles]\n",
                "role 0\n",
            )
        );
    }

    #[test]
    fn analysis_failure_notice_distinguishes_rejection_from_incompleteness() {
        use crate::diagnostic::ResourceLimitCode;
        let rejected = vec![Diagnostic::new(
            DiagnosticCode::Capability(crate::diagnostic::CapabilityCode::MissingPermission),
            "rejected",
            Span::synthetic(),
        )];
        assert_eq!(analysis_failure_notice(&rejected), "analysis rejected\n");

        let incomplete = vec![Diagnostic::new(
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Context),
            "incomplete",
            Span::synthetic(),
        )];
        assert_eq!(
            analysis_failure_notice(&incomplete),
            "analysis incomplete\n"
        );
    }
}
