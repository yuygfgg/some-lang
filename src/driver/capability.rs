//! Collect source evidence after tabulation. A repeated visit can expose new
//! causes at the same point. A proposed edit must address the same question
//! at every reported occurrence of the expression.

use super::preview::{Preview, PreviewResult};
use super::*;
use crate::analysis::{ContextData, MustFact};
use crate::diagnostic::{
    AssumptionBinding, AssumptionClause, AssumptionPreview, CheckEvidence, UnsafeSuggestion,
};
use crate::ids::{LocalId, PlaceId, ScopeId};
use crate::mir::{Assumption, AssumptionKind, LocalRole, Operation, OperationKind};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report<'a> {
    code: CapabilityCode,
    message: &'a str,
    note: Option<&'a str>,
    evidence: Option<CheckEvidence<Span>>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Site<'a> {
    body: BodyId,
    point: ProgramPoint,
    origin: Option<Span>,
    check: Option<&'a CheckEvidence<LocalId>>,
}

#[derive(Default)]
struct Causes<'a> {
    labels: BTreeSet<(Span, &'static str)>,
    sites: BTreeSet<Site<'a>>,
}

type Reports<'a> = BTreeMap<Span, BTreeMap<Report<'a>, Causes<'a>>>;

pub(super) fn diagnostics(
    program: &CompiledProgram,
    analysis: &ProgramAnalysis,
    bodies: &BTreeMap<BodyId, TypedBody>,
    prepared: &PreparedBodyShapeTable,
    types: &TypeInterner,
    entry_span: Span,
    preview: &mut Preview<'_>,
) -> Vec<Diagnostic> {
    let mut reports = Reports::new();
    for (_, data) in analysis.contexts.iter() {
        let Some(body) = bodies.get(&data.key().body) else {
            continue;
        };
        for (&point, reasons) in &data.bad_reasons {
            let span = body.source_span(point).unwrap_or(entry_span);
            if consumed_capture(data, body, point, prepared)
                && report_calls(&mut reports, analysis, bodies, data, span)
            {
                continue;
            }
            for reason in reasons {
                let check = reason.evidence.as_deref();
                let primary = match check.map(|c| &c.requirement) {
                    Some(Requirement::Assumption { kind }) => body
                        .operation_at(point)
                        .and_then(|op| op.assumption(*kind))
                        .map_or(span, |claim| claim.span),
                    _ => span,
                };
                // A transformation can splice one expression into several
                // branches. Keep both MIR sites under the same source span.
                let primary = program.sources.copied_span(primary).unwrap_or(primary);
                let report = Report {
                    code: reason.code,
                    message: &reason.message,
                    note: reason.note,
                    evidence: check.and_then(|c| locate(c, body, &program.sources)),
                };
                let causes = reports
                    .entry(primary)
                    .or_default()
                    .entry(report)
                    .or_default();
                if let Some((span, label)) = reason.origin {
                    let original = program.sources.copied_span(span).unwrap_or(span);
                    causes.labels.insert((original, label));
                }
                causes.sites.insert(Site {
                    body: body.id,
                    point,
                    origin: reason.origin.map(|(site, _)| site),
                    check,
                });
            }
        }
    }

    if reports.is_empty() {
        // Propagated failures normally have a local cause in another
        // context. Keep the call site if only propagation evidence exists.
        let site = analysis.contexts.iter().find_map(|(_, data)| {
            let body = bodies.get(&data.key().body)?;
            data.bad_points
                .iter()
                .find_map(|&point| body.source_span(point))
        });
        return vec![Diagnostic::new(
            DiagnosticCode::Capability(CapabilityCode::InvalidTransfer),
            "cannot verify that the called function preserves ownership and outstanding borrows",
            site.unwrap_or(entry_span),
        )
        .with_note("check that borrowed values remain initialized on return and that references do not outlive their owners")];
    }

    let mut diagnostics = Vec::new();
    for (span, group) in reports {
        let single_report = group.len() == 1;
        for (report, causes) in group {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::Capability(report.code),
                report.message,
                span,
            );
            diagnostic.evidence = report.evidence.map(Box::new);
            for (origin, label) in causes.labels {
                if origin != span && !origin.is_synthetic() {
                    diagnostic = diagnostic.with_related(origin, label);
                }
            }
            if let Some(note) = report.note {
                diagnostic = diagnostic.with_note(note);
            }
            if let Some(note) = diagnostic
                .evidence
                .as_deref()
                .and_then(|check| explain_requirement(check, &program.sources))
            {
                diagnostic = diagnostic.with_note(note);
            }
            if let Some(site) = causes.sites.first() {
                let body = &bodies[&site.body];
                if assignment_selection(body, site) {
                    diagnostic = diagnostic.with_note(
                        "to check the selection separately, borrow the destination with `&mut` and assign through that reference",
                    );
                }
                if let Some(note) = crate::mir::symbolic::counterexample(
                    body,
                    types,
                    &program.constants,
                    &program.cleanup_sets,
                    &program.sources,
                    site.point,
                    (report.code, site.origin),
                ) {
                    diagnostic = diagnostic.with_note(note);
                }
                if single_report && causes.sites.len() == 1 {
                    diagnostic.suggestion = suggest(program, body, site, preview).map(Box::new);
                }
            }
            diagnostics.push(diagnostic);
        }
    }
    diagnostics
}

/// The old-value read of a compound assignment shares its source span
/// with the overwrite. Replacing that span would also replace the write.
fn assignment_selection(body: &TypedBody, site: &Site<'_>) -> bool {
    let Some(CheckEvidence {
        requirement:
            Requirement::Target { .. }
            | Requirement::Disjoint { .. }
            | Requirement::ElementInitialized { .. },
        outcome: CheckOutcome::Unproven | CheckOutcome::Unresolved,
    }) = site.check
    else {
        return false;
    };
    let Some(op) = body.operation_at(site.point) else {
        return false;
    };
    let overwrite = |kind: &OperationKind| match *kind {
        OperationKind::Drop {
            target,
            reason: crate::mir::CleanupReason::AssignmentOverwrite,
        } => Some(target),
        _ => None,
    };
    if let OperationKind::Copy { source, .. } = op.kind {
        return body.iter_blocks().any(|(_, block)| {
            block.operations.iter().any(|write| {
                write.source.primary == op.source.primary && overwrite(&write.kind) == Some(source)
            })
        });
    }
    overwrite(&op.kind).is_some()
}

fn explain_requirement(check: &CheckEvidence<Span>, sources: &SourceMap) -> Option<String> {
    match (&check.requirement, check.outcome) {
        (Requirement::ElementInitialized { .. }, CheckOutcome::Violated) => {
            Some("the selected element is uninitialized at this access".to_owned())
        }
        (Requirement::ElementInitialized { .. }, CheckOutcome::Unproven) => {
            Some("the checker could not prove that the selected element is initialized".to_owned())
        }
        (Requirement::Disjoint { .. }, CheckOutcome::Violated) => {
            Some("the two selections overlap whenever the access succeeds".to_owned())
        }
        (Requirement::Disjoint { anchors }, CheckOutcome::Unproven) => {
            let names = anchors
                .iter()
                .map(|&span| binding_name(sources, span).map(|name| format!("`{name}`")))
                .collect::<Option<Vec<_>>>()?;
            Some(format!(
                "the checker could not rule out overlap with {}",
                names.join(", ")
            ))
        }
        (Requirement::Target { candidates }, CheckOutcome::Unresolved) => {
            let names = candidates
                .iter()
                .take(4)
                .map(|&span| binding_name(sources, span).map(|name| format!("`{name}`")))
                .collect::<Option<Vec<_>>>()?;
            let rest = candidates.len() - names.len();
            let mut note = format!("possible source arrays include {}", names.join(", "));
            if rest > 0 {
                note.push_str(&format!(" and {rest} more"));
            }
            Some(note)
        }
        (Requirement::SameSource, CheckOutcome::Unresolved) => Some(
            "use the row views inside the branch that identifies their source matrix".to_owned(),
        ),
        (Requirement::Coverage, CheckOutcome::Unproven) => Some(
            "include each row exactly once. If you omit a view, first check that `row_count(&view) == 0`".to_owned(),
        ),
        (Requirement::RowsRetained, CheckOutcome::Unproven) => Some(
            "keep each nonempty part for recombination. Before dropping a spare view, check that `row_count(&view) == 0`".to_owned(),
        ),
        _ => None,
    }
}

fn binding_name(sources: &SourceMap, span: Span) -> Option<&str> {
    let text = sources.span_text(span)?;
    let tokens = crate::frontend::lex(span.file, text);
    match &tokens.tokens.first()?.kind {
        crate::frontend::token::TokenKind::Ident(name) if text == name => Some(text),
        _ => None,
    }
}

fn access_source(kind: &OperationKind) -> Option<PlaceId> {
    match *kind {
        OperationKind::Copy { source, .. }
        | OperationKind::Move { source, .. }
        | OperationKind::Borrow { source, .. } => Some(source),
        _ => None,
    }
}

/// An edit must affect one selection. A move of the resulting temporary
/// can have the same span, but it does not select another element.
fn editable_selection(program: &CompiledProgram, source: Span) -> Option<Span> {
    let span = program.sources.editable_span(source)?;
    let mut copies = program
        .bodies
        .iter()
        .flat_map(|body| {
            body.iter_blocks()
                .flat_map(|(_, block)| &block.operations)
                .filter(move |op| {
                    access_source(&op.kind)
                        .and_then(|id| body.place(id))
                        .is_some_and(|p| p.sequence_selection().is_some())
                })
        })
        .filter(|op| program.sources.copied_span(op.source.primary) == Some(span));
    copies.next()?;
    copies.next().is_none().then_some(span)
}

/// Check the edit in the already expanded module. This does not execute
/// transformations. Parentheses can separate a keyword from the access or
/// keep a block at the start of an infix call inside its expression.
fn replacement(
    sources: &SourceMap,
    source: Span,
    kind: AssumptionKind,
    binding: &str,
    example: &str,
    additional: &[AssumptionClause],
    nested: bool,
) -> Option<String> {
    let module = sources.text(source.file)?;
    let expression = sources.span_text(source)?;
    let call = |kind: AssumptionKind, names: &str, inner: &str| {
        let name = kind.name();
        let separator = if names.is_empty() { "" } else { ", " };
        format!("{name}({names}{separator}{inner})")
    };
    // At statement start the parser can accept `unsafe { ... } + x;`
    // as two statements. Keep a possible following operator attached.
    let tail = module[source.end as usize..].trim_start();
    let delimited = tail.starts_with([';', ',', ')', ']', '}']);
    for (open, close) in [("", ""), ("(", ")")] {
        if !nested && !delimited && open.is_empty() {
            continue;
        }
        let render = |names: &str| {
            let mut access = call(kind, names, expression);
            for clause in additional {
                let anchors = clause
                    .bindings
                    .iter()
                    .map(|b| b.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                access = call(clause.kind, &anchors, &access);
            }
            if nested {
                format!("{open}{access}{close}")
            } else {
                format!("{open}unsafe {{ {access} }}{close}")
            }
        };
        // Parse a real identifier in place of the owner placeholder.
        let mut edited = module.to_owned();
        edited.replace_range(source.start as usize..source.end as usize, &render(example));
        if !crate::frontend::parse_source(source.file, &edited).has_errors() {
            return Some(render(binding));
        }
    }
    None
}

fn consumed_capture(
    data: &ContextData,
    body: &TypedBody,
    point: ProgramPoint,
    prepared: &PreparedBodyShapeTable,
) -> bool {
    let Some(operation) = body.operation_at(point) else {
        return false;
    };
    let Some(source) = access_source(&operation.kind) else {
        return false;
    };
    let slot = prepared
        .get(body.id)
        .and_then(|p| p.shape.capture_field_slot(source));
    slot.is_some_and(|slot| {
        data.key().entry.iter().any(|(_, base)| {
            base.must().is_some_and(|must| {
                must.contains(&MustFact::vacant(slot))
                    || must.contains(&MustFact::field_vacant(slot))
            })
        })
    })
}

/// Attribute a pre-consumed capture to the invocation. Keep the field use
/// in the closure as a related location.
fn report_calls(
    reports: &mut Reports<'_>,
    analysis: &ProgramAnalysis,
    bodies: &BTreeMap<BodyId, TypedBody>,
    data: &ContextData,
    span: Span,
) -> bool {
    let mut reported = false;
    for id in &data.waiters {
        let Some(waiter) = analysis.waiters.get(*id) else {
            continue;
        };
        let caller = analysis
            .contexts
            .get(waiter.caller)
            .and_then(|caller| bodies.get(&caller.key().body));
        let Some(call) = caller.and_then(|body| body.source_span(waiter.call_point)) else {
            continue;
        };
        let report = Report {
            code: CapabilityCode::ConsumedCapture,
            message: "this call requires a capture that has already been consumed",
            note: Some("a closure that moves out a capture must restore it before another call"),
            evidence: Some(CheckEvidence::new(
                Requirement::Capture,
                CheckOutcome::Unproven,
            )),
        };
        reports
            .entry(call)
            .or_default()
            .entry(report)
            .or_default()
            .labels
            .insert((span, "the closure uses the capture here"));
        reported = true;
    }
    reported
}

/// Only declarations from the body that owns the requirement can identify
/// its operands. Resolve locations before the MIR and source maps diverge.
fn locate(
    check: &CheckEvidence<LocalId>,
    body: &TypedBody,
    sources: &SourceMap,
) -> Option<CheckEvidence<Span>> {
    let declared = |&id: &LocalId| Some(sources.original_span(body.local(id)?.source.primary));
    use Requirement::*;
    let requirement = match &check.requirement {
        Disjoint { anchors } => Disjoint {
            anchors: anchors.iter().map(declared).collect::<Option<_>>()?,
        },
        Target { candidates } => Target {
            candidates: candidates.iter().map(declared).collect::<Option<_>>()?,
        },
        ElementInitialized { previous } => ElementInitialized {
            previous: previous.map(|span| sources.original_span(span)),
        },
        Assumption { kind } => Assumption { kind: *kind },
        NoConflictingLoan => NoConflictingLoan,
        LiveDescriptor => LiveDescriptor,
        ReadPermission => ReadPermission,
        WritePermission => WritePermission,
        Initialized => Initialized,
        Ownership => Ownership,
        Copyable => Copyable,
        AddressStable => AddressStable,
        CallSignature => CallSignature,
        VacancyContract => VacancyContract,
        Restoration => Restoration,
        Capture => Capture,
        Generator => Generator,
        SameSource => SameSource,
        SeparateGroups => SeparateGroups,
        RowsRetained => RowsRetained,
        Coverage => Coverage,
        Join => Join,
        Publication => Publication,
        ThreadSafety => ThreadSafety,
        Destructor => Destructor,
        Transfer => Transfer,
    };
    Some(CheckEvidence::new(requirement, check.outcome))
}

/// Bindings visible in the source, including names that the checker
/// no longer needs after their last use.
struct VisibleBindings<'a> {
    sources: &'a SourceMap,
    body: &'a TypedBody,
    scopes: Vec<ScopeId>,
    names: BTreeMap<(ScopeId, &'a str), Option<LocalId>>,
}

impl<'a> VisibleBindings<'a> {
    fn at(sources: &'a SourceMap, body: &'a TypedBody, op: &Operation) -> Option<Self> {
        // The result temporary is allocated in the lexical scope of the
        // access. Resolve a proposed name in this scope and its parents.
        // Bindings in completed blocks cannot shadow a live holder.
        let destination = match op.kind {
            OperationKind::Borrow { destination, .. }
            | OperationKind::Move { destination, .. }
            | OperationKind::Copy { destination, .. } => destination,
            _ => return None,
        };
        let scope = body.local(body.place(destination)?.base)?.scope;
        let scopes =
            std::iter::successors(Some(scope), |&id| body.scope(id)?.parent).collect::<Vec<_>>();
        let mut names = BTreeMap::new();
        for (id, local) in body.iter_locals() {
            let declaration = local.source.primary;
            if !matches!(local.role, LocalRole::Binding | LocalRole::Parameter)
                || (declaration.file == op.source.primary.file
                    && declaration.start >= op.source.primary.start)
            {
                continue;
            }
            if let Some(text) = sources.span_text(declaration) {
                names
                    .entry((local.scope, text))
                    .and_modify(|v| *v = None)
                    .or_insert(Some(id));
            }
        }
        Some(Self {
            sources,
            body,
            scopes,
            names,
        })
    }

    fn resolve(&self, anchor: LocalId, span: Span) -> Option<AssumptionBinding> {
        let declaration = self.body.local(anchor)?.source;
        if declaration.generated_from.is_some() {
            return None;
        }
        let declaration = self.sources.copied_span(declaration.primary)?;
        let text = binding_name(self.sources, declaration)?;
        if declaration.file != span.file
            || declaration.end > span.start
            || self
                .scopes
                .iter()
                .find_map(|&id| self.names.get(&(id, text)))
                != Some(&Some(anchor))
        {
            return None;
        }
        Some(AssumptionBinding {
            declaration,
            name: text.to_owned(),
        })
    }
}

/// A successful replay is necessary for a replacement. It never establishes
/// a programmer obligation. Do not infer either fact from diagnostic text.
fn suggest(
    program: &CompiledProgram,
    body: &TypedBody,
    site: &Site<'_>,
    preview: &mut Preview<'_>,
) -> Option<UnsafeSuggestion> {
    let check = site.check?;
    if !preview.can_check(1) {
        return None;
    }
    // A single separation claim must cover every remaining comparison.
    // Each candidate owner represents a separate target claim.
    let (kind, claims): (_, Vec<&[LocalId]>) = match (&check.requirement, check.outcome) {
        (Requirement::Disjoint { anchors }, CheckOutcome::Unproven) if !anchors.is_empty() => {
            (AssumptionKind::Disjoint, vec![anchors.as_slice()])
        }
        (Requirement::Target { candidates }, CheckOutcome::Unresolved)
            if candidates.len() > 1 && preview.can_check(candidates.len()) =>
        {
            (
                AssumptionKind::Target,
                candidates.iter().map(std::slice::from_ref).collect(),
            )
        }
        (Requirement::ElementInitialized { .. }, CheckOutcome::Unproven) => {
            (AssumptionKind::Initialized, vec![&[]])
        }
        _ => return None,
    };
    let op = body.operation_at(site.point)?;
    let available = |kind| {
        op.assumption(kind).is_none()
            && !program
                .shadowed_assumptions
                .contains(&(op.source.primary, kind))
    };
    if op.source.generated_from.is_some() {
        return None;
    }
    let sources = &program.sources;
    let span = editable_selection(program, op.source.primary)?;
    let visible = VisibleBindings::at(sources, body, op)?;
    let make_claim = |kind, anchors: &[LocalId]| {
        if !available(kind) || !kind.accepts_source(sources.span_text(span)?, &op.kind) {
            return None;
        }
        let claim = Assumption {
            kind,
            anchors: anchors.into(),
            span: op.source.primary,
        };
        let bindings = anchors
            .iter()
            .map(|&id| visible.resolve(id, span))
            .collect::<Option<Vec<_>>>()?;
        Some((claim, bindings))
    };
    let mut previews = Vec::with_capacity(claims.len());
    let mut additional = Vec::new();
    for anchors in claims {
        let (claim, bindings) = make_claim(kind, anchors)?;
        let mut result = preview.check(body.id, site.point, std::slice::from_ref(&claim));
        if let PreviewResult::NeedsSeparation(ref missing) = result {
            // An owner template can have different competitors for each
            // choice. Never infer a common comparison from one alternative.
            if kind != AssumptionKind::Initialized || !preview.can_check(1) {
                return None;
            }
            let (separation, names) = make_claim(AssumptionKind::Disjoint, missing)?;
            additional.push(AssumptionClause {
                kind: separation.kind,
                bindings: names,
            });
            result = preview.check(body.id, site.point, &[claim, separation]);
        }
        let other_failing_operations = match result {
            PreviewResult::Accepted => 0,
            PreviewResult::OtherErrors(n) => n,
            PreviewResult::Unavailable | PreviewResult::NeedsSeparation(_) => return None,
        };
        previews.push(AssumptionPreview {
            bindings,
            other_failing_operations,
        });
    }
    let first = previews.first()?;
    let example = first.binding_names();
    let (binding, mut obligation) = match kind {
        AssumptionKind::Initialized => (
            "",
            "Use only if the selected element is initialized every time this access executes.".to_owned(),
        ),
        AssumptionKind::Disjoint if !matches!(op.kind, OperationKind::Borrow { .. }) => (
            example.as_str(),
            "Use only if the selected element is disjoint from each named borrow at this access.".to_owned(),
        ),
        AssumptionKind::Disjoint if first.bindings.len() == 1 => (
            example.as_str(),
            format!("Use only if this selection and `{example}` stay disjoint while both borrows are live."),
        ),
        AssumptionKind::Disjoint => (
            example.as_str(),
            "Use only if this selection stays disjoint from each named borrow for as long as the two borrows coexist.".to_owned(),
        ),
        AssumptionKind::Target => (
            "<owner>",
            "Replace `<owner>` only if you know which array backs this borrow on every path."
                .to_string(),
        ),
    };
    if !additional.is_empty() {
        obligation.push_str(" The selection must also stay disjoint from each named borrow.");
    }
    let replacement = replacement(
        sources,
        op.source.primary,
        kind,
        binding,
        &example,
        &additional,
        !op.assumptions.is_empty(),
    )?;
    Some(UnsafeSuggestion {
        kind,
        additional,
        span,
        replacement,
        obligation,
        previews,
    })
}
