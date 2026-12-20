//! On rejection, find one path that exhibits the reported conflict.
//! Never use diagnostic exploration to discharge an ownership requirement.

use super::*;
use crate::diagnostic::CapabilityCode;
use crate::ids::Span;
use crate::mir::{
    visit_operands, visit_terminator_operands, visit_terminator_places, CleanupReason, Operation,
};
use crate::source::SourceMap;
use z3::ast::{Ast, Dynamic};

/// A bounded search keeps the branch choices that a normal join can discard.
/// Each alternative has its own expressions, including earlier index values.
#[derive(Clone)]
struct Path {
    state: State,
    inputs: BTreeMap<LocalId, Value>,
    visited: BTreeMap<BlockId, u8>,
    origin_seen: bool,
    holders: BTreeSet<LocalId>,
    awaiting_use: bool,
    selection: Option<Region>,
    vacant: bool,
}

fn source(op: &OperationKind) -> Option<PlaceId> {
    match *op {
        OperationKind::Copy { source, .. }
        | OperationKind::Move { source, .. }
        | OperationKind::Borrow { source, .. }
        | OperationKind::CheckPlace(source) => Some(source),
        OperationKind::Drop { target, .. } => Some(target),
        _ => None,
    }
}

struct Failure<'a> {
    point: ProgramPoint,
    origin: Option<Span>,
    subject: Option<&'a Place>,
    requires_vacancy: Option<bool>,
    needs_holder: bool,
}

impl Path {
    /// Implicit cleanup ends a loan. Only an actual use can explain why the
    /// loan had to survive the conflicting access on this particular path.
    fn uses_holder(&self, body: &TypedBody, point: ProgramPoint) -> bool {
        let held = |local| self.holders.contains(&local);
        let mut used = false;
        let mut operand = |op: &Operand| used |= op.as_local().is_some_and(held);
        if let Some(op) = body.operation_at(point) {
            if let OperationKind::Drop { reason, .. } = op.kind {
                if !matches!(
                    reason,
                    CleanupReason::ExplicitDrop | CleanupReason::Temporary
                ) {
                    return false;
                }
            }
            visit_operands(&op.kind, &mut operand);
            let read = source(&op.kind);
            visit_places(&op.kind, &mut |id| {
                let place = &body.places[id];
                used |= (Some(id) == read || !place.is_direct()) && held(place.base);
            });
        } else if let Some(term) = body.terminator_at(point) {
            visit_terminator_operands(&term.kind, &mut operand);
            visit_terminator_places(&term.kind, &mut |id| {
                used |= held(body.places[id].base);
            });
        }
        used
    }

    fn observe(&mut self, proof: &Proof<'_>, failure: &Failure<'_>, op: &Operation) {
        use OperationKind::*;
        let place = |id| &proof.body.places[id];
        if Some(op.source.primary) == failure.origin
            && matches!(
                op.kind,
                Borrow { .. }
                    | Move { .. }
                    | Drop {
                        reason: CleanupReason::ExplicitDrop,
                        ..
                    }
            )
        {
            self.origin_seen = true;
            if let Some(id) = source(&op.kind) {
                let region = proof.region(&mut self.state, place(id));
                if region.is_some() {
                    self.selection = region;
                }
            }
        }
        if failure.needs_holder {
            // Follow the reported borrow through local copies and moves. A
            // later overwrite of the last holder rules out this candidate.
            let binding = match op.kind {
                Borrow {
                    destination,
                    source,
                    ..
                } => Some((
                    place(destination).base,
                    (!self.awaiting_use && Some(op.source.primary) == failure.origin)
                        || self.holders.contains(&place(source).base),
                )),
                Copy {
                    destination,
                    source,
                }
                | Move {
                    destination,
                    source,
                } => {
                    let src = place(source);
                    let held = self.holders.contains(&src.base);
                    if matches!(op.kind, Move { .. }) && src.is_direct() {
                        self.holders.remove(&src.base);
                    }
                    Some((place(destination).base, held))
                }
                Store {
                    destination,
                    incoming,
                } => {
                    let held = incoming
                        .as_local()
                        .is_some_and(|local| self.holders.remove(&local));
                    Some((destination, held))
                }
                Construct {
                    destination,
                    ref fields,
                    ..
                } => {
                    let mut held = false;
                    for local in fields.iter().filter_map(|field| field.as_local()) {
                        held |= self.holders.remove(&local);
                    }
                    Some((place(destination).base, held))
                }
                Drop { target, .. } if place(target).is_direct() => {
                    Some((place(target).base, false))
                }
                Cleanup { set, .. } => {
                    if let Some(cleanup) = proof.cleanups.get(set) {
                        for &id in &cleanup.roots {
                            self.holders.remove(&place(id).base);
                        }
                    }
                    None
                }
                _ => None,
            };
            if let Some((dst, held)) = binding {
                if held {
                    self.holders.insert(dst);
                } else {
                    self.holders.remove(&dst);
                }
            }
        }
        let Some(subject) = failure.subject else {
            return;
        };
        // Track presence only for a whole, unaliased binding. An indirect
        // update can invalidate any conclusion about the selected field.
        if failure.requires_vacancy.is_none() {
            return;
        }
        match op.kind {
            Move { source, .. } if place(source) == subject => self.vacant = true,
            Drop {
                target,
                reason: CleanupReason::ExplicitDrop,
            } if place(target) == subject => {
                self.vacant = true;
            }
            Store { destination, .. } if destination == subject.base => self.vacant = false,
            Copy { destination, .. }
            | Move { destination, .. }
            | Borrow { destination, .. }
            | Constant { destination, .. }
            | Construct { destination, .. }
            | Unary { destination, .. }
            | Binary { destination, .. }
            | Convert { destination, .. }
                if place(destination) == subject =>
            {
                self.vacant = false
            }
            _ => {}
        }
    }

    fn witness_at(
        &mut self,
        proof: &mut Proof<'_>,
        failure: &Failure<'_>,
        point: ProgramPoint,
        sources: &SourceMap,
    ) -> Option<String> {
        if self.awaiting_use {
            if self.uses_holder(proof.body, point) {
                return self.model(proof, sources);
            }
            return None;
        }
        if point != failure.point
            || !self.origin_seen
            || failure
                .requires_vacancy
                .is_some_and(|vacant| vacant != self.vacant)
            || (failure.needs_holder && self.holders.is_empty())
        {
            return None;
        }
        let mut test = self.state.reach.clone();
        if let (Some(first), Some(place)) = (&self.selection, failure.subject) {
            if first.base == place.base {
                if let Some(second) = proof.region(&mut self.state, place) {
                    test = Bool::and(&[test, first.overlap(&second)]);
                    if let Some(TypeKind::InlineArray { length, .. }) =
                        proof.types.get(proof.body.locals[place.base].ty)
                    {
                        for region in [first, &second] {
                            let end = region.end.clone().unwrap_or_else(|| Int::from_u64(*length));
                            test = Bool::and(&[test, region.start.lt(&end), end.le(*length)]);
                        }
                    }
                }
            }
        }
        // Freeze the overlap at the access. Later assignments can change the
        // indices before the next use of the original reference.
        self.state.reach = test;
        self.awaiting_use = failure.needs_holder;
        if self.awaiting_use {
            return None;
        }
        self.model(proof, sources)
    }

    fn model(&self, proof: &mut Proof<'_>, sources: &SourceMap) -> Option<String> {
        let test = &self.state.reach;
        if proof.check(std::slice::from_ref(test)) != SatResult::Sat {
            return None;
        }
        let model = proof.solver.get_model()?;
        // The solver also knows unrelated type ranges. Show only names used
        // by the path and the failing predicate, once per symbolic input.
        let mut seen = inputs(test);
        let mut bindings = Vec::new();
        for (&local, value) in &self.inputs {
            let ast = match value {
                Value::Number(n) => Dynamic::from_ast(n),
                Value::Predicate(b) => Dynamic::from_ast(b),
                Value::Slice(_) | Value::Split(_) | Value::ArrayLength(_) => continue,
            };
            if !ast.is_const() || !seen.remove(&ast.decl().name()) {
                continue;
            }
            let decl = &proof.body.locals[local];
            let name = sources
                .span_text(decl.source.primary)?
                .split(':')
                .next()?
                .trim()
                .trim_start_matches('@');
            if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let text = match value {
                Value::Number(n) if n.as_i128().is_none() => {
                    model.eval(n, true)?.as_i128()?.to_string()
                }
                Value::Predicate(b) if b.as_bool().is_none() => {
                    model.eval(b, true)?.as_bool()?.to_string()
                }
                _ => continue,
            };
            bindings.push(format!("{name} = {text}"));
            if bindings.len() == 6 {
                break;
            }
        }
        (!bindings.is_empty()).then(|| {
            format!(
                "Z3 found a possible counterexample in this function with {}",
                bindings.join(", ")
            )
        })
    }
}

impl Proof<'_> {
    fn witness(&mut self, failure: Failure<'_>, sources: &SourceMap) -> Option<String> {
        let body = self.body;
        let mut work = vec![(
            body.entry,
            Path {
                state: State::entry(),
                inputs: BTreeMap::new(),
                visited: BTreeMap::new(),
                origin_seen: failure.origin.is_none(),
                holders: BTreeSet::new(),
                awaiting_use: false,
                selection: None,
                vacant: failure
                    .subject
                    .is_some_and(|p| body.locals[p.base].role != LocalRole::Parameter),
            },
        )];
        let mut fuel = 8192usize;
        'paths: while let Some((id, mut path)) = work.pop() {
            let visits = path.visited.entry(id).or_default();
            if *visits >= 2 {
                continue;
            }
            *visits += 1;
            let block = &body.blocks[id];
            fuel = fuel.checked_sub(block.operations.len() + path.state.values.len() + 1)?;
            for (i, op) in block.operations.iter().enumerate() {
                let point = ProgramPoint::new(id, i as u32);
                if let Some(note) = path.witness_at(self, &failure, point, sources) {
                    return Some(note);
                }
                path.observe(self, &failure, op);
                if path.awaiting_use && path.holders.is_empty() {
                    continue 'paths;
                }
                self.operation(&mut path.state, point, &op.kind, false);
                let local = match op.kind {
                    OperationKind::StorageLive(local)
                        if body.locals[local].role == LocalRole::Parameter =>
                    {
                        local
                    }
                    OperationKind::Store { destination, .. }
                        if body.locals[destination].role == LocalRole::Binding =>
                    {
                        destination
                    }
                    _ => continue,
                };
                if !self.aliased.contains(&local) {
                    if let Some(v) = self.read(&mut path.state, local) {
                        path.inputs.entry(local).or_insert(v);
                    }
                }
            }
            let point = body.terminator_point(id)?;
            if let Some(note) = path.witness_at(self, &failure, point, sources) {
                return Some(note);
            }
            let term = &block.terminator;
            if Some(term.source.primary) == failure.origin {
                path.origin_seen = true;
            }
            match term.kind {
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    let Some(Value::Predicate(test)) = self.operand(&mut path.state, condition)
                    else {
                        continue;
                    };
                    for (target, guard) in [(else_block, test.not()), (then_block, test)] {
                        let reach = Bool::and(&[&path.state.reach, &guard]);
                        if self.check(std::slice::from_ref(&reach)) == SatResult::Sat {
                            let mut edge = path.clone();
                            edge.state.reach = reach;
                            work.push((target, edge));
                        }
                    }
                }
                TerminatorKind::Call {
                    destination,
                    continuation,
                    ..
                } => {
                    let place = &body.places[destination];
                    if place.is_direct() {
                        path.state.forget(place.base);
                        path.holders.remove(&place.base);
                        if !path.awaiting_use && Some(term.source.primary) == failure.origin {
                            path.holders.insert(place.base);
                        }
                        if failure.subject == Some(place) {
                            path.vacant = false;
                        }
                    }
                    work.push((continuation, path));
                }
                _ => {
                    for next in successors(&term.kind) {
                        work.push((next, path.clone()));
                    }
                }
            }
        }
        None
    }
}

pub(crate) fn counterexample(
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
    sources: &SourceMap,
    point: ProgramPoint,
    reason: (CapabilityCode, Option<Span>),
) -> Option<String> {
    let (code, origin) = reason;
    let session = ProofSession::default();
    let mut proof = Proof::new(
        &session,
        body,
        types,
        constants,
        cleanups,
        Purpose::Diagnostic,
    )?;
    let operation = body.operation_at(point).map(|op| &op.kind);
    let subject = operation.and_then(source).and_then(|id| body.place(id));
    let requires_vacancy = subject
        .filter(|p| p.is_direct() && !proof.aliased.contains(&p.base))
        .and(match code {
            CapabilityCode::UninitializedValue
            | CapabilityCode::UseAfterMove
            | CapabilityCode::UseAfterDrop => Some(true),
            CapabilityCode::UnjoinedTask | CapabilityCode::InvalidClaim => Some(false),
            _ => None,
        });
    // A declaration span is not a control-flow event.
    let origin = origin.filter(|&span| {
        !body.iter_locals().any(|(_, decl)| {
            matches!(decl.role, LocalRole::Binding | LocalRole::Parameter)
                && decl.source.primary == span
        })
    });
    let loan_conflict = match code {
        CapabilityCode::ConflictingBorrow => true,
        CapabilityCode::SurvivingDependency => matches!(
            operation,
            Some(OperationKind::Drop {
                reason: CleanupReason::ExplicitDrop,
                ..
            })
        ),
        _ => false,
    };
    proof.witness(
        Failure {
            point,
            origin,
            subject,
            requires_vacancy,
            needs_holder: loan_conflict && origin.is_some(),
        },
        sources,
    )
}
