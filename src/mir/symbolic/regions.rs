//! Prove separation between two evaluated half-open sequence ranges.

use super::*;

/// A split has two independent loans at the same program point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum RegionSite {
    Borrow(ProgramPoint),
    /// A non-invariant selection can refute a claim in this iteration.
    /// It cannot authorize an access across iterations.
    Iteration(ProgramPoint),
    Prefix(ProgramPoint),
    Suffix(ProgramPoint),
    Take(ProgramPoint, LocalId),
}

impl RegionSite {
    fn point(self) -> ProgramPoint {
        match self {
            Self::Borrow(at)
            | Self::Iteration(at)
            | Self::Prefix(at)
            | Self::Suffix(at)
            | Self::Take(at, _) => at,
        }
    }
}

/// An omitted upper bound extends to the end of the sequence. Using infinity
/// for that bound can only make a separation proof harder.
#[derive(Clone)]
pub(super) struct Region {
    pub(super) base: LocalId,
    pub(super) start: Int,
    pub(super) end: Option<Int>,
}

impl Region {
    /// A successful reborrow is a subset of the captured slice. Intersect
    /// the translated bounds with it so an unknown index cannot extend the
    /// loan past its parent. Runtime bounds checks still reject bad indices.
    fn reborrow(&self, start: Int, end: Option<Int>) -> Self {
        let start = &self.start + start;
        let end = end.map(|n| &self.start + n);
        Self {
            base: self.base,
            start: start.ge(&self.start).ite(&start, &self.start),
            end: match (end, &self.end) {
                (Some(n), Some(limit)) => Some(n.le(limit).ite(&n, limit)),
                (Some(n), None) => Some(n),
                (None, end) => end.clone(),
            },
        }
    }

    /// Several instances of a cyclic site can survive. Compare them only
    /// when every instance uses the same bounds and the same view origin.
    fn invariant(&self, body: &TypedBody, state: &State, place: &Place) -> bool {
        let parameter = |id| {
            let local = &body.locals[id];
            local.role == LocalRole::Parameter
                && local.binding_mutability == crate::mir::BindingMutability::Immutable
        };
        if place.projections.len() > 1 && !parameter(place.base) {
            return false;
        }
        let stable = |bound: &Int| {
            bound.as_u64().is_some()
                || state.values.iter().any(|(&id, value)| {
                    parameter(id) && matches!(value, Value::Number(n) if n == bound)
                })
        };
        stable(&self.start) && self.end.as_ref().is_none_or(stable)
    }

    pub(super) fn overlap(&self, other: &Self) -> Bool {
        let mut tests = Vec::new();
        for end in [self.end.as_ref(), other.end.as_ref()]
            .into_iter()
            .flatten()
        {
            tests.push(self.start.lt(end));
            tests.push(other.start.lt(end));
        }
        Bool::and(&tests)
    }

    /// Both selections have passed their bounds checks. If one extends
    /// to the end of this same sequence, the other one's explicit end
    /// must fit. An out-of-range input cannot witness separation.
    fn overlap_on_success(&self, current: &Place, previous: &Self, old: &Place) -> Option<Bool> {
        let open = |step: &Projection| matches!(step, Projection::Subslice { end: None, .. });
        let a = open(current.sequence_selection()?);
        let b = open(old.sequence_selection()?);
        // Explicit bounds already use the root's coordinates. An open
        // end can use the other selection's bound only in the same view.
        if current.base != old.base && (a || b) {
            return None;
        }
        let end = match (a, b) {
            (true, false) => previous.end.as_ref()?,
            (false, true) => self.end.as_ref()?,
            _ => return Some(self.overlap(previous)),
        };
        Some(Bool::and(&[self.start.lt(end), previous.start.lt(end)]))
    }
}

impl Proof<'_> {
    /// Capture the boundary before the call consumes its input. Both outputs
    /// use the same coordinates as the slice that was split.
    pub(super) fn split_at(
        &self,
        state: &mut State,
        point: ProgramPoint,
        args: &[crate::mir::CallArgument],
    ) -> Option<Value> {
        let [view, index] = args else { return None };
        let Value::Slice(origin) = self.operand(state, view.operand)? else {
            return None;
        };
        let Value::Number(n) = self.operand(state, index.operand)? else {
            return None;
        };
        let input = state.regions.get(&origin)?;
        let prefix = input.reborrow(Int::from_u64(0), Some(n.clone()));
        let suffix = input.reborrow(n, None);
        state.regions.insert(RegionSite::Prefix(point), prefix);
        state.regions.insert(RegionSite::Suffix(point), suffix);
        Some(Value::Split(point))
    }

    fn index(&self, state: &mut State, local: LocalId) -> Option<Int> {
        let Value::Number(value) = self.read(state, local)? else {
            return None;
        };
        Some(value)
    }

    pub(super) fn region(&self, state: &mut State, place: &Place) -> Option<Region> {
        let (step, prefix) = place.projections.split_last()?;
        if !matches!(prefix, [] | [Projection::Dereference]) || self.aliased.contains(&place.base) {
            return None;
        }
        let parent = match state.values.get(&place.base) {
            Some(&Value::Slice(site)) => Some(state.regions.get(&site)?.clone()),
            _ => None,
        };
        if place.projections == [Projection::Dereference] {
            return parent;
        }
        let (start, end) = match *step {
            Projection::Index(i) => {
                let index = self.index(state, i)?;
                let end = &index + 1;
                (index, Some(end))
            }
            Projection::Subslice { start, end } => (
                match start {
                    Some(i) => self.index(state, i)?,
                    None => Int::from_u64(0),
                },
                match end {
                    Some(i) => Some(self.index(state, i)?),
                    None => None,
                },
            ),
            _ => return None,
        };
        if prefix == [Projection::Dereference] {
            if let Some(input) = parent {
                return Some(input.reborrow(start, end));
            }
        }
        let end = end.or_else(|| {
            let length = match self.types.get(self.body.locals[place.base].ty)? {
                TypeKind::InlineArray { length, .. } => *length,
                _ => match state.values.get(&place.base)? {
                    Value::ArrayLength(length) => *length,
                    _ => return None,
                },
            };
            Some(Int::from_u64(length))
        });
        Some(Region {
            base: place.base,
            start,
            end,
        })
    }

    fn must_overlap(
        &mut self,
        reach: &Bool,
        current: (&Place, &Region),
        (site, previous): (RegionSite, &Region),
    ) -> bool {
        let Some(
            OperationKind::Borrow { source, .. }
            | OperationKind::Move { source, .. }
            | OperationKind::Drop { target: source, .. },
        ) = self.body.operation_at(site.point()).map(|op| &op.kind)
        else {
            return false;
        };
        let old = &self.body.places[*source];
        let (place, region) = current;
        let Some(overlap) = region.overlap_on_success(place, previous, old) else {
            return false;
        };
        self.conflict_queries
            .check(self.solver, &[reach.clone(), overlap.not()])
            == SatResult::Unsat
    }

    pub(super) fn access(
        &mut self,
        state: &mut State,
        point: ProgramPoint,
        id: PlaceId,
        remember: Option<RegionSite>,
        cyclic: bool,
    ) {
        if remember.is_none() && state.regions.is_empty() {
            return;
        }
        let place = &self.body.places[id];
        let Some(region) = self.region(state, place) else {
            return;
        };
        let selection = matches!(
            self.body.operation_at(point).map(|op| &op.kind),
            Some(OperationKind::Borrow { source, .. }
                | OperationKind::Move { source, .. }
                | OperationKind::Copy { source, .. }
                | OperationKind::Drop { target: source, reason: crate::mir::CleanupReason::AssignmentOverwrite })
                if *source == id
        );
        for (&site, previous) in &state.regions {
            if previous.base != region.base || site.point() == point {
                continue;
            }
            let conflict = selection
                && (region.end.is_some() || previous.end.is_some())
                && self.conflict_queries.0 > 0
                && match site {
                    RegionSite::Borrow(_) | RegionSite::Iteration(_) => true,
                    RegionSite::Take(at, _) => {
                        state.unrepaired.contains(&at)
                            && matches!(place.projections.as_slice(), [Projection::Index(_)])
                    }
                    _ => false,
                };
            let prove = !matches!(site, RegionSite::Iteration(_)) && self.queries.0 > 0;
            if !prove && !conflict {
                continue;
            }
            if !prove
                || self.check(&[state.reach.clone(), region.overlap(previous)]) != SatResult::Unsat
            {
                if conflict && self.must_overlap(&state.reach, (place, &region), (site, previous)) {
                    if let RegionSite::Take(at, index) = site {
                        self.result.vacant_elements.insert((point, id), (at, index));
                    } else {
                        self.result.overlapping.insert((site.point(), point, id));
                    }
                }
                continue;
            }
            match site {
                RegionSite::Take(_, a) => {
                    // The family abstraction names the index temporary. Do
                    // not generalize a point-specific result to a reused key.
                    if let [Projection::Index(b)] = place.projections.as_slice() {
                        if self.selections.contains(&a) && self.selections.contains(b) {
                            self.result.distinct_members.insert((a, *b));
                            if let Some(position) = previous.start.as_u64() {
                                self.result.excluded_positions.insert((*b, position));
                            }
                        }
                    }
                }
                RegionSite::Borrow(_) | RegionSite::Prefix(_) | RegionSite::Suffix(_) => {
                    self.result.disjoint.insert((site, point, id));
                }
                RegionSite::Iteration(_) => unreachable!("no cross-iteration separation"),
            }
        }
        if let Some(site) = remember {
            if !cyclic || region.invariant(self.body, state, place) {
                if let RegionSite::Take(origin, _) = site {
                    state.unrepaired.insert(origin);
                }
                state.regions.insert(site, region);
            } else if let RegionSite::Borrow(origin) = site {
                state.regions.insert(RegionSite::Iteration(origin), region);
            }
        }
    }
}
