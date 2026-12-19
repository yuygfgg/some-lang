//! Prove separation between two evaluated half-open sequence ranges.

use super::*;

/// An omitted upper bound extends to the end of the sequence. Using infinity
/// for that bound can only make a separation proof harder.
#[derive(Clone)]
pub(super) struct Region {
    pub(super) base: LocalId,
    pub(super) start: Int,
    pub(super) end: Option<Int>,
}

impl Region {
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
}

impl Proof<'_> {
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
        Some(Region {
            base: place.base,
            start,
            end,
        })
    }

    pub(super) fn access(
        &mut self,
        state: &mut State,
        point: ProgramPoint,
        id: PlaceId,
        remember: bool,
        cyclic: bool,
    ) {
        if !remember && state.regions.is_empty() {
            return;
        }
        let place = &self.body.places[id];
        let Some(region) = self.region(state, place) else {
            return;
        };
        let selection = |place: &Place| match place.projections.as_slice() {
            [Projection::Index(index)] => Some(*index),
            _ => None,
        };
        for (&site, previous) in &state.regions {
            if previous.base != region.base || site == point || self.queries.0 == 0 {
                continue;
            }
            if self.check(&[state.reach.clone(), region.overlap(previous)]) != SatResult::Unsat {
                continue;
            }
            match self.body.operation_at(site).expect("recorded access").kind {
                OperationKind::Borrow { .. } => {
                    self.result.disjoint.insert((site, point, id));
                }
                OperationKind::Move { source, .. } | OperationKind::Drop { target: source, .. } => {
                    // The family abstraction names the index temporary. Do
                    // not generalize a point-specific result to a reused key.
                    if let (Some(a), Some(b)) =
                        (selection(&self.body.places[source]), selection(place))
                    {
                        if self.selections.contains(&a) && self.selections.contains(&b) {
                            self.result.distinct_members.insert((a, b));
                        }
                    }
                }
                _ => unreachable!("only borrows and extractions record a region"),
            }
        }
        if remember && (!cyclic || region.invariant(self.body, state, place)) {
            state.regions.insert(point, region);
        }
    }
}
