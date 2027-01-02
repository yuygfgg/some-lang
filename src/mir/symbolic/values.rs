//! Model scalar definitions, checked arithmetic and constant index queries.

use super::*;

/// Use mathematical integers for checked operations. An overflow or a failed
/// conversion has no continuing execution. Unsupported expressions get fresh
/// values, including projected loads and call results.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Value {
    Number(Int),
    Predicate(Bool),
    /// The slice snapshot at this site dominates every use of this descriptor.
    /// Copies keep it. A join of different sites loses it.
    Slice(RegionSite),
    /// Destructuring the pair recovers the corresponding slice snapshot.
    Split(ProgramPoint),
    /// A direct array literal has a known length until its handle can change.
    ArrayLength(u64),
}

impl Value {
    pub(super) fn select(self, terms: &Terms, choice: Bool, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Number(a), Self::Number(b)) => Some(Self::Number(terms.select(choice, a, b))),
            (Self::Predicate(a), Self::Predicate(b)) => Some(Self::Predicate(
                terms.or(terms.and(choice, a), terms.and(terms.not(choice), b)),
            )),
            _ => None,
        }
    }

    fn binary(self, terms: &Terms, op: BinaryOp, rhs: Self) -> Option<Self> {
        use BinaryOp::*;
        use Value::*;
        let (a, b) = match (self, rhs) {
            (Number(a), Number(b)) => (a, b),
            (Predicate(a), Predicate(b)) => {
                return Some(Predicate(match op {
                    Eq => terms.iff(a, b),
                    Ne => terms.not(terms.iff(a, b)),
                    _ => return None,
                }))
            }
            _ => return None,
        };
        Some(match op {
            Add => Number(terms.add(a, b)),
            Sub => Number(terms.add(a, terms.scale(-1, b))),
            Mul => Number(if let Some(c) = terms.literal(a) {
                terms.scale(c, b)
            } else {
                terms.scale(terms.literal(b)?, a)
            }),
            Eq => Predicate(terms.equal(a, b)),
            Ne => Predicate(terms.not(terms.equal(a, b))),
            Lt => Predicate(terms.less(a, b)),
            Le => Predicate(terms.le(a, b)),
            Gt => Predicate(terms.less(b, a)),
            Ge => Predicate(terms.le(b, a)),
            _ => return None,
        })
    }
}

impl Analysis<'_> {
    pub(super) fn unknown(&self, local: LocalId) -> Option<Value> {
        match self.types.get(*self.body.local_type(local)?)? {
            TypeKind::Bool => Some(Value::Predicate(self.terms.predicate())),
            TypeKind::Integer(kind) => Some(Value::Number(self.terms.integer(*kind))),
            _ => None,
        }
    }

    pub(super) fn read(&self, state: &mut State, local: LocalId) -> Option<Value> {
        if let Some(&value) = state.values.get(&local) {
            return Some(value);
        }
        let value = self.unknown(local)?;
        state.values.insert(local, value);
        Some(value)
    }

    pub(super) fn operand(&self, state: &mut State, operand: Operand) -> Option<Value> {
        match operand {
            Operand::Local(local) => self.read(state, local),
            Operand::Constant(id) => match *self.constants.get(id)? {
                Constant::Bool(b) => Some(Value::Predicate(Bool::literal(b))),
                Constant::Int { ty, bits } => {
                    let TypeKind::Integer(kind) = self.types.get(ty)? else {
                        return None;
                    };
                    Some(Value::Number(self.terms.constant(kind.decode_bits(bits))))
                }
                _ => None,
            },
        }
    }

    pub(super) fn write(
        &mut self,
        state: &mut State,
        local: LocalId,
        value: Option<Value>,
    ) -> Result<(), Failure> {
        state.forget(local);
        if matches!(self.purpose, Purpose::Ownership(_))
            && self.observations.scalars.contains(&local)
        {
            state.present.insert(local, Bool::TRUE);
        }
        if self.indices.contains(&local) {
            let index = match value {
                Some(Value::Number(n)) => {
                    self.decisions
                        .unique(self.session, &self.terms, state.reach, n)?
                }
                _ => None,
            };
            // Prepared places are keyed by their evaluated index temporary.
            // A reused temporary must agree at every definition.
            match index {
                Some(n) if self.result.indices.get(&local).is_none_or(|&old| old == n) => {
                    self.result.indices.insert(local, n);
                }
                _ => {
                    self.indices.remove(&local);
                    self.result.indices.remove(&local);
                }
            }
        }
        if let Some(v) = value.or_else(|| self.unknown(local)) {
            state.values.insert(local, v);
        }
        Ok(())
    }

    pub(super) fn operation(
        &mut self,
        state: &mut State,
        point: ProgramPoint,
        op: &OperationKind,
        cyclic: bool,
    ) -> Result<(), Failure> {
        use OperationKind::*;
        let place = |id| &self.body.places[id];
        if matches!(self.purpose, Purpose::Ownership(_)) {
            let mut places = Vec::new();
            visit_places(op, &mut |id| places.push(id));
            for id in places {
                let record = match *op {
                    Borrow { source, .. } if source == id => Some(RegionSite::Borrow(point)),
                    Move { source, .. }
                    | Drop {
                        target: source,
                        reason: crate::mir::CleanupReason::ExplicitDrop,
                    } if source == id => match place(id).projections.as_slice() {
                        [Projection::Index(index)]
                        | [Projection::Dereference, Projection::Index(index)] => {
                            Some(RegionSite::Take(point, *index))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                self.access(state, point, id, record, cyclic)?;
            }
        }
        let (destination, value) = match *op {
            Constant { value, destination } => {
                (destination, self.operand(state, Operand::Constant(value)))
            }
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let src = place(source);
                let mut value = None;
                if src.is_direct() {
                    // Decide coverage at the use, without splitting the
                    // resource state at every possible assignment.
                    self.check_presence(state, point, src.base)?;
                    value = self.read(state, src.base);
                    if matches!(op, Move { .. }) {
                        state.forget(src.base);
                    }
                } else if let Some(&Value::Split(at)) = state.values.get(&src.base) {
                    value = match src.projections.as_slice() {
                        [Projection::TupleField(0)] => Some(Value::Slice(RegionSite::Prefix(at))),
                        [Projection::TupleField(1)] => Some(Value::Slice(RegionSite::Suffix(at))),
                        _ => None,
                    };
                }
                (destination, value)
            }
            Store {
                incoming,
                destination,
            } => {
                let value = self.operand(state, incoming);
                if let Operand::Local(local) = incoming {
                    state.values.remove(&local);
                }
                return self.write(state, destination, value);
            }
            Unary {
                op,
                argument,
                destination,
            } => {
                let value = match (op, self.operand(state, argument)) {
                    (UnaryOp::Not, Some(Value::Predicate(b))) => {
                        Some(Value::Predicate(self.terms.not(b)))
                    }
                    (UnaryOp::Neg, Some(Value::Number(n))) => {
                        Some(Value::Number(self.terms.scale(-1, n)))
                    }
                    (UnaryOp::Plus, n) => n,
                    _ => None,
                };
                (destination, value)
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => {
                let value = self
                    .operand(state, left)
                    .zip(self.operand(state, right))
                    .and_then(|(a, b)| a.binary(&self.terms, op, b));
                (destination, value)
            }
            Convert {
                argument,
                target: NumericType::Integer(_),
                destination,
            } => (
                destination,
                self.operand(state, argument)
                    .filter(|v| matches!(v, Value::Number(_))),
            ),
            // Taking an exclusive reference starts a new version at this
            // point. Earlier evaluations and copies still denote the old value.
            Borrow {
                source,
                mode: RefMode::Exclusive,
                destination,
            } if matches!(
                place(source).projections.as_slice(),
                [] | [Projection::TupleField(_)]
            ) =>
            {
                let local = place(source).base;
                state.forget(local);
                self.read(state, local);
                (destination, None)
            }
            Borrow {
                source,
                destination,
                ..
            } if matches!(
                place(source).projections.last(),
                Some(Projection::Subslice { .. } | Projection::Dereference)
            ) && state.regions.contains_key(&RegionSite::Borrow(point)) =>
            {
                (destination, Some(Value::Slice(RegionSite::Borrow(point))))
            }
            Construct {
                kind: crate::mir::AggregateKind::Array { .. },
                ref fields,
                destination,
            } if matches!(self.purpose, Purpose::Ownership(_)) => {
                (destination, Some(Value::ArrayLength(fields.len() as u64)))
            }
            Construct { destination, .. }
            | Borrow { destination, .. }
            | Convert { destination, .. } => (destination, None),
            StorageLive(local) | StorageDead(local) => {
                state.forget(local);
                if matches!(op, StorageLive(_))
                    && self.body.locals[local].role == LocalRole::Parameter
                {
                    self.read(state, local);
                }
                return Ok(());
            }
            Drop { target, .. } => {
                if place(target).is_direct() {
                    state.forget(place(target).base);
                }
                return Ok(());
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = self.cleanups.get(set) {
                    for &root in &cleanup.roots {
                        state.forget(place(root).base);
                    }
                }
                return Ok(());
            }
            ProofStart { .. } | ProofAssert { .. } | CheckPlace(_) => return Ok(()),
        };
        let dest = place(destination);
        // A write through another view can fill an old vacancy. Keep
        // the index snapshot for separation, but stop refuting presence.
        if !dest.is_direct() {
            state.unrepaired.clear();
        }
        // A replacement of either descriptor invalidates the original pair.
        if matches!(dest.projections.as_slice(), [Projection::TupleField(_)]) {
            state.values.remove(&dest.base);
        }
        if dest.is_direct() {
            if matches!(
                op,
                Binary {
                    op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                    ..
                } | Unary {
                    op: UnaryOp::Neg,
                    ..
                } | Convert { .. }
            ) {
                if let (Some(Value::Number(n)), Some(TypeKind::Integer(ty))) =
                    (&value, self.types.get(self.body.locals[dest.base].ty))
                {
                    let fits = self.terms.fits(*n, *ty);
                    // Abort summaries distinguish blocks. A second possible
                    // overflow in the same block cannot change its summary.
                    if matches!(self.purpose, Purpose::Ownership(_))
                        && self.may_abort_in != Some(point.block)
                    {
                        if self.possible(self.terms.and(state.reach, self.terms.not(fits)))? {
                            self.may_abort_in = Some(point.block);
                        } else {
                            self.result.safe_arithmetic.insert(point);
                        }
                    }
                    // Arithmetic failure aborts before the next operation.
                    state.reach = self.terms.and(state.reach, fits);
                }
            }
            self.write(state, dest.base, value)?;
        }
        Ok(())
    }
}
