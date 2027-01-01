//! Model scalar definitions, checked arithmetic and constant index queries.

use super::*;

/// Use mathematical integers for checked operations. An overflow or a failed
/// conversion has no continuing execution. Unsupported expressions get fresh
/// values, including projected loads and call results.
#[derive(Clone, PartialEq, Eq)]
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
    pub(super) fn select(&self, choice: &Bool, other: &Self) -> Option<Self> {
        if self == other {
            return Some(self.clone());
        }
        match (self, other) {
            (Self::Number(a), Self::Number(b)) => Some(Self::Number(choice.ite(a, b))),
            (Self::Predicate(a), Self::Predicate(b)) => Some(Self::Predicate(choice.ite(a, b))),
            _ => None,
        }
    }

    fn binary(self, op: BinaryOp, rhs: Self) -> Option<Self> {
        use BinaryOp::*;
        use Value::*;
        let (a, b) = match (self, rhs) {
            (Number(a), Number(b)) => (a, b),
            (Predicate(a), Predicate(b)) => {
                return Some(Predicate(match op {
                    Eq => a.iff(b),
                    Ne => a.xor(b),
                    _ => return None,
                }))
            }
            _ => return None,
        };
        Some(match op {
            Add => Number(a + b),
            Sub => Number(a - b),
            Mul if a.as_i128().is_some() || b.as_i128().is_some() => Number(a * b),
            Eq => Predicate(a.eq(b)),
            Ne => Predicate(a.ne(b)),
            Lt => Predicate(a.lt(b)),
            Le => Predicate(a.le(b)),
            Gt => Predicate(a.gt(b)),
            Ge => Predicate(a.ge(b)),
            _ => return None,
        })
    }
}

impl Proof<'_> {
    pub(super) fn unknown(&self, local: LocalId) -> Option<Value> {
        match self.types.get(*self.body.local_type(local)?)? {
            TypeKind::Bool => Some(Value::Predicate(Bool::fresh_const("b"))),
            TypeKind::Integer(kind) => {
                let value = Int::fresh_const("i");
                self.solver.assert(in_range(&value, *kind));
                Some(Value::Number(value))
            }
            _ => None,
        }
    }

    pub(super) fn read(&self, state: &mut State, local: LocalId) -> Option<Value> {
        if self.aliased.contains(&local) {
            return self.unknown(local);
        }
        if let Some(value) = state.values.get(&local) {
            return Some(value.clone());
        }
        let value = self.unknown(local)?;
        state.values.insert(local, value.clone());
        Some(value)
    }

    pub(super) fn operand(&self, state: &mut State, operand: Operand) -> Option<Value> {
        match operand {
            Operand::Local(local) => self.read(state, local),
            Operand::Constant(id) => match *self.constants.get(id)? {
                Constant::Bool(b) => Some(Value::Predicate(Bool::from_bool(b))),
                Constant::Int { ty, bits } => {
                    let TypeKind::Integer(kind) = self.types.get(ty)? else {
                        return None;
                    };
                    Some(Value::Number(Int::from_i128(kind.decode_bits(bits))))
                }
                _ => None,
            },
        }
    }

    fn unique(&mut self, reach: &Bool, value: &Int) -> Option<u64> {
        if let Some(n) = value.as_u64() {
            return Some(n);
        }
        // An unconstrained integer input still has its entire type domain.
        if value.is_const() && !inputs(reach).contains(&value.decl().name()) {
            return None;
        }
        if self.check(std::slice::from_ref(reach)) != SatResult::Sat {
            return None;
        }
        // A model only suggests a candidate. Prove that no other value fits.
        let n = self.solver.get_model()?.eval(value, true)?.as_u64()?;
        (self.check(&[reach.clone(), value.ne(n)]) == SatResult::Unsat).then_some(n)
    }

    pub(super) fn write(&mut self, state: &mut State, local: LocalId, value: Option<Value>) {
        state.forget(local);
        if self.aliased.contains(&local) {
            return;
        }
        if self.indices.contains(&local) {
            let index = match &value {
                Some(Value::Number(n)) => self.unique(&state.reach, n),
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
        if let Some(v) = value {
            state.values.insert(local, v);
        }
    }

    pub(super) fn operation(
        &mut self,
        state: &mut State,
        point: ProgramPoint,
        op: &OperationKind,
        cyclic: bool,
    ) {
        use OperationKind::*;
        let place = |id| &self.body.places[id];
        if matches!(self.purpose, Purpose::Ownership(_)) {
            visit_places(op, &mut |id| {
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
                self.access(state, point, id, record, cyclic);
            });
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
                self.write(state, destination, value);
                return;
            }
            Unary {
                op,
                argument,
                destination,
            } => {
                let value = match (op, self.operand(state, argument)) {
                    (UnaryOp::Not, Some(Value::Predicate(b))) => Some(Value::Predicate(b.not())),
                    (UnaryOp::Neg, Some(Value::Number(n))) => Some(Value::Number(n.unary_minus())),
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
                    .and_then(|(a, b)| a.binary(op, b));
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
                return;
            }
            Drop { target, .. } => {
                if place(target).is_direct() {
                    state.forget(place(target).base);
                }
                return;
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = self.cleanups.get(set) {
                    for &root in &cleanup.roots {
                        state.forget(place(root).base);
                    }
                }
                return;
            }
            ProofStart { .. } | ProofAssert { .. } | CheckPlace(_) => return,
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
                    let fits = in_range(n, *ty);
                    if matches!(self.purpose, Purpose::Ownership(_))
                        && self.check(&[state.reach.clone(), fits.not()]) == SatResult::Unsat
                    {
                        self.result.safe_arithmetic.insert(point);
                    }
                    // Arithmetic failure aborts before the next operation.
                    state.reach = Bool::and(&[&state.reach, &fits]);
                }
            }
            self.write(state, dest.base, value);
        }
    }
}
fn in_range(n: &Int, kind: crate::types::IntType) -> Bool {
    let bound = 1_i128 << (kind.width() - u32::from(kind.is_signed()));
    let min = if kind.is_signed() { -bound } else { 0 };
    Bool::and(&[n.ge(Int::from_i128(min)), n.lt(Int::from_i128(bound))])
}
