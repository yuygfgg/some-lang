//! Prove that checked integer additions and subtractions fit their result type.

use std::collections::{BTreeMap, BTreeSet};

use crate::ids::{BlockId, LocalId, ProgramPoint};
use crate::mir::{
    successors, BinaryOp, CleanupSetTable, Constant, ConstantPool, Operand, OperationKind,
    TerminatorKind, TypedBody,
};
use crate::types::{IntType, IntTypeExt, TypeInterner, TypeKind};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Range {
    min: i128,
    max: i128,
}

impl Range {
    fn full(ty: IntType) -> Self {
        let width = ty.width() - u32::from(ty.is_signed());
        let upper = 1i128 << width;
        Self {
            min: if ty.is_signed() { -upper } else { 0 },
            max: upper - 1,
        }
    }
}

type Ranges = BTreeMap<LocalId, Range>;

struct Inputs<'a> {
    body: &'a TypedBody,
    types: &'a TypeInterner,
    constants: &'a ConstantPool,
    cleanups: &'a CleanupSetTable,
    aliased: BTreeSet<LocalId>,
}

impl Inputs<'_> {
    fn domain(&self, local: LocalId) -> Option<Range> {
        let TypeKind::Integer(ty) = self.types.get(*self.body.local_type(local)?)? else {
            return None;
        };
        Some(Range::full(*ty))
    }

    fn operand(&self, ranges: &Ranges, operand: Operand) -> Option<Range> {
        match operand {
            Operand::Local(local) => ranges.get(&local).copied().or_else(|| self.domain(local)),
            Operand::Constant(id) => {
                let Constant::Int { ty, bits } = *self.constants.get(id)? else {
                    return None;
                };
                let TypeKind::Integer(kind) = self.types.get(ty)? else {
                    return None;
                };
                let n = kind.decode_bits(bits);
                Some(Range { min: n, max: n })
            }
        }
    }
}

// A comparison constrains the tested copy and its source only as long as
// that local has the same definition. Versions are scoped to one basic block.
#[derive(Clone, Copy)]
struct Compared {
    range: Range,
    source: Option<(LocalId, usize)>,
}

#[derive(Default)]
struct BlockState {
    ranges: Ranges,
    versions: BTreeMap<LocalId, usize>,
    copies: BTreeMap<LocalId, (LocalId, usize)>,
    conditions: BTreeMap<LocalId, (BinaryOp, Compared, Compared)>,
}

impl BlockState {
    fn source(&self, local: LocalId) -> (LocalId, usize) {
        self.copies
            .get(&local)
            .copied()
            .unwrap_or_else(|| (local, self.version(local)))
    }

    fn version(&self, local: LocalId) -> usize {
        self.versions.get(&local).copied().unwrap_or(0)
    }

    fn forget(&mut self, local: LocalId) {
        *self.versions.entry(local).or_default() += 1;
        self.copies.remove(&local);
        self.conditions.remove(&local);
        self.ranges.remove(&local);
    }

    fn compared(&self, inputs: &Inputs<'_>, operand: Operand) -> Option<Compared> {
        let range = inputs.operand(&self.ranges, operand)?;
        let source = match operand {
            Operand::Local(l) => Some(self.source(l)),
            _ => None,
        };
        Some(Compared { range, source })
    }

    fn operation(
        &mut self,
        inputs: &Inputs<'_>,
        op: &OperationKind,
        point: ProgramPoint,
        safe: &mut BTreeSet<ProgramPoint>,
    ) {
        use OperationKind::*;
        let place = |p| inputs.body.place(p).expect("verified place");
        let mut copy = None;
        let mut condition = None;
        let (destination, range) = match *op {
            Constant { value, destination } => (
                place(destination).base,
                inputs.operand(&self.ranges, Operand::Constant(value)),
            ),
            Copy {
                source,
                destination,
            }
            | Move {
                source,
                destination,
            } => {
                let src = place(source);
                let range = src
                    .is_direct()
                    .then(|| inputs.operand(&self.ranges, Operand::Local(src.base)))
                    .flatten();
                if src.is_direct() {
                    copy = Some(self.source(src.base));
                    condition = self.conditions.get(&src.base).copied();
                }
                if matches!(op, Move { .. }) {
                    self.forget(src.base);
                }
                (place(destination).base, range)
            }
            Store {
                destination,
                incoming,
            } => {
                let range = inputs.operand(&self.ranges, incoming);
                if let Operand::Local(local) = incoming {
                    condition = self.conditions.get(&local).copied();
                    self.forget(local);
                }
                (destination, range)
            }
            Binary {
                op,
                left,
                right,
                destination,
            } => {
                let destination = place(destination).base;
                let mut result = None;
                if let (Some(a), Some(b)) =
                    (self.compared(inputs, left), self.compared(inputs, right))
                {
                    let (x, y) = (a.range, b.range);
                    result = match op {
                        BinaryOp::Add => Some(Range {
                            min: x.min + y.min,
                            max: x.max + y.max,
                        }),
                        BinaryOp::Sub => Some(Range {
                            min: x.min - y.max,
                            max: x.max - y.min,
                        }),
                        BinaryOp::Le | BinaryOp::Lt | BinaryOp::Ge | BinaryOp::Gt => {
                            condition = Some((op, a, b));
                            None
                        }
                        _ => None,
                    };
                }
                if !result
                    .zip(inputs.domain(destination))
                    .is_some_and(|(r, t)| r.min >= t.min && r.max <= t.max)
                {
                    result = None;
                    safe.remove(&point);
                }
                (destination, result)
            }
            Drop { target, .. } => {
                self.forget(place(target).base);
                return;
            }
            StorageDead(local) | StorageLive(local) | ResolvePlace { handle: local, .. } => {
                self.forget(local);
                return;
            }
            Cleanup { set, .. } => {
                if let Some(cleanup) = inputs.cleanups.get(set) {
                    for root in &cleanup.roots {
                        self.forget(place(*root).base);
                    }
                } else {
                    *self = BlockState::default();
                }
                return;
            }
            CheckPlace(_) => return,
            Construct { destination, .. }
            | Borrow { destination, .. }
            | Convert { destination, .. }
            | Unary { destination, .. } => (place(destination).base, None),
        };
        self.forget(destination);
        if inputs.aliased.contains(&destination) {
            return;
        }
        if let Some(c) = condition {
            self.conditions.insert(destination, c);
        }
        if let Some(c) = copy {
            self.copies.insert(destination, c);
        }
        if let Some(r) = range.filter(|r| {
            Some(*r) != inputs.domain(destination) && inputs.domain(destination).is_some()
        }) {
            self.ranges.insert(destination, r);
        }
    }

    fn branch(&self, inputs: &Inputs<'_>, condition: Operand, taken: bool) -> Option<Ranges> {
        let mut ranges = self.ranges.clone();
        let Operand::Local(local) = condition else {
            return Some(ranges);
        };
        let Some(&(op, mut a, mut b)) = self.conditions.get(&local) else {
            return Some(ranges);
        };
        // Normalize the edge predicate to a < b or a <= b.
        if matches!(op, BinaryOp::Gt | BinaryOp::Ge) == taken {
            std::mem::swap(&mut a, &mut b);
        }
        let strict = i128::from(matches!(op, BinaryOp::Lt | BinaryOp::Gt) == taken);
        a.range.max = a.range.max.min(b.range.max - strict);
        b.range.min = b.range.min.max(a.range.min + strict);
        for value in [a, b] {
            if value.range.min > value.range.max {
                return None;
            }
            if let Some((local, version)) = value.source {
                if self.version(local) == version && !inputs.aliased.contains(&local) {
                    ranges.insert(local, value.range);
                }
            }
        }
        Some(ranges)
    }
}

/// Edges that return to an active DFS ancestor close a cycle. Widen only on
/// those edges so a forward path preserves the range established by its guard.
fn back_edges(body: &TypedBody) -> BTreeSet<(BlockId, BlockId)> {
    let mut seen = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut back = BTreeSet::new();
    let mut work = vec![(body.entry, false)];
    while let Some((block, finished)) = work.pop() {
        if finished {
            active.remove(&block);
        } else if seen.insert(block) {
            active.insert(block);
            work.push((block, true));
            for next in successors(&body.block(block).expect("verified block").terminator.kind) {
                if active.contains(&next) {
                    back.insert((block, next));
                } else {
                    work.push((next, false));
                }
            }
        }
    }
    back
}

pub(super) fn prove(
    body: &TypedBody,
    types: &TypeInterner,
    constants: &ConstantPool,
    cleanups: &CleanupSetTable,
) -> BTreeSet<ProgramPoint> {
    let mut safe = BTreeSet::new();
    let mut aliased = BTreeSet::new();
    for (id, block) in body.iter_blocks() {
        for (index, op) in block.operations.iter().enumerate() {
            match op.kind {
                OperationKind::Binary {
                    op: BinaryOp::Add | BinaryOp::Sub,
                    ..
                } => {
                    safe.insert(ProgramPoint::new(id, index as u32));
                }
                OperationKind::Borrow { source, .. }
                | OperationKind::ResolvePlace { source, .. } => {
                    aliased.insert(body.place(source).expect("verified place").base);
                }
                _ => {}
            }
        }
    }
    if safe.is_empty() {
        return safe;
    }
    let back = back_edges(body);
    let inputs = Inputs {
        body,
        types,
        constants,
        cleanups,
        aliased,
    };
    let mut entries = BTreeMap::from([(body.entry, Ranges::new())]);
    let mut work = BTreeSet::from([body.entry]);
    let mut budget = 65536_usize;
    while let Some(id) = work.pop_first() {
        if safe.is_empty() {
            break;
        }
        let block = body.block(id).expect("verified block");
        let mut state = BlockState {
            ranges: entries[&id].clone(),
            ..Default::default()
        };
        let Some(left) = budget.checked_sub(block.operations.len() + state.ranges.len() + 1) else {
            return BTreeSet::new();
        };
        budget = left;
        for (index, op) in block.operations.iter().enumerate() {
            state.operation(
                &inputs,
                &op.kind,
                ProgramPoint::new(id, index as u32),
                &mut safe,
            );
        }
        let term = &block.terminator.kind;
        if let TerminatorKind::Call { destination, .. } = term {
            state.forget(body.place(*destination).expect("verified place").base);
        }
        for next in successors(term) {
            let edge = match term {
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                } if then_block != else_block => {
                    state.branch(&inputs, *condition, next == *then_block)
                }
                _ => Some(state.ranges.clone()),
            };
            let Some(edge) = edge else { continue };
            let Some(old) = entries.get_mut(&next) else {
                entries.insert(next, edge);
                work.insert(next);
                continue;
            };
            // Widen moving endpoints to their type limits. A loop header can
            // converge without enumerating every possible counter value.
            let mut changed = false;
            let widen = back.contains(&(id, next));
            old.retain(|local, r| {
                let Some(n) = edge.get(local) else {
                    changed = true;
                    return false;
                };
                let full = inputs.domain(*local).expect("integer range");
                if n.min < r.min {
                    r.min = if widen { full.min } else { n.min };
                    changed = true;
                }
                if n.max > r.max {
                    r.max = if widen { full.max } else { n.max };
                    changed = true;
                }
                *r != full
            });
            if changed {
                work.insert(next);
            }
        }
    }
    safe
}
