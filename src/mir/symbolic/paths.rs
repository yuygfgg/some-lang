//! Record only branch outcomes that exclude a later control-flow edge.

use super::*;

const MAX_HISTORY: usize = 4;
type Outcome = (BlockId, bool);
pub(crate) type GuardMask = u16;

/// Reserve a bit for an individual outcome only when a proof needs it.
/// Proving an exclusion for one arm does not require tracking the other.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Edge {
    record: GuardMask,
    /// Each mask is a sufficient conjunction. The empty mask rules out
    /// this edge independently of any earlier choice.
    excludes: Vec<GuardMask>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Paths {
    branches: BTreeMap<BlockId, [Edge; 2]>,
    entries: BTreeSet<BlockId>,
    bits: u32,
}

impl Paths {
    pub(super) fn set_entries(&mut self, entry: BlockId, headers: BTreeSet<BlockId>) {
        if self.bits > 0 {
            self.entries = headers;
            self.entries.insert(entry);
        }
    }

    fn exclude(&mut self, (block, taken): Outcome, required: &[Outcome]) {
        let missing = required
            .iter()
            .filter(|&&(id, arm)| self.record(id, arm) == 0)
            .count() as u32;
        if self.bits + missing > GuardMask::BITS {
            return;
        }
        let mut mask = 0;
        for &(id, arm) in required {
            let flag = &mut self.branches.entry(id).or_default()[arm as usize].record;
            if *flag == 0 {
                *flag = 1 << self.bits;
                self.bits += 1;
            }
            mask |= *flag;
        }
        self.branches.entry(block).or_default()[taken as usize]
            .excludes
            .push(mask);
    }

    /// Outcomes can still distinguish obligations after their last test.
    /// Forget them only at an activation or loop entry. In particular, a
    /// conditional borrow must keep the presence of its lender until release.
    pub(crate) fn resets(&self, block: BlockId) -> bool {
        self.entries.contains(&block)
    }

    /// Apply one edge of the finite branch automaton. Only branch terminators
    /// record outcomes. Other edges can still forget a previous outcome.
    pub(crate) fn successor(
        &self,
        block: BlockId,
        taken: Option<bool>,
        target: BlockId,
        mut guards: GuardMask,
    ) -> Option<GuardMask> {
        if let Some(taken) = taken {
            if !self.allows(block, taken, guards) {
                return None;
            }
            guards |= self.record(block, taken);
        }
        Some(if self.resets(target) { 0 } else { guards })
    }

    pub(crate) fn allows(&self, block: BlockId, taken: bool, guards: GuardMask) -> bool {
        self.branches.get(&block).is_none_or(|pair| {
            pair[taken as usize]
                .excludes
                .iter()
                .all(|&mask| guards & mask != mask)
        })
    }

    pub(crate) fn record(&self, block: BlockId, taken: bool) -> GuardMask {
        self.branches
            .get(&block)
            .map_or(0, |pair| pair[taken as usize].record)
    }
}

pub(super) struct Branch {
    edges: [Bool; 2],
    inputs: BTreeSet<String>,
    joined: Vec<BlockId>,
}

impl Proof<'_> {
    pub(super) fn branch(
        &mut self,
        state: &mut State,
        block: BlockId,
        condition: Operand,
    ) -> [Bool; 2] {
        let test = match self.operand(state, condition) {
            Some(Value::Predicate(b)) => b,
            _ => Bool::fresh_const("test"),
        };
        let edges = [
            Bool::and(&[&state.reach, &test.not()]),
            Bool::and(&[&state.reach, &test]),
        ];
        if matches!(self.purpose, Purpose::Indices) {
            return edges;
        }
        // A fresh Boolean independent of the incoming path can go either
        // way. Keep its outcomes for comparisons with subsequent tests.
        if !test.is_const()
            || test.as_bool().is_some()
            || inputs(&state.reach).contains(&test.decl().name())
        {
            for (i, edge) in edges.iter().enumerate() {
                if self
                    .branch_queries
                    .check(self.solver, std::slice::from_ref(edge))
                    == SatResult::Unsat
                {
                    self.result.paths.exclude((block, i != 0), &[]);
                    return edges;
                }
            }
        }
        self.branches.insert(
            block,
            Branch {
                edges: edges.clone(),
                inputs: inputs(&test),
                joined: state
                    .outcomes
                    .iter()
                    .rev()
                    .filter_map(|(&id, &outcomes)| {
                        (outcomes == 3 && self.branches.contains_key(&id)).then_some(id)
                    })
                    .collect(),
            },
        );
        edges
    }

    /// Reserve bits only after proving an exclusion. Missing or forgotten
    /// bits can never supply evidence for an exclusion.
    fn check_history(&mut self, block: BlockId, history: &[Outcome]) {
        let paths = &mut self.result.paths;
        let guards = history
            .iter()
            .fold(0, |bits, &(id, taken)| bits | paths.record(id, taken));
        if history
            .iter()
            .any(|&(id, taken)| !paths.allows(id, taken, guards))
        {
            return;
        }
        for taken in [false, true] {
            if !paths.allows(block, taken, guards) {
                continue;
            }
            let mut assumptions = vec![self.branches[&block].edges[taken as usize].clone()];
            for &(id, arm) in history {
                assumptions.push(self.branches[&id].edges[arm as usize].clone());
            }
            if self.branch_queries.check(self.solver, &assumptions) != SatResult::Unsat {
                continue;
            }
            // The unsatisfiable core can omit unrelated branches, including
            // short-circuit tests. Keep the whole proof if the solver cannot
            // identify its assumptions.
            let mut required = history.to_vec();
            if history.len() > 1 {
                let core = self.solver.get_unsat_core();
                if !core.is_empty() && core.iter().all(|term| assumptions.contains(term)) {
                    if !core.contains(&assumptions[0]) {
                        continue;
                    }
                    required.retain(|&(id, arm)| {
                        core.contains(&self.branches[&id].edges[arm as usize])
                    });
                }
            }
            paths.exclude((block, taken), &required);
        }
    }

    /// Follow shared operands transitively. Two comparisons can be
    /// related through a third, as in a < b, b < c and c < d.
    fn related_sources(&self, branch: &Branch) -> Vec<BlockId> {
        let mut inputs = branch.inputs.clone();
        let mut related = Vec::new();
        while related.len() < MAX_HISTORY {
            let Some(&source) = branch.joined.iter().find(|&id| {
                !related.contains(id) && !self.branches[id].inputs.is_disjoint(&inputs)
            }) else {
                break;
            };
            inputs.extend(self.branches[&source].inputs.iter().cloned());
            related.push(source);
        }
        related
    }

    /// Prefer short proofs. Spend the remaining budget on combinations
    /// such as i != 0, i != 1 and i <= 1 for an unsigned index.
    pub(super) fn relate_branches(&mut self, order: &[BlockId]) {
        for &block in order {
            let Some(branch) = self.branches.get(&block) else {
                continue;
            };
            for source in branch.joined.clone() {
                if self.branch_queries.0 == 0 {
                    return;
                }
                if !self.branches[&block]
                    .inputs
                    .is_disjoint(&self.branches[&source].inputs)
                {
                    for taken in [false, true] {
                        self.check_history(block, &[(source, taken)]);
                    }
                }
            }
        }

        for &block in order {
            let Some(branch) = self.branches.get(&block) else {
                continue;
            };
            if branch.joined.len() < 2 || self.branch_queries.0 == 0 {
                continue;
            }
            let related = self.related_sources(branch);
            if related.len() < 2 {
                continue;
            }
            // Check all assignments to the selected branches. A path that
            // skipped one of them lacks its bit and cannot match the mask.
            for bits in 0..1 << related.len() {
                if self.branch_queries.0 == 0 {
                    return;
                }
                let history: Vec<_> = related
                    .iter()
                    .enumerate()
                    .map(|(index, &id)| (id, bits & (1 << index) != 0))
                    .collect();
                self.check_history(block, &history);
            }
        }
    }
}
