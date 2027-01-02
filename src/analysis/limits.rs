//! Analysis limits and structured incompleteness errors.
//!
//! Limits are value-owned; there is no global mutable configuration. Tests and
//! callers can construct small limits directly with [`AnalysisLimits::new`] or
//! use [`AnalysisLimits::small_for_tests`].

use std::fmt;

use crate::ids::{BodyId, ProgramPoint};

/// Default bound on inline-array expansion during preparation.
///
/// Preparation materializes one prepared child per inline element. Without a
/// bound a large literal such as `[u8; 100000]` expands thousands of slots and
/// facts before analysis starts. The driver reports an exceeded preparation
/// budget as a structured resource-limit incomplete result (exit 2).
pub const DEFAULT_MAX_INLINE_ARRAY_ELEMENTS: usize = 4096;

/// The resource whose limit was exceeded.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum LimitKind {
    /// Stored abstract facts.
    Facts,
    /// Partition entries in one abstract state.
    PartitionEntries,
    /// Cumulative number of input facts processed at program points.
    FactVisits,
    /// Solver work items.
    WorkItems,
    /// Interned interprocedural contexts.
    Contexts,
    /// Registered interprocedural waiters.
    Waiters,
}

impl fmt::Display for LimitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LimitKind::Facts => f.write_str("facts"),
            LimitKind::FactVisits => f.write_str("fact visits"),
            LimitKind::PartitionEntries => f.write_str("partition entries"),
            LimitKind::WorkItems => f.write_str("work items"),
            LimitKind::Contexts => f.write_str("contexts"),
            LimitKind::Waiters => f.write_str("waiters"),
        }
    }
}

/// Observed and allowed counts for one exceeded limit.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LimitCounts {
    /// The observed count.
    pub observed: usize,
    /// The configured maximum.
    pub limit: usize,
}

impl LimitCounts {
    /// Construct a count pair.
    pub const fn new(observed: usize, limit: usize) -> Self {
        Self { observed, limit }
    }
}

impl fmt::Display for LimitCounts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.observed, self.limit)
    }
}

/// Structured error describing an incomplete analysis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalysisIncomplete {
    /// Which limit was exceeded.
    pub kind: LimitKind,
    /// The observed and allowed counts.
    pub counts: LimitCounts,
    /// The body being analyzed, when known.
    pub body: Option<BodyId>,
    /// The program point being analyzed, when known.
    pub point: Option<ProgramPoint>,
}

impl AnalysisIncomplete {
    /// Construct a structured incompleteness error.
    pub const fn new(
        kind: LimitKind,
        counts: LimitCounts,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Self {
        Self {
            kind,
            counts,
            body,
            point,
        }
    }
}

impl fmt::Display for AnalysisIncomplete {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "analysis incomplete: {} limit {}",
            self.kind, self.counts
        )?;
        if let Some(body) = self.body {
            write!(f, " in {body}")?;
        }
        if let Some(point) = self.point {
            write!(f, " at block {} operation {}", point.block, point.operation)?;
        }
        Ok(())
    }
}

impl std::error::Error for AnalysisIncomplete {}

/// Limits on retained state and, when requested, cumulative work.
/// Use `usize::MAX` to leave a count unrestricted.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct AnalysisLimits {
    /// Maximum stored abstract facts.
    pub max_facts: usize,
    /// Maximum cumulative number of input facts processed by transfers.
    pub max_fact_visits: usize,
    /// Maximum partition entries in one abstract state.
    pub max_partition_entries: usize,
    /// Maximum solver work items.
    pub max_work_items: usize,
    /// Maximum interned interprocedural contexts.
    pub max_contexts: usize,
    /// Maximum registered interprocedural waiters.
    pub max_waiters: usize,
}

impl AnalysisLimits {
    /// Construct explicit limits.
    pub const fn new(
        max_facts: usize,
        max_partition_entries: usize,
        max_work_items: usize,
    ) -> Self {
        Self {
            max_facts,
            max_partition_entries,
            max_work_items,
            max_fact_visits: usize::MAX,
            max_contexts: 1_000_000,
            max_waiters: 1_000_000,
        }
    }

    /// A deliberately small budget for tests and fixtures.
    pub const fn small_for_tests() -> Self {
        Self::new(16, 4, 32)
    }

    /// Return a copy with a different context budget.
    pub const fn with_max_contexts(mut self, max_contexts: usize) -> Self {
        self.max_contexts = max_contexts;
        self
    }

    /// Return a copy with a different waiter budget.
    pub const fn with_max_waiters(mut self, max_waiters: usize) -> Self {
        self.max_waiters = max_waiters;
        self
    }

    /// Check one observed count against its limit.
    pub fn check(
        &self,
        kind: LimitKind,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        let limit = match kind {
            LimitKind::Facts => self.max_facts,
            LimitKind::FactVisits => self.max_fact_visits,
            LimitKind::PartitionEntries => self.max_partition_entries,
            LimitKind::WorkItems => self.max_work_items,
            LimitKind::Contexts => self.max_contexts,
            LimitKind::Waiters => self.max_waiters,
        };
        if observed > limit {
            Err(AnalysisIncomplete::new(
                kind,
                LimitCounts::new(observed, limit),
                body,
                point,
            ))
        } else {
            Ok(())
        }
    }

    /// Check the fact budget.
    pub fn check_facts(
        &self,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        self.check(LimitKind::Facts, observed, body, point)
    }

    /// Check the partition-entry budget.
    pub fn check_partition_entries(
        &self,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        self.check(LimitKind::PartitionEntries, observed, body, point)
    }

    /// Check the work-item budget.
    pub fn check_work_items(
        &self,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        self.check(LimitKind::WorkItems, observed, body, point)
    }

    /// Check the context budget.
    pub fn check_contexts(
        &self,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        self.check(LimitKind::Contexts, observed, body, point)
    }

    /// Check the waiter budget.
    pub fn check_waiters(
        &self,
        observed: usize,
        body: Option<BodyId>,
        point: Option<ProgramPoint>,
    ) -> Result<(), AnalysisIncomplete> {
        self.check(LimitKind::Waiters, observed, body, point)
    }
}

impl Default for AnalysisLimits {
    fn default() -> Self {
        // A fixed point can require many visits to the same small state.
        // Limit storage by default, never the order or number of visits.
        Self::new(192_000_000, 1_000_000, usize::MAX)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_analysis_limits_storage_but_allows_work_to_converge() {
        let limits = AnalysisLimits::default();
        for kind in [LimitKind::WorkItems, LimitKind::FactVisits] {
            limits.check(kind, usize::MAX, None, None).unwrap();
        }
        for (kind, limit) in [
            (LimitKind::Facts, 192_000_000),
            (LimitKind::PartitionEntries, 1_000_000),
            (LimitKind::Contexts, 1_000_000),
            (LimitKind::Waiters, 1_000_000),
        ] {
            limits.check(kind, limit, None, None).unwrap();
            let error = limits.check(kind, limit + 1, None, None).unwrap_err();
            assert_eq!(error.kind, kind);
            assert_eq!(error.counts, LimitCounts::new(limit + 1, limit));
        }
    }

    #[test]
    fn limits_are_value_owned_and_check_exact_boundaries() {
        let limits = AnalysisLimits::new(4, 2, 8);
        assert!(limits.check_facts(4, None, None).is_ok());
        let error = limits
            .check_facts(
                5,
                Some(BodyId::from_u32(3)),
                Some(ProgramPoint::new(crate::ids::BlockId::from_u32(1), 2)),
            )
            .unwrap_err();
        assert_eq!(error.kind, LimitKind::Facts);
        assert_eq!(error.counts, LimitCounts::new(5, 4));
        assert!(AnalysisLimits::small_for_tests().max_facts < AnalysisLimits::default().max_facts);
    }
}
