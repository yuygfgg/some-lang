//! Loan facts are sorted by kind and then by loan. Start at the first
//! possible match and stop when either part of the key changes.

use super::{MayFact, MaySet};
use crate::analysis::facts::DependencyTarget;
use crate::ids::{LoanRoleId, SlotId, StorageRoleId};

impl MaySet {
    pub(in crate::analysis) fn live_loans(&self) -> impl Iterator<Item = LoanRoleId> + '_ {
        self.range(MayFact::LiveLoan(LoanRoleId::from_u32(0))..)
            .map_while(|fact| match *fact {
                MayFact::LiveLoan(id) => Some(id),
                _ => None,
            })
    }

    pub(in crate::analysis) fn targets(
        &self,
        loan: LoanRoleId,
    ) -> impl Iterator<Item = SlotId> + '_ {
        self.range(MayFact::Targets(loan, SlotId::from_u32(0))..)
            .map_while(move |fact| match *fact {
                MayFact::Targets(id, slot) if id == loan => Some(slot),
                _ => None,
            })
    }

    pub(in crate::analysis) fn suspensions(
        &self,
        loan: LoanRoleId,
    ) -> impl Iterator<Item = SlotId> + '_ {
        self.range(MayFact::Suspends(loan, SlotId::from_u32(0))..)
            .map_while(move |fact| match *fact {
                MayFact::Suspends(id, slot) if id == loan => Some(slot),
                _ => None,
            })
    }

    pub(in crate::analysis) fn holders(
        &self,
        loan: LoanRoleId,
    ) -> impl Iterator<Item = SlotId> + '_ {
        self.range(MayFact::held_by(loan, SlotId::from_u32(0))..)
            .map_while(move |fact| match *fact {
                MayFact::HeldBy(id, slot, _) if id == loan => Some(slot),
                _ => None,
            })
    }

    pub(in crate::analysis) fn addresses(
        &self,
        loan: LoanRoleId,
    ) -> impl Iterator<Item = StorageRoleId> + '_ {
        self.range(MayFact::NeedsAddress(loan, StorageRoleId::from_u32(0))..)
            .map_while(move |fact| match *fact {
                MayFact::NeedsAddress(id, storage) if id == loan => Some(storage),
                _ => None,
            })
    }

    pub(in crate::analysis) fn holds_yielded_loan(&self, holder: SlotId) -> bool {
        self.iter().any(|fact| {
            matches!(fact, MayFact::Depends(_, DependencyTarget::Loan(marker))
            if self.holders(*marker).any(|slot| slot == holder))
        })
    }

    /// A resume marker can have several possible frame owners after a join.
    pub(in crate::analysis) fn yielding_frames(
        &self,
        marker: LoanRoleId,
    ) -> impl Iterator<Item = SlotId> + '_ {
        self.iter().filter_map(move |fact| match *fact {
            MayFact::Depends(frame, DependencyTarget::Loan(id)) if id == marker => Some(frame),
            _ => None,
        })
    }

    pub(in crate::analysis) fn has_parents(&self) -> bool {
        let zero = LoanRoleId::from_u32(0);
        matches!(
            self.range(MayFact::Parent(zero, zero)..).next(),
            Some(MayFact::Parent(..))
        )
    }

    pub(in crate::analysis) fn parents(
        &self,
        loan: LoanRoleId,
    ) -> impl Iterator<Item = LoanRoleId> + '_ {
        self.range(MayFact::Parent(loan, LoanRoleId::from_u32(0))..)
            .map_while(move |fact| match *fact {
                MayFact::Parent(id, parent) if id == loan => Some(parent),
                _ => None,
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::facts::SharedLoanSummary;
    use crate::ids::TypeId;

    #[test]
    fn loan_queries_stop_at_the_next_key_and_keep_holder_summaries() {
        let first = LoanRoleId::from_u32(0);
        let last = LoanRoleId::from_u32(u32::MAX);
        let low = SlotId::from_u32(0);
        let high = SlotId::from_u32(u32::MAX);
        let storage = StorageRoleId::from_u32(u32::MAX);
        let summary = SharedLoanSummary {
            container: TypeId::from_u32(3),
            send: true,
            sync: false,
        };
        let facts = MaySet::from([
            MayFact::LiveLoan(last),
            MayFact::LiveLoan(first),
            MayFact::Suspends(first, low),
            MayFact::Suspends(last, high),
            MayFact::HeldBy(first, low, Some(summary)),
            MayFact::held_by(first, low),
            MayFact::held_by(last, high),
            MayFact::Targets(first, high),
            MayFact::Targets(first, low),
            MayFact::Targets(last, low),
            MayFact::Parent(last, first),
            MayFact::NeedsAddress(last, storage),
        ]);
        assert!(facts.live_loans().eq([first, last]));
        assert!(facts.suspensions(first).eq([low]));
        assert!(facts.holders(first).eq([low, low]));
        assert!(facts.holders(last).eq([high]));
        assert!(facts.targets(first).eq([low, high]));
        assert!(facts.targets(LoanRoleId::from_u32(1)).next().is_none());
        assert!(facts.targets(last).eq([low]));
        assert!(facts.has_parents());
        assert!(!MaySet::from([MayFact::NeedsAddress(last, storage)]).has_parents());
        assert!(facts.parents(first).next().is_none());
        assert!(facts.parents(last).eq([first]));
        assert!(facts.addresses(first).next().is_none());
        assert!(facts.addresses(last).eq([storage]));
    }
}
