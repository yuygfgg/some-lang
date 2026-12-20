//! Reconstruct frame-relative paths from Rust's stable cell identities.
//! An array move changes the path to its backing but leaves each loan alive.

use super::{
    lean, list, nat, CellId, Input, LoanInstanceId, Owned, RefMode, Referent, Result, RuntimeValue,
    Snapshot, Storage,
};
use crate::ids::AllocationId;
use crate::runtime::{AllocationKind, ReferenceValue};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Owner {
    Cell(CellId),
    Array(AllocationId),
}

impl Owner {
    pub(super) fn slice(storage: &Storage, r: &ReferenceValue, source: CellId) -> Self {
        let backing = r.target.allocation;
        if storage
            .allocation(backing)
            .is_some_and(|a| a.kind == AllocationKind::ArrayBacking)
            && !storage
                .cell(source)
                .is_some_and(|c| c.allocation == backing)
        {
            Self::Array(backing)
        } else {
            Self::Cell(source)
        }
    }
}

#[derive(Clone, Copy)]
enum Region {
    Cell(CellId),
    Slice(Owner, usize, usize),
}

pub(super) struct Grant {
    region: Region,
    pub(super) value: Owned<lean::Loan>,
}

impl Snapshot<'_> {
    // Follow only ownership edges, never references. A path is a list of
    // physical member positions in the original owner, independent of the
    // values of the index temporaries after the borrow.
    fn find(&self, root: CellId, target: Owner, path: &mut Vec<usize>) -> bool {
        if Owner::Cell(root) == target {
            return true;
        }
        let cells = match self.storage.value(root) {
            Ok(RuntimeValue::Aggregate(a)) => a.components.as_slice(),
            Ok(RuntimeValue::Closure { fields, .. }) => fields.as_slice(),
            Ok(RuntimeValue::Array(a)) if target == Owner::Array(a.allocation) => return true,
            Ok(RuntimeValue::Array(a)) => a.elements.as_slice(),
            Ok(RuntimeValue::Box(b)) => std::slice::from_ref(&b.payload),
            _ => return false,
        };
        for (i, &cell) in cells.iter().enumerate() {
            path.push(i);
            if self.find(cell, target, path) {
                return true;
            }
            path.pop();
        }
        false
    }

    // A reborrow may share the same array owner with a second input. The
    // parent grant, not the owner's cell, identifies the private slot.
    fn input(&self, mut id: LoanInstanceId) -> Option<(usize, &Input)> {
        loop {
            if let Some(pair) = self
                .inputs
                .iter()
                .enumerate()
                .find(|(_, input)| input.loan == id)
            {
                return Some(pair);
            }
            id = *self.loans.get(id)?.parents.first()?;
        }
    }

    fn address(&self, id: LoanInstanceId, target: Owner) -> Option<(Owned<lean::Address>, usize)> {
        let addr = |i, path: Vec<usize>| lean::address(nat(i), list(path.into_iter().map(nat)));
        let mut path = Vec::new();
        for (i, &cell) in self.roots.iter().enumerate() {
            if self.find(cell, target, &mut path) {
                return Some((addr(i, path), 0));
            }
        }
        let (i, input) = self.input(id)?;
        let slot = self.roots.len() + i;
        match &input.target {
            Referent::Cell(cell) => self
                .find(*cell, target, &mut path)
                .then(|| (addr(slot, path), 0)),
            Referent::Slice { owner, start, .. } if *owner == target => {
                Some((addr(slot, path), *start))
            }
            Referent::Slice { cells, .. } => {
                for (index, &cell) in cells.iter().enumerate() {
                    let mut item = vec![index];
                    if self.find(cell, target, &mut item) {
                        return Some((addr(slot, item), 0));
                    }
                }
                None
            }
        }
    }

    fn region(&self, id: LoanInstanceId, region: Region) -> Result<Option<Owned<lean::Region>>> {
        let owner = match region {
            Region::Cell(cell) => Owner::Cell(cell),
            Region::Slice(owner, ..) => owner,
        };
        let Some((addr, offset)) = self.address(id, owner) else {
            return Ok(None);
        };
        Ok(Some(match region {
            Region::Cell(cell) => {
                let cell = self.storage.cell(cell).ok_or("missing reference target")?;
                // A moved-out handle still names an array slot. Its loan
                // retains sequence authority until the holder is released.
                if self.layouts.is_array(self.types.resolve(cell.ty)) {
                    lean::array_region(addr)
                } else {
                    lean::cell_region(addr)
                }
            }
            Region::Slice(_, start, length) => {
                let start = start
                    .checked_sub(offset)
                    .ok_or("slice precedes its input")?;
                lean::slice_region(addr, nat(start), nat(length))
            }
        }))
    }

    // The caller's argument loan becomes the root of authority in the
    // callee. Rebuild ancestors in the current frame even after a move.
    fn grant(
        &self,
        mut id: LoanInstanceId,
        mut region: Region,
    ) -> Result<Option<Owned<lean::Loan>>> {
        let mut descendants = Vec::new();
        let mut grant = loop {
            let loan = self.loans.get(id).ok_or("missing local loan")?;
            let Some(current) = self.region(id, region)? else {
                if descendants.is_empty() && !self.grants.contains_key(&id) {
                    return Ok(None);
                }
                // A payload can follow its allocation after a dead parent's
                // inline field disappears. The ancestor keeps its last
                // address. Every live descriptor must still resolve.
                if !descendants.is_empty() && !loan.is_live() {
                    let parent = self.grants.get(&id).ok_or("missing parent grant")?;
                    break parent.value.share();
                }
                return Err(format!("lost local target for {id}"));
            };
            if loan.parents.is_empty() || self.inputs.iter().any(|i| i.loan == id) {
                break lean::root_loan(current, loan.mode.into());
            }
            if loan.parents.len() != 1 {
                return Err("expected a single parent loan".into());
            }
            descendants.push((current, loan.mode));
            id = *loan.parents.first().ok_or("missing parent")?;
            region = self.grants.get(&id).ok_or("missing parent grant")?.region;
        };
        while let Some((region, mode)) = descendants.pop() {
            grant = lean::child_loan(region, mode.into(), grant);
        }
        Ok(Some(grant))
    }

    pub(super) fn reference(&mut self, r: &ReferenceValue) -> Result<Owned<lean::Value>> {
        let (ty, region) = match (&r.elements, &r.source, r.element_ty) {
            (Some(elements), Some(source), Some(element)) => {
                if r.length != Some(elements.len() as u64)
                    || source
                        .cells
                        .get(source.start..)
                        .and_then(|rest| rest.get(..elements.len()))
                        != Some(elements)
                {
                    return Err("invalid slice coordinates".into());
                }
                let owner = Owner::slice(self.storage, r, source.slot);
                (element, Region::Slice(owner, source.start, elements.len()))
            }
            (None, None, None) => {
                let cell = self
                    .storage
                    .cell(r.target.cell)
                    .ok_or("missing reference target")?;
                // Rust stores the concrete environment type on its cell.
                // Lean represents all closures of a signature by one layout.
                let ty = match self.storage.value(r.target.cell) {
                    Ok(RuntimeValue::Closure { body, bindings, .. }) => {
                        self.layouts
                            .environments
                            .identity(*body, bindings)?
                            .signature
                    }
                    _ => cell.ty,
                };
                (ty, Region::Cell(r.target.cell))
            }
            _ => return Err("inconsistent sequence reference".into()),
        };
        if let &[id] = r.loans.as_slice() {
            let loan = self.loans.get(id).ok_or("missing loan")?;
            if loan.mode != r.mode || !loan.holders.contains(&r.holder) {
                return Err("reference has no matching runtime holder".into());
            }
            if let Some(value) = self.grant(id, region)? {
                self.grants.insert(
                    id,
                    Grant {
                        region,
                        value: value.share(),
                    },
                );
                return Ok(lean::borrowed(self.ty(ty)?, value));
            }
        } else if !r.loans.is_empty()
            || !r
                .source
                .as_ref()
                .is_some_and(|s| matches!(self.storage.value(s.slot), Ok(RuntimeValue::Bytes(_))))
        {
            return Err("expected one loan or a byte literal".into());
        }
        if r.mode != RefMode::Shared {
            return Err("unresolved exclusive target".into());
        }
        // An external read-only input exposes only its selected cells.
        Ok(match &r.elements {
            Some(cells) => lean::frozen_slice(self.ty(ty)?, self.fields(cells)?),
            None => lean::frozen(self.value(r.target.cell)?.ok_or("empty referent")?),
        })
    }
}
