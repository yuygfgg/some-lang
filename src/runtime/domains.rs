//! Concrete source-domain instances.
//!
//! M1 only needs deterministic identities. Domain transfer rules belong to a
//! later milestone; the store exists so machine state matches the plan.

use std::collections::BTreeMap;

use crate::ids::{BodyId, DomainInstanceId, DomainOriginId, IdCounter, ProgramPoint};

use super::error::{ResourceError, ResourceErrorKind};

/// One concrete source-domain instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainInstance {
    /// The non-reused runtime identity.
    pub id: DomainInstanceId,
    /// The static creation origin.
    pub origin: DomainOriginId,
    /// Location of the matrix constructor.
    pub site: Option<(BodyId, ProgramPoint)>,
}

/// Ordered concrete domain instances.
#[derive(Debug)]
pub struct DomainStore {
    domains: BTreeMap<DomainInstanceId, DomainInstance>,
    next: IdCounter<DomainInstanceId>,
}

impl DomainStore {
    /// Create an empty domain store.
    pub fn new() -> Self {
        Self {
            domains: BTreeMap::new(),
            next: IdCounter::new(),
        }
    }

    /// Allocate one domain instance.
    pub fn create(&mut self, origin: DomainOriginId) -> Result<DomainInstanceId, ResourceError> {
        self.create_at(origin, None)
    }

    pub(crate) fn create_at(
        &mut self,
        origin: DomainOriginId,
        site: Option<(BodyId, ProgramPoint)>,
    ) -> Result<DomainInstanceId, ResourceError> {
        let id = self.next.alloc().map_err(|error| {
            ResourceError::new(ResourceErrorKind::ResourceLimit, error.to_string())
        })?;
        self.domains.insert(id, DomainInstance { id, origin, site });
        Ok(id)
    }

    /// Release the domain when its source matrix is destroyed.
    pub(crate) fn release(&mut self, id: DomainInstanceId) {
        self.domains.remove(&id);
    }

    /// Resolve a domain instance.
    pub fn get(&self, id: DomainInstanceId) -> Option<&DomainInstance> {
        self.domains.get(&id)
    }

    /// Iterate domains in identity order.
    pub fn iter(&self) -> impl Iterator<Item = (DomainInstanceId, &DomainInstance)> + '_ {
        self.domains.iter().map(|(id, domain)| (*id, domain))
    }

    /// Number of domain instances.
    pub fn len(&self) -> usize {
        self.domains.len()
    }

    /// True when no domain exists.
    pub fn is_empty(&self) -> bool {
        self.domains.is_empty()
    }
}

impl Default for DomainStore {
    fn default() -> Self {
        Self::new()
    }
}
