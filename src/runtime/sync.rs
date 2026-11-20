//! Scalar atomic values and in-place package publication.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;

use super::numeric::{binary, IntegerValue, NumericError, NumericValue};
use super::value::BoxHandle;
use crate::mir::BinaryOp;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar {
    Integer(IntegerValue),
    Bool(bool),
}

#[derive(Debug)]
pub struct AtomicCell(Mutex<Scalar>);

impl AtomicCell {
    pub fn new(value: Scalar) -> Self {
        Self(Mutex::new(value))
    }

    pub fn load(&self) -> Scalar {
        *self.0.lock().expect("atomic cell lock poisoned")
    }

    pub fn exchange(&self, value: Scalar) -> Result<Scalar, NumericError> {
        let mut current = self.0.lock().expect("atomic cell lock poisoned");
        current.check_type(value)?;
        Ok(std::mem::replace(&mut *current, value))
    }

    pub fn compare_exchange(
        &self,
        expected: Scalar,
        next: Scalar,
    ) -> Result<(bool, Scalar), NumericError> {
        let mut current = self.0.lock().expect("atomic cell lock poisoned");
        current.check_type(expected)?;
        current.check_type(next)?;
        let previous = *current;
        let matched = previous == expected;
        if matched {
            *current = next;
        }
        Ok((matched, previous))
    }

    pub fn fetch(&self, op: BinaryOp, delta: Scalar) -> Result<Scalar, NumericError> {
        let mut current = self.0.lock().expect("atomic cell lock poisoned");
        let (Scalar::Integer(previous), Scalar::Integer(delta)) = (*current, delta) else {
            return Err(NumericError::Unsupported);
        };
        let NumericValue::Integer(next) = binary(
            op,
            NumericValue::Integer(previous),
            NumericValue::Integer(delta),
        )?
        else {
            return Err(NumericError::Unsupported);
        };
        *current = Scalar::Integer(next);
        Ok(Scalar::Integer(previous))
    }
}

impl Scalar {
    fn check_type(self, other: Self) -> Result<(), NumericError> {
        match (self, other) {
            (Self::Integer(a), Self::Integer(b)) if a.ty() == b.ty() => Ok(()),
            (Self::Bool(_), Self::Bool(_)) => Ok(()),
            _ => Err(NumericError::Unsupported),
        }
    }
}

#[derive(Debug)]
pub struct SharedGroup {
    pub storage: BoxHandle,
    claimed: AtomicBool,
}

impl SharedGroup {
    pub fn new(storage: BoxHandle) -> Self {
        Self {
            storage,
            claimed: AtomicBool::new(false),
        }
    }

    pub fn try_claim(&self) -> bool {
        self.claimed
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
    }

    pub fn is_claimed(&self) -> bool {
        self.claimed.load(Ordering::Acquire)
    }

    pub fn publish(&self) -> bool {
        self.claimed
            .compare_exchange(true, false, Ordering::Release, Ordering::Relaxed)
            .is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{AllocationId, CellId, TypeId};
    use crate::types::IntType;
    use std::sync::{Arc, Barrier};
    use std::thread;

    fn integer(n: i64) -> Scalar {
        Scalar::Integer(IntegerValue::from_i128(IntType::I64, n.into()))
    }

    #[test]
    fn concurrent_fetch_returns_distinct_prior_values() {
        let cell = AtomicCell::new(integer(0));
        let start = Barrier::new(2);
        let worker = || {
            start.wait();
            cell.fetch(BinaryOp::Add, integer(1)).unwrap()
        };
        let (first, second) = thread::scope(|s| {
            let child = s.spawn(worker);
            (worker(), child.join().unwrap())
        });
        assert_ne!(first, second);
        assert_eq!(cell.load(), integer(2));
    }

    #[test]
    fn failed_fetch_preserves_the_cell() {
        let cell = AtomicCell::new(integer(i64::MAX));
        assert_eq!(
            cell.fetch(BinaryOp::Add, integer(1)),
            Err(NumericError::Overflow)
        );
        assert_eq!(cell.load(), integer(i64::MAX));
    }

    #[test]
    fn concurrent_claim_selects_one_controller_and_reclaims_once() {
        let group = Arc::new(SharedGroup::new(BoxHandle {
            allocation: AllocationId::from_u32(0),
            payload: CellId::from_u32(0),
            payload_ty: TypeId::from_u32(0),
        }));
        let race = Barrier::new(2);
        let worker = |group: Arc<SharedGroup>| {
            let acquired = group.try_claim();
            race.wait();
            if acquired {
                assert!(group.publish());
            }
            (acquired, Arc::into_inner(group).is_some())
        };
        let sibling = group.clone();
        let (a, b) = thread::scope(|s| {
            let child = s.spawn(|| worker(sibling));
            (worker(group), child.join().unwrap())
        });
        assert_ne!(a.0, b.0);
        assert_ne!(a.1, b.1);
    }
}
