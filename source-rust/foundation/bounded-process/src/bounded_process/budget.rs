// Lock-free atomic output byte budget (`BoundedCaptureBudget`) shared across
// stdout and stderr capture workers.
//
// `charge` uses a CAS loop (`compare_exchange_weak`) so an attempted read that
// would push `observed` past `ceiling` fails closed without incrementing the
// shared counter.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Clone)]
pub struct BoundedCaptureBudget {
    ceiling: u64,
    observed: Arc<AtomicU64>,
}

impl BoundedCaptureBudget {
    pub fn new(ceiling: u64) -> Self {
        Self {
            ceiling,
            observed: Arc::new(AtomicU64::new(0)),
        }
    }

    pub const fn ceiling(&self) -> u64 {
        self.ceiling
    }

    #[inline]
    pub fn observed(&self) -> u64 {
        self.observed.load(Ordering::Acquire)
    }

    #[inline]
    pub(crate) fn charge(&self, count: usize) -> Result<(), BoundedCaptureBudgetExceeded> {
        if count == 0 {
            return Ok(());
        }
        let count = u64::try_from(count).map_err(|_| BoundedCaptureBudgetExceeded {
            ceiling: self.ceiling,
            attempted: u64::MAX,
        })?;
        let mut current = self.observed();
        loop {
            let attempted = current
                .checked_add(count)
                .ok_or(BoundedCaptureBudgetExceeded {
                    ceiling: self.ceiling,
                    attempted: u64::MAX,
                })?;
            if attempted > self.ceiling {
                return Err(BoundedCaptureBudgetExceeded {
                    ceiling: self.ceiling,
                    attempted,
                });
            }
            match self.observed.compare_exchange_weak(
                current,
                attempted,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(actual) => current = actual,
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BoundedCaptureBudgetExceeded {
    ceiling: u64,
    attempted: u64,
}

impl BoundedCaptureBudgetExceeded {
    pub const fn ceiling(self) -> u64 {
        self.ceiling
    }

    pub const fn attempted(self) -> u64 {
        self.attempted
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_charge_and_ceiling_fail_closed() {
        let budget = BoundedCaptureBudget::new(10);
        assert!(budget.charge(0).is_ok());
        assert_eq!(budget.observed(), 0);
        assert!(budget.charge(10).is_ok());
        assert_eq!(budget.observed(), 10);
        // Zero-byte charge succeeds even when at ceiling.
        assert!(budget.charge(0).is_ok());
        assert_eq!(budget.observed(), 10);
        // Any non-zero charge past ceiling fails closed without modifying observed.
        let err = budget.charge(1).unwrap_err();
        assert_eq!(err.ceiling(), 10);
        assert_eq!(err.attempted(), 11);
        assert_eq!(budget.observed(), 10);
    }
}
