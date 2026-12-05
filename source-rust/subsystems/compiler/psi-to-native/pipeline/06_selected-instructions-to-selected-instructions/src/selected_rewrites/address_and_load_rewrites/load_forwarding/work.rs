use super::StoredLoadForwardingError;
use optimization_core::OptimizationWorkBudget;

/// Counts the selected rows inspected by a single candidate, including declined candidates.
pub(super) struct ForwardingWork {
    used: u64,
    limit: u64,
}

impl ForwardingWork {
    pub(super) fn new(budget: OptimizationWorkBudget) -> Self {
        Self {
            used: 0,
            limit: budget.validation_steps(),
        }
    }

    pub(super) fn used(&self) -> u64 {
        self.used
    }

    pub(super) fn scan(&mut self, rows: usize) -> Result<(), StoredLoadForwardingError> {
        let rows = u64::try_from(rows).map_err(|_| StoredLoadForwardingError::IdentityOverflow)?;
        self.used = self
            .used
            .checked_add(rows)
            .ok_or(StoredLoadForwardingError::IdentityOverflow)?;
        if self.used > self.limit {
            return Err(StoredLoadForwardingError::WorkBudgetExceeded);
        }
        Ok(())
    }
}
