use super::StoredLoadForwardingError;
use crate::selected_rewrites::rewrites::function_scan;
use optimization_core::OptimizationWorkBudget;
use selected_instructions::SelectedFunction;

/// Counts the selected rows inspected by a single candidate, including declined candidates.
pub(super) struct ForwardingWork {
    used: u64,
    limit: u64,
    constant_scan: Option<usize>,
}

impl ForwardingWork {
    pub(super) fn new(budget: OptimizationWorkBudget) -> Self {
        Self {
            used: 0,
            limit: budget.validation_steps(),
            constant_scan: None,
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

    // constant_index finds the carrier, its defining operand and incoming transports.
    pub(super) fn constant_lookup(
        &mut self,
        function: &SelectedFunction,
    ) -> Result<(), StoredLoadForwardingError> {
        let extent = match self.constant_scan {
            Some(extent) => extent,
            None => {
                self.scan(function.blocks.len())?;
                let extent = function_scan(function)
                    .and_then(|n| n.checked_add(function.virtual_registers.len()))
                    .and_then(|n| n.checked_add(function.blocks.total_operand_count()?))
                    .and_then(|n| n.checked_add(function.blocks.total_transport_count()?))
                    .ok_or(StoredLoadForwardingError::IdentityOverflow)?;
                self.constant_scan = Some(extent);
                extent
            }
        };
        self.scan(extent)
    }
}
