// Support module retaining settled allocation manifest, optimization selections, and work budget for publication.

use std::sync::Arc;

use optimization_core::{OptimizationSelections, OptimizationWorkBudget};

use crate::PostAllocationOptimizationManifest;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocationPublicationFacts {
    record: Arc<PostAllocationOptimizationManifest>,
    selections: OptimizationSelections,
    budget: OptimizationWorkBudget,
}

impl AllocationPublicationFacts {
    /// Retain decisions at their settled allocation owner. This does not
    /// revalidate output that owner just produced or grant admission authority.
    pub fn retain(
        record: Arc<PostAllocationOptimizationManifest>,
        selections: OptimizationSelections,
        budget: OptimizationWorkBudget,
    ) -> Self {
        Self {
            record,
            selections,
            budget,
        }
    }

    pub const fn record(&self) -> &Arc<PostAllocationOptimizationManifest> {
        &self.record
    }

    pub const fn selections(&self) -> &OptimizationSelections {
        &self.selections
    }

    pub const fn budget(&self) -> OptimizationWorkBudget {
        self.budget
    }
}
