// We re-derive validated liveness, live-range, and allocation-legality facts
// over a selected program transformed by `MaterializedFixedViewCopies`.
// Because fixed-view copy insertion changes the CFG and introduces new copy
// definitions, pre-rewrite analyses are stale; post-copy home assignment and
// residual runtime-spill recovery must run on freshly checked facts with zero
// remaining fixed-view entry transitions.

// Scope boundary: this module only re-analyzes and seals custody for the
// post-fixed-view-copy graph. It does not insert copies (see
// `../recovery/fixed_view_copy_recovery/`) or assign physical register homes
// (see `../home_assignment/`).

pub(crate) mod compute;
pub(crate) mod custody;
pub(crate) mod invariants;

use crate::allocation::StagedOptimizedFixedViewCopies;
use crate::allocation::{
    AllocationLegalityError, LiveRangeError, LivenessError,
    StagedOptimizedFixedViewCopyCustodyReceipt, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness,
};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;

pub fn stage_optimized_selected_reanalysis(
    transformation: StagedOptimizedFixedViewCopies,
) -> Result<StagedOptimizedSelectedReanalysis, OptimizedSelectedReanalysisError> {
    let (liveness, ranges, legality) = compute::compute_selected_reanalysis(&transformation)?;
    // @Cleanup: `compute_selected_reanalysis` already checks `require_no_transitions(&legality)?`.
    invariants::require_no_transitions(&legality)?;
    let custody = custody::selected_reanalysis_custody_receipt(transformation.custody(), &legality);
    Ok(StagedOptimizedSelectedReanalysis {
        transformation,
        liveness,
        ranges,
        legality,
        custody,
    })
}

#[derive(Debug)]
pub struct StagedOptimizedSelectedReanalysis {
    transformation: StagedOptimizedFixedViewCopies,
    liveness: ValidatedLiveness,
    ranges: ValidatedLiveRanges,
    legality: ValidatedAllocationLegality,
    custody: StagedOptimizedSelectedReanalysisCustodyReceipt,
}

impl StagedOptimizedSelectedReanalysis {
    pub const fn transformation_stage(&self) -> &StagedOptimizedFixedViewCopies {
        &self.transformation
    }

    staged_producer_accessors!(
        transformation; register_environment, allocator_availability, selections, budget_per_pass
    );

    validated_analysis_accessors!();
    receipt_accessor_rows!(ref StagedOptimizedSelectedReanalysis {
        custody: StagedOptimizedSelectedReanalysisCustodyReceipt,
    });
}

copy_receipt! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct StagedOptimizedSelectedReanalysisCustodyReceipt {
        source: StagedOptimizedFixedViewCopyCustodyReceipt,
        allocator_availability: register_homes::AllocatorAvailabilityIdentity,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedSelectedReanalysisError {
    Liveness(LivenessError),
    LivenessRevalidation(LivenessError),
    LiveRanges(LiveRangeError),
    AllocationLegality(AllocationLegalityError),
    RemainingTransitions { count: usize },
    ReceiptMismatch,
}

failed_display!(
    OptimizedSelectedReanalysisError,
    "optimized transformed-selected reanalysis failed"
);
