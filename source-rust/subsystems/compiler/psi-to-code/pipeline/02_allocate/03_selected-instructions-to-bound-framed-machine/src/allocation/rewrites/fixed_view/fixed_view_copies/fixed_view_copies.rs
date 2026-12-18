// We stage fixed-view copy materialization (`compute::compute_fixed_view_copies`)
// on top of `StagedOptimizedFixedPrecoloredSegmentHomes` and pair the
// materialized plan with a `StagedOptimizedFixedViewCopyCustodyReceipt`
// (`custody::fixed_view_copy_custody_receipt`) that preserves upstream legality
// identity alongside copy policy, work usage, and copy count.

pub(crate) mod compute;
pub(crate) mod custody;
use crate::allocation::FixedViewCopyPolicy;
use optimization_core::OptimizationWorkBudget;

use crate::allocation::StagedOptimizedFixedPrecoloredSegmentHomes;
use crate::allocation::{
    FixedViewCopyError, MaterializedFixedViewCopies, StagedOptimizedAllocationLegality,
    ValidatedAllocatorAvailability,
};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkUsage,
};
use register_environment::ValidatedTargetRegisterEnvironment;

use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

pub fn stage_optimized_fixed_view_copies(
    source: StagedOptimizedFixedPrecoloredSegmentHomes,
    policy: FixedViewCopyPolicy,
    budget: OptimizationWorkBudget,
) -> Result<StagedOptimizedFixedViewCopies, OptimizedFixedViewCopyCustodyError> {
    let copies = compute::compute_fixed_view_copies(&source, policy, budget)?;
    let custody = custody::fixed_view_copy_custody_receipt(
        source.source_legality_stage().custody(),
        copies.receipt(),
    );
    Ok(StagedOptimizedFixedViewCopies {
        source,
        copies,
        custody,
    })
}

#[derive(Debug)]
pub struct StagedOptimizedFixedViewCopies {
    source: StagedOptimizedFixedPrecoloredSegmentHomes, // Upstream segment-home stage forwarded for downstream consumers.
    copies: MaterializedFixedViewCopies, // Transformed selected plan with fixed-view copies inserted.
    custody: StagedOptimizedFixedViewCopyCustodyReceipt, // Sealed custody combining legality identity and copy metrics.
}

impl StagedOptimizedFixedViewCopies {
    staged_producer_accessors!(
        source; source_legality_stage, register_environment, allocator_availability, selections,
        budget_per_pass
    );

    pub const fn copies(&self) -> &MaterializedFixedViewCopies {
        &self.copies
    }
    receipt_accessor_rows!(ref StagedOptimizedFixedViewCopies {
        custody: StagedOptimizedFixedViewCopyCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedFixedViewCopyCustodyReceipt {
    core: StagedOptimizedCustodyCore,
    allocator_availability: register_homes::AllocatorAvailabilityIdentity,
    policy: FixedViewCopyPolicy,
    usage: OptimizationWorkUsage,
    function_count: usize,
    copy_count: usize,
}

impl StagedOptimizedFixedViewCopyCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();

    receipt_accessor_rows!(StagedOptimizedFixedViewCopyCustodyReceipt {
        allocator_availability: register_homes::AllocatorAvailabilityIdentity,
        policy: FixedViewCopyPolicy,
        usage: OptimizationWorkUsage,
        function_count: usize,
        copy_count: usize,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedFixedViewCopyCustodyError {
    Materialization(FixedViewCopyError),
    Revalidation(FixedViewCopyError),
}

failed_display!(
    OptimizedFixedViewCopyCustodyError,
    "optimized fixed-view copy staging failed"
);
