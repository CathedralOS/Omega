// Direct and fixed-view assignments keep their input analysis, homes and
// projected manifest until the streaming worker extracts its function facts.

pub(crate) mod construction;

use crate::allocation::StagedOptimizedSelectedReanalysisCustodyReceipt;
use crate::allocation::{
    AssignedRegisterHomes, RegisterHomeError, ValidatedPostAllocationOptimizationManifest,
};
use crate::allocation::{MaterializedFixedViewCopies, StagedOptimizedSelectedReanalysis};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationUnitIdentity, OptimizationWorkBudget,
};
use register_homes::{AllocatorAvailabilityIdentity, PostAllocationOptimizationManifestError};
use selected_instruction_analyses::{
    SelectedProgramRef, StagedOptimizedAllocationLegality, ValidatedLiveRanges,
};
use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

use super::PostHomeCustodyReceipt;

pub(crate) use construction::{
    assign_optimized_register_homes_after_fixed_view_copies,
    stage_register_homes_after_fixed_view_copies_with_assignment,
    stage_register_homes_with_assignment,
};

#[derive(Debug)]
pub(crate) struct StagedOptimizedRegisterHomes {
    legality: StagedOptimizedAllocationLegality, // Upstream legality, liveness, live ranges, and Omega 04 optimization record.
    homes: AssignedRegisterHomes, // Validated register-home assignment for `legality`.
    manifest: ValidatedPostAllocationOptimizationManifest, // Projected manifest recording history + empty recovery list + home stats.
}

impl StagedOptimizedRegisterHomes {
    pub fn selected(&self) -> SelectedProgramRef<'_> {
        SelectedProgramRef::new(self.legality.selected())
    }
    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        self.legality.ranges()
    }
    assignment_context_accessors!();
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedRegisterHomeCustodyReceipt {
    core: StagedOptimizedCustodyCore, // Upstream optimization unit, selection, and budget identity.
    allocator_availability: AllocatorAvailabilityIdentity, // Allocatable view-set identity carried from legality.
    function_count: usize,   // Number of functions in the assigned home plan.
    assignment_count: usize, // Total virtual-register home assignments across all functions.
}

impl StagedOptimizedRegisterHomeCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();

    receipt_accessor_rows!(StagedOptimizedRegisterHomeCustodyReceipt {
        allocator_availability: AllocatorAvailabilityIdentity,
        function_count: usize,
        assignment_count: usize,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedRegisterHomeCustodyError {
    Assignment(RegisterHomeError),
    Revalidation(RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    ReceiptMismatch,
}

failed_display!(
    OptimizedRegisterHomeCustodyError,
    "optimized register-home staging failed"
);

#[derive(Debug)]
pub(crate) struct StagedOptimizedRegisterHomesAfterFixedViewCopies {
    reanalysis: StagedOptimizedSelectedReanalysis, // Reanalyzed liveness/ranges/legality after fixed-view copy insertion.
    homes: AssignedRegisterHomes, // Validated register-home assignment for `reanalysis`.
    manifest: ValidatedPostAllocationOptimizationManifest, // Projected manifest recording history + `FixedViewCopy` + home stats.
}

impl StagedOptimizedRegisterHomesAfterFixedViewCopies {
    pub const fn selected(&self) -> &MaterializedFixedViewCopies {
        self.reanalysis.transformation_stage().copies()
    }
    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        self.reanalysis.ranges()
    }
    assignment_context_accessors!();
}

pub type StagedOptimizedPostCopyRegisterHomeCustodyReceipt =
    PostHomeCustodyReceipt<StagedOptimizedSelectedReanalysisCustodyReceipt>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedPostCopyRegisterHomeCustodyError {
    Assignment(RegisterHomeError),
    Revalidation(RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    ReceiptMismatch,
}

failed_display!(
    OptimizedPostCopyRegisterHomeCustodyError,
    "optimized post-copy register-home staging failed"
);
