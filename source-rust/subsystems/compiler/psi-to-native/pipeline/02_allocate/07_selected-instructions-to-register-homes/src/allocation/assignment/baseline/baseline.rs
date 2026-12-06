pub(crate) mod construction;
pub(crate) mod custody;

use crate::allocation::StagedOptimizedSelectedReanalysisCustodyReceipt;
use crate::allocation::{
    AssignedRegisterHomes, RegisterHomeError, ValidatedPostAllocationOptimizationManifest,
};
use crate::allocation::{
    MaterializedFixedViewCopies, OptimizedSelectedReanalysisError,
    StagedOptimizedSelectedReanalysis,
};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationUnitIdentity, OptimizationWorkBudget,
};
use register_homes::{AllocatorAvailabilityIdentity, PostAllocationOptimizationManifestError};
use selected_instruction_analyses::{
    SelectedProgramRef, StagedOptimizedAllocationLegality, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedLiveness,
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
    legality: StagedOptimizedAllocationLegality,
    homes: AssignedRegisterHomes,
    manifest: ValidatedPostAllocationOptimizationManifest,
    custody: StagedOptimizedRegisterHomeCustodyReceipt,
}

impl StagedOptimizedRegisterHomes {
    pub fn selected(&self) -> SelectedProgramRef<'_> {
        SelectedProgramRef::new(self.legality.selected())
    }
    pub const fn history(&self) -> &selected_instruction_analyses::SelectedOptimizationRecord {
        self.legality.record()
    }
    admitted_stage_accessors!(const pub, legality);
    pub const fn liveness(&self) -> &ValidatedLiveness {
        self.legality.liveness()
    }
    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        self.legality.ranges()
    }
    pub const fn legality(&self) -> &ValidatedAllocationLegality {
        self.legality.legality()
    }
    assignment_context_accessors!();
    receipt_accessor_rows!(ref StagedOptimizedRegisterHomes {
        custody: StagedOptimizedRegisterHomeCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedRegisterHomeCustodyReceipt {
    core: StagedOptimizedCustodyCore,
    allocator_availability: AllocatorAvailabilityIdentity,
    function_count: usize,
    assignment_count: usize,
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
    reanalysis: StagedOptimizedSelectedReanalysis,
    homes: AssignedRegisterHomes,
    manifest: ValidatedPostAllocationOptimizationManifest,
    custody: StagedOptimizedPostCopyRegisterHomeCustodyReceipt,
}

impl StagedOptimizedRegisterHomesAfterFixedViewCopies {
    pub const fn selected(&self) -> &MaterializedFixedViewCopies {
        self.reanalysis.transformation_stage().copies()
    }
    pub fn history(&self) -> &selected_instruction_analyses::SelectedOptimizationRecord {
        self.reanalysis
            .transformation_stage()
            .source_legality_stage()
            .record()
    }
    admitted_stage_accessors!(const pub, reanalysis);
    pub const fn liveness(&self) -> &ValidatedLiveness {
        self.reanalysis.liveness()
    }
    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        self.reanalysis.ranges()
    }
    pub const fn legality(&self) -> &ValidatedAllocationLegality {
        self.reanalysis.legality()
    }
    assignment_context_accessors!();
    receipt_accessor_rows!(ref StagedOptimizedRegisterHomesAfterFixedViewCopies {
        custody: StagedOptimizedPostCopyRegisterHomeCustodyReceipt,
    });
}

pub type StagedOptimizedPostCopyRegisterHomeCustodyReceipt =
    PostHomeCustodyReceipt<StagedOptimizedSelectedReanalysisCustodyReceipt>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedPostCopyRegisterHomeCustodyError {
    UpstreamReanalysis(OptimizedSelectedReanalysisError),
    Assignment(RegisterHomeError),
    Revalidation(RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    ReceiptMismatch,
}

failed_display!(
    OptimizedPostCopyRegisterHomeCustodyError,
    "optimized post-copy register-home staging failed"
);
