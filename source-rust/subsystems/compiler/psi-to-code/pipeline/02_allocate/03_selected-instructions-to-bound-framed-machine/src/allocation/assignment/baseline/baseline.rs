// Custody containers and receipts for baseline and post-fixed-view-copy
// register-home staging.
//
// Each staged container (`StagedOptimizedRegisterHomes` for direct assignment
// and `StagedOptimizedRegisterHomesAfterFixedViewCopies` after fixed-view copy
// materialization) binds the upstream legality or reanalysis stage together
// with the computed `AssignedRegisterHomes`, the projected
// `ValidatedPostAllocationOptimizationManifest`, and a compact custody receipt
// summarizing function and assignment counts.
//
// This anchor owns the staged types and error enums; home assignment and
// manifest projection live in `construction.rs`, receipt assembly lives in
// `custody.rs`, and spill/rematerialization fallback paths live in sibling
// `recovery` and `runtime_spill`.
pub(crate) mod construction;
pub(crate) mod custody;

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
    legality: StagedOptimizedAllocationLegality, // Upstream legality, liveness, live ranges, and Omega 04 optimization record.
    homes: AssignedRegisterHomes, // Validated register-home assignment for `legality`.
    manifest: ValidatedPostAllocationOptimizationManifest, // Projected manifest recording history + empty recovery list + home stats.
    custody: StagedOptimizedRegisterHomeCustodyReceipt, // Compact custody summary linking upstream core to assignment counts.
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
    custody: StagedOptimizedPostCopyRegisterHomeCustodyReceipt, // Custody receipt wrapping `reanalysis.custody()` and home counts.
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
    Assignment(RegisterHomeError),
    Revalidation(RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    ReceiptMismatch,
}

failed_display!(
    OptimizedPostCopyRegisterHomeCustodyError,
    "optimized post-copy register-home staging failed"
);
