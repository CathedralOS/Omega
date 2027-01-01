pub(crate) mod current;
pub(crate) mod retained;
#[cfg(test)]
pub(crate) mod runtime_spill;

use crate::allocation::{
    AssignedRegisterHomes, StagedOptimizedActiveResidentRematerialization,
    StagedOptimizedActiveResidentRematerializationCustodyReceipt,
    StagedOptimizedPostCopyRegisterHomeCustodyReceipt, StagedOptimizedRegisterHomeCustodyReceipt,
    StagedOptimizedRegisterHomes, StagedOptimizedRegisterHomesAfterFixedViewCopies,
    ValidatedPostAllocationOptimizationManifest,
};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
pub use retained::RetainedAllocation;
use selected_instruction_analyses::{
    SelectedOptimizationRecord, SelectedProgramRef, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedLiveness,
};

/// The staged result of the one allocation procedure that ran.
#[derive(Debug)]
pub(crate) enum StagedAllocation {
    Homes(StagedOptimizedRegisterHomes),
    FixedViewHomes(StagedOptimizedRegisterHomesAfterFixedViewCopies),
    Rematerialized(StagedOptimizedActiveResidentRematerialization),
    RuntimeSpill(crate::allocation::assignment::runtime_spill::RuntimeSpillAllocation),
}

#[derive(Clone)]
pub struct AllocationOutput<'program> {
    program: register_homes::AllocatedProgramRef<'program>,
    selected: SelectedProgramRef<'program>,
    liveness: &'program ValidatedLiveness,
    ranges: &'program ValidatedLiveRanges,
    legality: &'program ValidatedAllocationLegality,
    homes: &'program AssignedRegisterHomes,
    manifest: &'program ValidatedPostAllocationOptimizationManifest, // Post-allocation transformation record chaining back to `history`.
    environment: &'program ValidatedTargetRegisterEnvironment,
    evidence: AllocationEvidence, // Producer custody receipt or spill manifest used only on explicit publication replay.
    selections: &'program OptimizationSelections,
    budget: OptimizationWorkBudget,
    history: &'program SelectedOptimizationRecord,
}

impl<'program> AllocationOutput<'program> {
    /// The Omega 04 record of the program allocation received.
    pub const fn history(&self) -> &'program SelectedOptimizationRecord {
        self.history
    }

    receipt_accessor_rows!(ref AllocationOutput {
        program: register_homes::AllocatedProgramRef<'program>,
    });

    pub fn selected_plan(&self) -> &'program selected_instructions::SelectedInstructionPlan {
        self.program.selected
    }

    receipt_accessor_rows!(ref AllocationOutput {
        selections: &'program OptimizationSelections,
    });
    pub const fn budget_per_pass(&self) -> OptimizationWorkBudget {
        self.budget
    }
    receipt_accessor_rows!(borrow AllocationOutput {
        selected: &SelectedProgramRef<'_>,
    });
    receipt_accessor_rows!(ref AllocationOutput {
        liveness: &'program ValidatedLiveness,
        ranges: &'program ValidatedLiveRanges,
        legality: &'program ValidatedAllocationLegality,
        homes: &'program AssignedRegisterHomes,
    });
    pub const fn post_allocation_manifest(
        &self,
    ) -> &'program ValidatedPostAllocationOptimizationManifest {
        self.manifest
    }
    pub const fn register_environment(&self) -> &'program ValidatedTargetRegisterEnvironment {
        self.environment
    }
    receipt_accessor_rows!(borrow AllocationOutput {
        evidence: &AllocationEvidence,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocationEvidence {
    /// Runtime recovery names the manifest it published.
    RuntimeSpill(std::sync::Arc<register_homes::PostAllocationOptimizationManifest>),
    RegisterHomes(StagedOptimizedRegisterHomeCustodyReceipt),
    FixedViewCopies(StagedOptimizedPostCopyRegisterHomeCustodyReceipt),
    ActiveResidentRematerialization(StagedOptimizedActiveResidentRematerializationCustodyReceipt),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocationAdmissionError {
    MachineEffects(selected_instruction_analyses::MachineEffectStageError),
    Preservation(crate::allocation::AllocatedCalleeSavedRequirementError),
    InvariantViolation(crate::allocation::PostAllocationInvariantError),
    DataObliviousTimingViolation {
        machine: semantic_vocabulary::MachineId,
        instruction: Option<selected_instructions::SelectedInstructionId>,
        kind: target::SecretTimingViolationKind,
        detail: &'static str,
    },
}

failed_display!(AllocationAdmissionError, "allocation admission failed");
