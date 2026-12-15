/*
We project the staged result of whichever allocation procedure ran
(`StagedAllocation`) into one `AllocationOutput` borrow and admit it as
`RetainedAllocation`. Publication lowers the admitted allocation directly into
`MachineBody` and retains optional allocation and post-allocation replay
evidence separately when explicit verification is requested.
*/

macro_rules! allocation_output {
    ($self:expr, $placed:expr, $selected:expr, $history:expr, $evidence:expr) => {
        AllocationOutput {
            program: register_homes::AllocatedProgramRef {
                selected: $placed,
                homes: $self.homes().plan(),
            },
            selected: $selected,
            liveness: $self.liveness(),
            ranges: $self.ranges(),
            legality: $self.legality(),
            homes: $self.homes(),
            manifest: $self.post_allocation_manifest(),
            environment: $self.register_environment(),
            selections: $self.selections(),
            budget: $self.budget_per_pass(),
            history: $history,
            evidence: $evidence,
        }
    };
}

pub(crate) mod baseline;
pub(crate) mod current;
pub(crate) mod fixed_view;
pub(crate) mod rematerialization;
pub(crate) mod retained;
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

trait ProjectAllocation {
    fn project_allocation(&self) -> AllocationOutput<'_>;
}

/// The staged result of the one allocation procedure that ran.
#[derive(Debug)]
pub(crate) enum StagedAllocation {
    Homes(StagedOptimizedRegisterHomes),
    FixedViewHomes(StagedOptimizedRegisterHomesAfterFixedViewCopies),
    Rematerialized(StagedOptimizedActiveResidentRematerialization),
    RuntimeSpill(crate::allocation::assignment::runtime_spill::RuntimeSpillAllocation),
}

impl StagedAllocation {
    fn project(&self) -> AllocationOutput<'_> {
        match self {
            Self::Homes(staged) => staged.project_allocation(),
            Self::FixedViewHomes(staged) => staged.project_allocation(),
            Self::Rematerialized(staged) => staged.project_allocation(),
            Self::RuntimeSpill(staged) => staged.project_allocation(),
        }
    }
}

#[derive(Clone)]
pub struct AllocationOutput<'program> {
    program: register_homes::AllocatedProgramRef<'program>,
    selected: SelectedProgramRef<'program>,
    liveness: &'program ValidatedLiveness,
    ranges: &'program ValidatedLiveRanges,
    legality: &'program ValidatedAllocationLegality,
    homes: &'program AssignedRegisterHomes,
    manifest: &'program ValidatedPostAllocationOptimizationManifest,
    environment: &'program ValidatedTargetRegisterEnvironment,
    evidence: AllocationEvidence,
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
}

failed_display!(AllocationAdmissionError, "allocation admission failed");

/// The framed native body and optional producer replay evidence.
#[derive(Debug)]
pub struct AllocationResult {
    pub program: crate::FramedNativeBody,
    pub replay: Option<RetainedAllocation>,
    pub machine_replay: Option<crate::post_allocation::RetainedPostAllocationMachine>,
}
