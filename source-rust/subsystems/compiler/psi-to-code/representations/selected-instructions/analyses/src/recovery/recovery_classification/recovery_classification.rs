// Register-pressure recovery eligibility classification
// (`classify_pressure_recovery`, `ValidatedRecoveryClassifications`). Given a
// `SelectedProgramView` along with its `ValidatedLiveRanges`,
// `ValidatedAllocationLegality`, and `ValidatedSpillChoices`, we validate
// shared roots and work-budget usage up front (`work_usage::required`), then
// inspect each function's selected spill victim (`function_classification` and
// `immediate_eligibility`) to classify it as either an
// `ImmediateU64RematerializationCandidate` (single-block fixed unsigned 64-bit
// `MaterializeI64` with clean provenance and at least one flexible future use)
// or `NoAdmittedRecovery` with the specific refusal reason, sealing the plan
// with `RecoveryClassificationValidationReceipt`.
//
// This module only classifies whether an already-chosen spill victim qualifies
// for immediate `u64` rematerialization under
// `SelectedVictimImmediateU64EligibilityV1`. It does not choose spill victims,
// insert rematerialization instructions, or allocate frame spill slots.

use crate::SelectedProgramView;
use crate::ValidatedAllocationLegality;
use crate::ValidatedLiveRanges;
use crate::ValidatedSpillChoices;
use register_homes::RecoveryClassificationPolicy;

#[path = "compute/compute.rs"]
pub mod compute;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkUsage};
use register_homes::{AllocatorAvailabilityIdentity, RecoveryClassificationPlan};
use register_model::TargetRegisterEnvironmentIdentity;
use semantic_vocabulary::WorkScheduleIdentity;

use crate::WorkDefect;

pub fn classify_pressure_recovery<S: SelectedProgramView>(
    selected: &S,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    spill_choices: &ValidatedSpillChoices,
    policy: RecoveryClassificationPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedRecoveryClassifications, RecoveryClassificationError> {
    let plan = compute::compute_terminal_recovery_classifications(
        selected,
        ranges,
        legality,
        spill_choices,
        policy,
        budget,
    )?;
    seal_recovery_classifications(plan)
}

seal_plan!(
    seal_recovery_classifications(RecoveryClassificationPlan)
        -> ValidatedRecoveryClassifications: RecoveryClassificationValidationReceipt,
            RecoveryClassificationError
    {
        register_environment,
        allocator_availability,
        optimization_unit,
        work_schedule,
        policy,
        usage
    }
);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecoveryClassificationValidationReceipt {
    pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
    pub(crate) allocator_availability: AllocatorAvailabilityIdentity,
    pub(crate) optimization_unit: OptimizationUnitIdentity,
    pub(crate) work_schedule: WorkScheduleIdentity,
    pub(crate) policy: RecoveryClassificationPolicy,
    pub(crate) usage: OptimizationWorkUsage,
}

impl RecoveryClassificationValidationReceipt {
    receipt_accessor_rows!(RecoveryClassificationValidationReceipt {
        policy: RecoveryClassificationPolicy,
        usage: OptimizationWorkUsage,
    });
    shared_analysis_identity_accessors!(pub);
}

validated_plan_carrier!(
    ValidatedRecoveryClassifications: RecoveryClassificationPlan,
    RecoveryClassificationValidationReceipt
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryClassificationError {
    RootMismatch,
    UnsupportedPolicy,
    Work(WorkDefect),
    FunctionMismatch { function: usize },
    ChoiceMismatch { function: usize },
    VictimMismatch { function: usize, register: u32 },
    UsageMismatch,
}

failed_display!(
    RecoveryClassificationError,
    "Terminal recovery classification failed"
);
