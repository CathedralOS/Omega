// We stage active-resident pressure rematerialization in two phases:
// 1. `stage_optimized_active_resident_rematerialization_pressure` selects
//    victims, classifies recovery eligibility, rematerializes immediate u64
//    definitions before their future flexible uses, and re-runs liveness, live
//    ranges, and allocation legality to verify zero remaining entry transitions.
// 2. `complete_optimized_active_resident_rematerialization` attaches the
//    subsequent `AssignedRegisterHomes` and projects the post-allocation
//    optimization manifest with a sealed custody receipt.

// This stage is intentionally limited to the single-block immediate-u64 policy
// triple (`SingleBlockFarthestEndThenHighestVregV1`,
// `SelectedVictimImmediateU64EligibilityV1`,
// `SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1`).
// Programs outside that pressure shape return `NothingToApply` rather than an
// error so the caller can continue with ordinary allocation.

pub(crate) mod compute;
pub(crate) mod custody;

use optimization_core::OptimizationWorkBudget;

use crate::allocation::{
    AssignedRegisterHomes, RegisterHomeError, ValidatedPostAllocationOptimizationManifest,
};
use crate::allocation::{
    PressureRematerializationError, PressureRematerializationPolicy,
    ValidatedPressureRematerialization,
};
use register_homes::{
    PostAllocationOptimizationManifestError, RecoveryClassificationPolicy, SpillChoicePolicy,
};
use selected_instruction_analyses::{
    AllocationLegalityError, LiveRangeError, LivenessError, RecoveryClassificationError,
    SpillChoiceError, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedLiveness,
};

pub(crate) use compute::{
    complete_optimized_active_resident_rematerialization,
    stage_optimized_active_resident_rematerialization_pressure,
};

#[derive(Debug)]
pub(crate) struct StagedOptimizedActiveResidentRematerialization {
    source: StagedOptimizedAllocationLegality, // Original pre-rematerialization legality stage.
    rematerialization: ValidatedPressureRematerialization, // Rewritten selected plan with rematerialized immediates.
    liveness: ValidatedLiveness, // Recomputed liveness over `rematerialization`.
    ranges: ValidatedLiveRanges, // Recomputed live ranges over `rematerialization`.
    legality: ValidatedAllocationLegality, // Recomputed legality (guaranteed zero entry transitions).
    homes: AssignedRegisterHomes, // Register homes assigned over the rematerialized ranges.
    manifest: ValidatedPostAllocationOptimizationManifest, // Post-allocation manifest recording `PressureRematerialization`.
    custody: StagedOptimizedActiveResidentRematerializationCustodyReceipt, // Sealed custody receipt covering both phases.
}

impl StagedOptimizedActiveResidentRematerialization {
    admitted_stage_accessors!(const pub, source);
    pub const fn history(&self) -> &selected_instruction_analyses::SelectedOptimizationRecord {
        self.source.record()
    }
    receipt_accessor_rows!(borrow StagedOptimizedActiveResidentRematerialization {
        rematerialization: &ValidatedPressureRematerialization,
        liveness: &ValidatedLiveness,
        ranges: &ValidatedLiveRanges,
        legality: &ValidatedAllocationLegality,
        homes: &AssignedRegisterHomes,
    });
    pub const fn post_allocation_manifest(&self) -> &ValidatedPostAllocationOptimizationManifest {
        &self.manifest
    }
    receipt_accessor_rows!(ref StagedOptimizedActiveResidentRematerialization {
        custody: StagedOptimizedActiveResidentRematerializationCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedActiveResidentRematerializationCustodyReceipt {
    prefix: StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt,
    assignment_count: usize,
}

impl StagedOptimizedActiveResidentRematerializationCustodyReceipt {
    receipt_accessor_rows!(
        StagedOptimizedActiveResidentRematerializationCustodyReceipt {
            assignment_count: usize,
        }
    );
}

#[derive(Debug)]
pub(crate) struct StagedOptimizedActiveResidentRematerializationPressure {
    source: StagedOptimizedAllocationLegality,
    rematerialization: ValidatedPressureRematerialization,
    liveness: ValidatedLiveness,
    ranges: ValidatedLiveRanges,
    legality: ValidatedAllocationLegality,
    custody: StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt,
}

impl StagedOptimizedActiveResidentRematerializationPressure {
    receipt_accessor_rows!(borrow StagedOptimizedActiveResidentRematerializationPressure {
        source: &StagedOptimizedAllocationLegality,
        rematerialization: &ValidatedPressureRematerialization,
        liveness: &ValidatedLiveness,
        ranges: &ValidatedLiveRanges,
        legality: &ValidatedAllocationLegality,
    });
    receipt_accessor_rows!(ref StagedOptimizedActiveResidentRematerializationPressure {
        custody: StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt {
    source: StagedOptimizedAllocationLegalityCustodyReceipt,
    choice_policy: SpillChoicePolicy,
    choice_usage: optimization_core::OptimizationWorkUsage,
    classification_policy: RecoveryClassificationPolicy,
    classification_usage: optimization_core::OptimizationWorkUsage,
    rematerialization_policy: PressureRematerializationPolicy,
    rematerialization_usage: optimization_core::OptimizationWorkUsage,
    budget: OptimizationWorkBudget,
    function_count: usize,
    virtual_register_count: usize,
    applied_count: usize,
    rewritten_use_count: usize,
}

impl StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt {
    receipt_accessor_rows!(
        StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt {
            source: StagedOptimizedAllocationLegalityCustodyReceipt,
        }
    );
}

/// What active-resident rematerialization staging produced: a rewritten
/// program, or the unchanged source when the program has nothing the rule
/// applies to. The rule is still the allocation's recorded recovery rule.
#[derive(Debug)]
pub(crate) enum ActiveResidentRematerializationStage {
    Applied(StagedOptimizedActiveResidentRematerializationPressure),
    NothingToApply(StagedOptimizedAllocationLegality),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedActiveResidentRematerializationError {
    UnsupportedPolicy,
    SpillChoice(SpillChoiceError),
    Classification(RecoveryClassificationError),
    Rematerialization(PressureRematerializationError),
    NoAppliedAction,
    Liveness(LivenessError),
    Ranges(LiveRangeError),
    Legality(AllocationLegalityError),
    RemainingTransitions { count: usize },
    Homes(RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    ReceiptMismatch,
}

failed_display!(
    OptimizedActiveResidentRematerializationError,
    "optimized active-resident rematerialization failed"
);
