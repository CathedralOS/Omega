//! Catalog of allocation-recovery rules and their register-availability policies.

use optimization_core::{
    Optimization, OptimizationCatalogDescriptor, OptimizationExecutionPhase,
    OptimizationPhaseMismatch, OptimizationPhaseSelections,
};
use register_homes::{
    FixedViewCopyPolicy, PressureRematerializationPolicy, RecoveryClassificationPolicy,
    SpillChoicePolicy,
};

use crate::AllocatorAvailabilityRequirement;
use crate::rewriting::RegisterAllocationRuleTargetApplicability;

/// The recovery procedure an allocation-recovery entry runs, with every
/// policy it uses. Omega 05 runs the procedure the selected entry names;
/// it keeps no second table from optimization names to procedures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationRecoveryRule {
    /// Split fixed-register conflicts with explicit copies, then assign.
    FixedViewCopies(FixedViewCopyPolicy),
    /// Rematerialize a chosen immediate before its uses, then assign.
    PressureRematerialization {
        choice: SpillChoicePolicy,
        classification: RecoveryClassificationPolicy,
        rematerialization: PressureRematerializationPolicy,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AllocationRecoveryRuleCatalogPayload {
    target: RegisterAllocationRuleTargetApplicability,
    availability: AllocatorAvailabilityRequirement,
    rule: AllocationRecoveryRule,
}

impl AllocationRecoveryRuleCatalogPayload {
    /// The allocator availability the rule's legality analysis must use.
    pub const fn availability(&self) -> AllocatorAvailabilityRequirement {
        self.availability
    }

    pub const fn rule(&self) -> AllocationRecoveryRule {
        self.rule
    }

    pub const fn target(&self) -> RegisterAllocationRuleTargetApplicability {
        self.target
    }
}

pub type AllocationRecoveryRuleCatalogEntry =
    OptimizationCatalogDescriptor<AllocationRecoveryRuleCatalogPayload>;

pub const ALLOCATION_RECOVERY_RULE_CATALOG: [AllocationRecoveryRuleCatalogEntry; 2] = [
    AllocationRecoveryRuleCatalogEntry::new(
        Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranchV1,
        AllocationRecoveryRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            availability: AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
            rule: AllocationRecoveryRule::FixedViewCopies(
                FixedViewCopyPolicy::SharedEntryAfterCompareBeforeBranchV1,
            ),
        },
    ),
    AllocationRecoveryRuleCatalogEntry::new(
        Optimization::ActiveResidentImmediateU64MultiUseRematerializationV1,
        AllocationRecoveryRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            availability:
                AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerializationV1,
            rule: AllocationRecoveryRule::PressureRematerialization {
                choice: SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1,
                classification:
                    RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1,
                rematerialization: PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1,
            },
        },
    ),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationRecoveryRuleCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    UnsupportedSelection(Optimization),
    UnsupportedComposition,
}

/// The catalog entry the allocation-recovery projection selects, or none.
/// More than one selected rule is an unsupported composition.
pub fn selected_allocation_recovery_entry(
    selections: &OptimizationPhaseSelections,
) -> Result<Option<&'static AllocationRecoveryRuleCatalogEntry>, AllocationRecoveryRuleCatalogError>
{
    let phase = selections
        .require_phase(OptimizationExecutionPhase::AllocationRecovery)
        .map_err(AllocationRecoveryRuleCatalogError::WrongPhase)?;
    match phase.as_slice() {
        [] => Ok(None),
        [selected] => ALLOCATION_RECOVERY_RULE_CATALOG
            .iter()
            .find(|entry| entry.optimization() == *selected)
            .map(Some)
            .ok_or(AllocationRecoveryRuleCatalogError::UnsupportedSelection(
                *selected,
            )),
        _ => Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition),
    }
}
