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
    RuntimeSearch(RecoverySearch),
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

/// The routes offered to the same bounded recovery comparison.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RecoverySearch {
    pub obstruction: bool,
    pub rematerialize: bool,
    pub simultaneous: bool,
}

const fn runtime_search(
    rule: Optimization,
    search: RecoverySearch,
) -> AllocationRecoveryRuleCatalogEntry {
    AllocationRecoveryRuleCatalogEntry::new(
        rule,
        AllocationRecoveryRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            availability: AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
            rule: AllocationRecoveryRule::RuntimeSearch(search),
        },
    )
}

pub const ALLOCATION_RECOVERY_RULE_CATALOG: [AllocationRecoveryRuleCatalogEntry; 5] = [
    AllocationRecoveryRuleCatalogEntry::new(
        Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
        AllocationRecoveryRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            availability: AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
            rule: AllocationRecoveryRule::FixedViewCopies(
                FixedViewCopyPolicy::SharedEntryAfterCompareBeforeBranchV1,
            ),
        },
    ),
    AllocationRecoveryRuleCatalogEntry::new(
        Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
        AllocationRecoveryRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            availability:
                AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerialization,
            rule: AllocationRecoveryRule::PressureRematerialization {
                choice: SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1,
                classification:
                    RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1,
                rematerialization: PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1,
            },
        },
    ),
    runtime_search(Optimization::AdvancedSpillRecovery, RecoverySearch { obstruction: true, rematerialize: false, simultaneous: false }),
    runtime_search(Optimization::RematerializationAlternatives, RecoverySearch { obstruction: false, rematerialize: true, simultaneous: false }),
    runtime_search(Optimization::SimultaneousObstructionCoverage, RecoverySearch { obstruction: false, rematerialize: false, simultaneous: true }),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationRecoveryRuleCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    UnsupportedSelection(Optimization),
    UnsupportedComposition,
}

/// Merge independent runtime routes. The two specialized procedures each
/// own their availability and rewriting contract and must run alone.
pub fn selected_allocation_recovery(
    selections: &OptimizationPhaseSelections,
) -> Result<Option<AllocationRecoveryRuleCatalogPayload>, AllocationRecoveryRuleCatalogError> {
    let phase = selections
        .require_phase(OptimizationExecutionPhase::AllocationRecovery)
        .map_err(AllocationRecoveryRuleCatalogError::WrongPhase)?;
    let mut plan: Option<AllocationRecoveryRuleCatalogPayload> = None;
    for &selected in phase.as_slice() {
        let entry = ALLOCATION_RECOVERY_RULE_CATALOG
            .iter()
            .find(|entry| entry.optimization() == selected)
            .ok_or(AllocationRecoveryRuleCatalogError::UnsupportedSelection(
                selected,
            ))?;
        let next = *entry.payload();
        match &mut plan {
            None => plan = Some(next),
            Some(current) => {
                let (
                    AllocationRecoveryRule::RuntimeSearch(search),
                    AllocationRecoveryRule::RuntimeSearch(additional),
                ) = (&mut current.rule, next.rule)
                else {
                    return Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition);
                };
                search.obstruction |= additional.obstruction;
                search.rematerialize |= additional.rematerialize;
                search.simultaneous |= additional.simultaneous;
            }
        }
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use optimization_core::OptimizationSelections;

    #[test]
    fn runtime_routes_compose_only_with_each_other() {
        use Optimization::*;
        let select = |rules| {
            let requested = OptimizationSelections::new(rules).unwrap();
            selected_allocation_recovery(
                &requested.project_phase(OptimizationExecutionPhase::AllocationRecovery),
            )
        };
        let plan = select([
            SimultaneousObstructionCoverage,
            RematerializationAlternatives,
            AdvancedSpillRecovery,
        ])
        .unwrap()
        .unwrap();
        assert_eq!(
            plan.rule(),
            AllocationRecoveryRule::RuntimeSearch(RecoverySearch {
                obstruction: true,
                rematerialize: true,
                simultaneous: true,
            })
        );
        assert!(matches!(
            select([
                AdvancedSpillRecovery,
                ActiveResidentImmediateU64MultiUseRematerialization,
                SimultaneousObstructionCoverage
            ]),
            Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition)
        ));
    }
}
