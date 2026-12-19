// Authoritative catalog mapping `AllocationRecovery` optimization flags to
// their recovery procedures, allocator-availability requirements, and
// composition rules.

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
        search: RecoverySearch,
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

/// The routes offered to the same bounded recovery comparison, plus opt-in
/// allocator optimizations that compose cleanly with runtime recovery.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RecoverySearch {
    pub obstruction: bool,
    pub rematerialize: bool,
    pub simultaneous: bool,
    pub ipra: bool,
    pub cold_call_split: bool,
    pub post_coloring_coalescing: bool,
}

impl RecoverySearch {
    /// Whether any bounded frontier-comparison route is enabled.
    pub const fn has_frontier_search(self) -> bool {
        self.obstruction || self.rematerialize || self.simultaneous
    }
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

pub const ALLOCATION_RECOVERY_RULE_CATALOG: [AllocationRecoveryRuleCatalogEntry; 8] = [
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
                search: RecoverySearch { obstruction: false, rematerialize: false, simultaneous: false, ipra: false, cold_call_split: false, post_coloring_coalescing: false },
                choice: SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1,
                classification:
                    RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1,
                rematerialization: PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1,
            },
        },
    ),
    runtime_search(Optimization::AdvancedSpillRecovery, RecoverySearch { obstruction: true, rematerialize: false, simultaneous: false, ipra: false, cold_call_split: false, post_coloring_coalescing: false }),
    runtime_search(Optimization::RematerializationAlternatives, RecoverySearch { obstruction: false, rematerialize: true, simultaneous: false, ipra: false, cold_call_split: false, post_coloring_coalescing: false }),
    runtime_search(Optimization::SimultaneousObstructionCoverage, RecoverySearch { obstruction: false, rematerialize: false, simultaneous: true, ipra: false, cold_call_split: false, post_coloring_coalescing: false }),
    runtime_search(Optimization::InterproceduralRegisterAllocation, RecoverySearch { obstruction: false, rematerialize: false, simultaneous: false, ipra: true, cold_call_split: false, post_coloring_coalescing: false }),
    runtime_search(Optimization::ColdCallLiveRangeSplitting, RecoverySearch { obstruction: false, rematerialize: false, simultaneous: false, ipra: false, cold_call_split: true, post_coloring_coalescing: false }),
    runtime_search(Optimization::PostColoringCoalescing, RecoverySearch { obstruction: false, rematerialize: false, simultaneous: false, ipra: false, cold_call_split: false, post_coloring_coalescing: true }),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationRecoveryRuleCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    UnsupportedSelection(Optimization),
    UnsupportedComposition,
}

/// Rematerialization owns the pressure decision. Independent assignment
/// options still apply afterward, but competing frontier searches cannot run.
pub fn selected_allocation_recovery(
    selections: &OptimizationPhaseSelections,
) -> Result<Option<AllocationRecoveryRuleCatalogPayload>, AllocationRecoveryRuleCatalogError> {
    let phase = selections
        .require_phase(OptimizationExecutionPhase::AllocationRecovery)
        .map_err(AllocationRecoveryRuleCatalogError::WrongPhase)?;
    let mut dedicated = None;
    let mut runtime = None;
    let mut search = RecoverySearch::default();
    for &selected in phase.as_slice() {
        let entry = ALLOCATION_RECOVERY_RULE_CATALOG
            .iter()
            .find(|entry| entry.optimization() == selected)
            .ok_or(AllocationRecoveryRuleCatalogError::UnsupportedSelection(
                selected,
            ))?;
        let next = *entry.payload();
        match next.rule {
            AllocationRecoveryRule::RuntimeSearch(additional) => {
                runtime = Some(next);
                search.obstruction |= additional.obstruction;
                search.rematerialize |= additional.rematerialize;
                search.simultaneous |= additional.simultaneous;
                search.ipra |= additional.ipra;
                search.cold_call_split |= additional.cold_call_split;
                search.post_coloring_coalescing |= additional.post_coloring_coalescing;
            }
            AllocationRecoveryRule::FixedViewCopies(_)
            | AllocationRecoveryRule::PressureRematerialization { .. } => {
                if dedicated.replace(next).is_some() {
                    return Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition);
                }
            }
        }
    }
    let Some(mut plan) = dedicated.or(runtime) else {
        return Ok(None);
    };
    match &mut plan.rule {
        AllocationRecoveryRule::RuntimeSearch(options) => *options = search,
        AllocationRecoveryRule::PressureRematerialization {
            search: options, ..
        } if !search.has_frontier_search() => *options = search,
        AllocationRecoveryRule::FixedViewCopies(_) if runtime.is_none() => return Ok(Some(plan)),
        AllocationRecoveryRule::FixedViewCopies(_)
        | AllocationRecoveryRule::PressureRematerialization { .. } => {
            return Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition);
        }
    }
    Ok(Some(plan))
}

#[cfg(test)]
mod tests {
    use super::*;
    use optimization_core::OptimizationSelections;

    #[test]
    fn frontier_searches_compose_only_with_each_other() {
        use Optimization::*;
        let select = |rules: &[Optimization]| {
            let requested = OptimizationSelections::new(rules.iter().copied()).unwrap();
            selected_allocation_recovery(
                &requested.project_phase(OptimizationExecutionPhase::AllocationRecovery),
            )
        };
        let plan = select(&[
            SimultaneousObstructionCoverage,
            RematerializationAlternatives,
            AdvancedSpillRecovery,
            InterproceduralRegisterAllocation,
            ColdCallLiveRangeSplitting,
            PostColoringCoalescing,
        ])
        .unwrap()
        .unwrap();
        assert_eq!(
            plan.rule(),
            AllocationRecoveryRule::RuntimeSearch(RecoverySearch {
                obstruction: true,
                rematerialize: true,
                simultaneous: true,
                ipra: true,
                cold_call_split: true,
                post_coloring_coalescing: true,
            })
        );
        let combined = select(&[
            ColdCallLiveRangeSplitting,
            ActiveResidentImmediateU64MultiUseRematerialization,
            PostColoringCoalescing,
        ])
        .unwrap()
        .unwrap();
        assert!(matches!(
            combined.rule(),
            AllocationRecoveryRule::PressureRematerialization { search, .. }
                if search.cold_call_split && search.post_coloring_coalescing
        ));
        assert!(matches!(
            select(&[
                AdvancedSpillRecovery,
                ActiveResidentImmediateU64MultiUseRematerialization,
                SimultaneousObstructionCoverage
            ]),
            Err(AllocationRecoveryRuleCatalogError::UnsupportedComposition)
        ));
    }
}
