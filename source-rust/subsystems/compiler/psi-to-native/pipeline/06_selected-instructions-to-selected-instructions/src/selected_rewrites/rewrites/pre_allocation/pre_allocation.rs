pub(crate) mod catalog;
pub(crate) mod execution;
pub(crate) mod model;

use optimization_core::{
    OptimizationExecutionPhase, OptimizationPhaseSelections, OptimizationSelections,
};

use crate::selected_rewrites::StagedOptimizedAllocationLegality;

pub(crate) use catalog::{
    PRE_ALLOCATION_RULE_CATALOG, PreAllocationRuleCatalogEntry, PreAllocationRuleCatalogError,
};
pub(crate) use execution::validate_pre_allocation_optimization_custody;
pub use model::{
    OptimizedPreAllocationCustodyError, StagedPreAllocationOptimizationCustodyReceipt,
    StagedPreAllocationOptimizationRun,
};
pub(crate) use model::{
    PreAllocationPolicy, StagedOptimizedPreAllocationAttempt,
    StagedOptimizedPreAllocationAttemptReceipt, StagedOptimizedPreAllocationIterationReceipt,
    StagedOptimizedPreAllocationStep, ValidatedPreAllocationTransformation,
};

impl From<PreAllocationRuleCatalogError> for OptimizedPreAllocationCustodyError {
    fn from(error: PreAllocationRuleCatalogError) -> Self {
        match error {
            PreAllocationRuleCatalogError::WrongPhase(_) => Self::SelectionProjectionMismatch,
            PreAllocationRuleCatalogError::MissingSelection => {
                Self::MissingPreAllocationOptimization
            }
            PreAllocationRuleCatalogError::UnsupportedSelection(optimization) => {
                Self::UnsupportedPreAllocationOptimization(optimization)
            }
        }
    }
}

pub(crate) fn resolve_pre_allocation_rules(
    selections: &OptimizationPhaseSelections,
) -> Result<(OptimizationSelections, PreAllocationPolicy), PreAllocationRuleCatalogError> {
    let phase = crate::selected_rewrites::rewrites::required_stage_phase(
        selections,
        OptimizationExecutionPhase::PreAllocation,
        PreAllocationRuleCatalogError::WrongPhase,
        || PreAllocationRuleCatalogError::MissingSelection,
        PreAllocationRuleCatalogError::UnsupportedSelection,
    )?;
    let policy = PRE_ALLOCATION_RULE_CATALOG
        .iter()
        .filter(|entry| phase.contains(entry.optimization()))
        .fold(PreAllocationPolicy::empty(), |policy, entry| {
            policy.union(entry.payload().policy())
        });
    Ok((phase, policy))
}

pub(crate) fn run_pre_allocation_optimizations(
    source: StagedOptimizedAllocationLegality,
) -> Result<StagedPreAllocationOptimizationRun, OptimizedPreAllocationCustodyError> {
    let selections = source.selections().clone();
    let pre_allocation = selections.project_phase(OptimizationExecutionPhase::PreAllocation);
    let (selected, policy) = resolve_pre_allocation_rules(&pre_allocation)?;
    execution::execute_pre_allocation_optimizations(source, selections, selected, policy)
}
