// Entry point for the `PreAllocation` selected-instruction optimization phase. We project
// the caller's `OptimizationSelections` to `PreAllocation`, resolve the active
// `PreAllocationPolicy` from `PRE_ALLOCATION_RULE_CATALOG` (`catalog.rs`), and hand
// custody to `execution::execute_pre_allocation_optimizations`, which iterates a
// deterministic `CandidateFrontier` until every remaining site is declined under the
// function's latest revision.

// Each committed rewrite must strictly decrease `ProgressMeasure` (`progress_measure.rs`)
// and pass incremental liveness, live-range, and allocation-legality reanalysis before
// advancing the run. `model.rs` holds the transformation enum, step records, custody
// receipts, and error surface consumed by the stage driver.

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
