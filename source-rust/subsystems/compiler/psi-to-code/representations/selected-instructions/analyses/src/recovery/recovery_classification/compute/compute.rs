// Validates shared input roots and policy, checks work-budget usage, and
// collects per-function recovery classifications into `RecoveryClassificationPlan`.

mod function_classification;
mod immediate_eligibility;
mod work_usage;

use optimization_core::OptimizationWorkBudget;

use crate::{
    RecoveryClassificationError, SelectedProgramView, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedSpillChoices,
};
use register_homes::{RecoveryClassificationPlan, RecoveryClassificationPolicy};

pub(crate) fn compute_terminal_recovery_classifications<S: SelectedProgramView>(
    selected: &S,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    spill_choices: &ValidatedSpillChoices,
    policy: RecoveryClassificationPolicy,
    budget: OptimizationWorkBudget,
) -> Result<RecoveryClassificationPlan, RecoveryClassificationError> {
    validate_roots(selected, ranges, legality, spill_choices)?;
    if policy != RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1 {
        return Err(RecoveryClassificationError::UnsupportedPolicy);
    }
    let usage = work_usage::required(selected, ranges, spill_choices, budget)?;
    let functions = selected
        .selected_plan()
        .functions
        .iter()
        .zip(&ranges.plan().functions)
        .zip(&legality.plan().functions)
        .zip(&spill_choices.plan().functions)
        .enumerate()
        .map(|(function, (((selected, ranges), legality), choices))| {
            function_classification::classify(function, selected, ranges, legality, choices)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(RecoveryClassificationPlan {
        selected: selected.shared_selected_plan(),
        register_environment: legality.receipt().register_environment(),
        allocator_availability: legality.receipt().allocator_availability(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        policy,
        budget,
        usage,
        functions,
    })
}

fn validate_roots(
    selected: &impl SelectedProgramView,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    spill_choices: &ValidatedSpillChoices,
) -> Result<(), RecoveryClassificationError> {
    let selected_shared = selected.shared_selected_plan();
    let fn_len = selected.selected_plan().functions.len();
    if ranges.receipt().optimization_unit() != selected.optimization_unit_identity()
        || ranges.receipt().work_schedule() != selected.work_schedule_identity()
        || spill_choices.receipt().allocator_availability()
            != legality.receipt().allocator_availability()
        || spill_choices.receipt().register_environment()
            != legality.receipt().register_environment()
        || fn_len != ranges.plan().functions.len()
        || fn_len != legality.plan().functions.len()
        || fn_len != spill_choices.plan().functions.len()
        || (!std::sync::Arc::ptr_eq(&ranges.plan().selected, &selected_shared)
            && *ranges.plan().selected != *selected.selected_plan())
        || (!std::sync::Arc::ptr_eq(&legality.plan().selected, &ranges.plan().selected)
            && legality.plan().selected != ranges.plan().selected)
        || (!std::sync::Arc::ptr_eq(&spill_choices.plan().selected, &ranges.plan().selected)
            && spill_choices.plan().selected != ranges.plan().selected)
    {
        return Err(RecoveryClassificationError::RootMismatch);
    }
    Ok(())
}
