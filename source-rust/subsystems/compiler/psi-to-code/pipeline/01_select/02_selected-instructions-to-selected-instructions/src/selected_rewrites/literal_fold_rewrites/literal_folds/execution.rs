// Support module for `literal_folds`: runs the fixed-point literal-fold loop,
// reanalyzing only rewritten functions per step, verifying that each applied
// fold strictly reduces the virtual-register count, and enforcing the budget.

use std::sync::Arc;

use selected_instructions::PreparedMachineEffectCatalog;

use super::{OptimizationSelections, OptimizationWorkBudget, ValidatedSelectedAnalysis};
use crate::selected_rewrites::analyses::prepared_machine_effect_catalog;
use crate::selected_rewrites::analyses::{RecoveryReanalysisError, reanalyze_rewritten_functions};
use crate::selected_rewrites::rewrites::fold_selected_incoming_literal;
use crate::selected_rewrites::{
    LiteralFoldPolicy, OptimizedLiteralFoldCustodyError, SelectedProgramView,
    StagedOptimizedAllocationLegality, StagedOptimizedLiteralFoldAttempt,
    StagedOptimizedLiteralFoldStep, StagedSelectedLoweringOptimizationRun,
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
};

use super::accounting::{
    add_usage, applied_action_count, attempt_usage, ensure_selected_lowering_budget,
    selected_lowering_custody_receipt,
};
pub(crate) fn execute_selected_lowering_optimizations(
    source: StagedOptimizedAllocationLegality,
    selections: OptimizationSelections,
    selected_lowering_selections: OptimizationSelections,
    fold_policy: LiteralFoldPolicy,
) -> Result<StagedSelectedLoweringOptimizationRun, OptimizedLiteralFoldCustodyError> {
    let upstream = source.custody();
    let budget = source.budget_per_pass();

    let environment = source.register_environment();
    let effect_catalog =
        prepared_machine_effect_catalog(environment.target(), environment.constraints())
            .map_err(OptimizedLiteralFoldCustodyError::MachineEffects)?;

    let iteration_bound = source.legality().receipt().virtual_register_count();
    let selected = source.selected();
    let mut attempt = build_attempt(selected, &source, &effect_catalog, fold_policy, budget)?;
    let mut previous_measure = iteration_bound;
    let mut steps: Vec<StagedOptimizedLiteralFoldStep> = Vec::new();
    let mut usage = attempt_usage(&attempt);
    ensure_selected_lowering_budget(usage, budget)?;
    loop {
        if attempt.fold.receipt().applied_count() == 0 {
            break;
        }
        if steps.len() >= iteration_bound {
            return Err(
                OptimizedLiteralFoldCustodyError::SelectedLoweringIterationBoundExceeded {
                    bound: iteration_bound,
                },
            );
        }
        let step = match steps.last() {
            Some(previous) => complete_attempt(
                attempt,
                previous.fold(),
                previous.liveness(),
                previous.ranges(),
                previous.legality(),
                &source,
            )?,
            None => complete_attempt(
                attempt,
                selected,
                source.liveness(),
                source.ranges(),
                source.legality(),
                &source,
            )?,
        };
        previous_measure = charge_step_measure(previous_measure, &step)?;
        steps.push(step);
        let previous = steps.last().expect("applied selected-lowering step exists");
        attempt = build_attempt(
            previous.fold(),
            &source,
            &effect_catalog,
            fold_policy,
            budget,
        )?;
        usage = add_usage(usage, attempt_usage(&attempt))?;
        ensure_selected_lowering_budget(usage, budget)?;
    }
    if !Arc::ptr_eq(
        &attempt.fold.plan().source_selected,
        &attempt.fold.plan().transformed_selected,
    ) && attempt.fold.plan().source_selected != attempt.fold.plan().transformed_selected
    {
        return Err(OptimizedLiteralFoldCustodyError::TerminalAttemptApplied);
    }

    let action_count = applied_action_count(&steps)?;
    let custody = selected_lowering_custody_receipt(
        upstream,
        &selections,
        &selected_lowering_selections,
        &source,
        &steps,
        &attempt,
        budget,
        usage,
        iteration_bound,
        action_count,
    );
    Ok(StagedSelectedLoweringOptimizationRun {
        source,
        steps,
        custody,
    })
}

fn build_attempt<S: ValidatedSelectedAnalysis>(
    selected: &S,
    source: &StagedOptimizedAllocationLegality,
    effect_catalog: &PreparedMachineEffectCatalog,
    fold_policy: LiteralFoldPolicy,
    budget: OptimizationWorkBudget,
) -> Result<StagedOptimizedLiteralFoldAttempt, OptimizedLiteralFoldCustodyError> {
    let environment = source.register_environment();
    let fold = fold_selected_incoming_literal(
        selected,
        source.allocator_availability(),
        environment.identity(),
        environment.constraints(),
        &environment.allocation_constraint_keys(),
        effect_catalog,
        fold_policy,
        budget,
    )
    .map_err(OptimizedLiteralFoldCustodyError::Fold)?;
    Ok(StagedOptimizedLiteralFoldAttempt { fold })
}

/// Seals the fold `attempt` made to `previous`, whose validated
/// analyses are `liveness`, `ranges` and `legality`. Only the
/// functions the fold rewrote are reanalyzed.
fn complete_attempt(
    attempt: StagedOptimizedLiteralFoldAttempt,
    previous: &impl SelectedProgramView,
    liveness: &ValidatedLiveness,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    source: &StagedOptimizedAllocationLegality,
) -> Result<StagedOptimizedLiteralFoldStep, OptimizedLiteralFoldCustodyError> {
    let StagedOptimizedLiteralFoldAttempt { fold } = attempt;
    let (liveness, ranges, legality) = reanalyze_rewritten_functions(
        previous,
        liveness,
        ranges,
        legality,
        &fold,
        source.allocator_availability(),
        source.register_environment(),
    )
    .map_err(|error| match error {
        RecoveryReanalysisError::Liveness(error) => {
            OptimizedLiteralFoldCustodyError::Liveness(error)
        }
        RecoveryReanalysisError::Ranges(error) => {
            OptimizedLiteralFoldCustodyError::LiveRanges(error)
        }
        RecoveryReanalysisError::Legality(error) => {
            OptimizedLiteralFoldCustodyError::AllocationLegality(error)
        }
    })?;
    let transition_count = legality.receipt().entry_transition_count();
    if transition_count != 0 {
        return Err(OptimizedLiteralFoldCustodyError::RemainingTransitions {
            count: transition_count,
        });
    }
    Ok(StagedOptimizedLiteralFoldStep {
        fold,
        liveness,
        ranges,
        legality,
    })
}

fn charge_step_measure(
    previous_measure: usize,
    step: &StagedOptimizedLiteralFoldStep,
) -> Result<usize, OptimizedLiteralFoldCustodyError> {
    let current_measure = step.legality.receipt().virtual_register_count();
    let applied = step.fold.receipt().applied_count();
    if previous_measure.checked_sub(applied) != Some(current_measure) {
        return Err(
            OptimizedLiteralFoldCustodyError::SelectedLoweringMeasureMismatch {
                previous: previous_measure,
                applied,
                current: current_measure,
            },
        );
    }
    Ok(current_measure)
}
