use super::{
    OptimizationSelections, OptimizationWorkBudget, OptimizationWorkUsage,
    RecoveryClassificationPolicy, SpillChoicePolicy, ValidatedSelectedAnalysis,
};
use crate::selected_rewrites::analyses::prepared_machine_effect_catalog;
use crate::selected_rewrites::analyses::{RecoveryReanalysisError, reanalyze_rewritten_functions};
use crate::selected_rewrites::rewrites::fold_selected_incoming_literal;
use crate::selected_rewrites::{
    LiteralFoldPolicy, OptimizedLiteralFoldCustodyError, SelectedProgramView,
    StagedOptimizedAllocationLegality, StagedOptimizedLiteralFoldAttempt,
    StagedOptimizedLiteralFoldStep, StagedSelectedLoweringOptimizationCustodyReceipt,
    StagedSelectedLoweringOptimizationRun, ValidatedAllocationLegality, ValidatedLiveRanges,
    ValidatedLiveness,
};
use crate::selected_rewrites::{
    choose_spill_victims, classify_pressure_recovery, resolve_selected_lowering_rules,
};

use super::accounting::{
    add_usage, applied_action_count, attempt_usage, ensure_selected_lowering_budget,
    selected_lowering_custody_receipt, step_usage, validate_selected_lowering_policies,
};
pub(crate) fn execute_selected_lowering_optimizations(
    source: StagedOptimizedAllocationLegality,
    selections: OptimizationSelections,
    selected_lowering_selections: OptimizationSelections,
    fold_policy: LiteralFoldPolicy,
) -> Result<StagedSelectedLoweringOptimizationRun, OptimizedLiteralFoldCustodyError> {
    let upstream = source.custody();
    let budget = source.budget_per_pass();

    let choice_policy = SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1;
    let recovery_policy = RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1;
    let iteration_bound = source.legality().receipt().virtual_register_count();
    let selected = source.selected();
    let mut attempt = build_attempt(
        selected,
        source.ranges(),
        source.legality(),
        &source,
        choice_policy,
        recovery_policy,
        fold_policy,
        budget,
    )?;
    let mut previous_measure = iteration_bound;
    let mut steps: Vec<StagedOptimizedLiteralFoldStep> = Vec::new();
    let mut usage = attempt_usage(&attempt)?;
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
            previous.ranges(),
            previous.legality(),
            &source,
            choice_policy,
            recovery_policy,
            fold_policy,
            budget,
        )?;
        usage = add_usage(usage, attempt_usage(&attempt)?)?;
        ensure_selected_lowering_budget(usage, budget)?;
    }
    if attempt.fold.plan().source_selected != attempt.fold.plan().transformed_selected {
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
        selections,
        selected_lowering_selections,
        steps,
        attempt,
        custody,
    })
}

pub(crate) fn validate_selected_lowering_optimization_custody(
    run: &StagedSelectedLoweringOptimizationRun,
) -> Result<StagedSelectedLoweringOptimizationCustodyReceipt, OptimizedLiteralFoldCustodyError> {
    let upstream = run.source.custody();
    let expected_budget = run.source.budget_per_pass();
    let selected_lowering = run
        .selections
        .project_phase(optimization_core::OptimizationExecutionPhase::SelectedLowering);
    let (projected, fold_policy) = resolve_selected_lowering_rules(&selected_lowering)?;
    if run.selections != *run.source.selections()
        || run.custody.selections != run.source.selections().identity()
        || run.custody.budget != expected_budget
        || projected != run.selected_lowering_selections
    {
        return Err(OptimizedLiteralFoldCustodyError::SelectionProjectionMismatch);
    }
    for step in &run.steps {
        validate_selected_lowering_policies(
            step.choices(),
            step.recovery(),
            step.fold(),
            expected_budget,
            fold_policy,
        )?;
    }
    validate_selected_lowering_policies(
        run.attempt.choices(),
        run.attempt.recovery(),
        run.attempt.fold(),
        expected_budget,
        fold_policy,
    )?;
    let selected = run.source.selected();
    let mut replayed = Vec::with_capacity(run.steps.len());
    if let Some(first) = run.steps.first() {
        replayed.push(replay_step(
            0,
            selected,
            run.source.liveness(),
            run.source.ranges(),
            run.source.legality(),
            &run.source,
            first,
        )?);
        for step_index in 1..run.steps.len() {
            let previous = replayed.last().expect("first replayed step exists");
            replayed.push(replay_step(
                step_index,
                previous.fold(),
                previous.liveness(),
                previous.ranges(),
                previous.legality(),
                &run.source,
                &run.steps[step_index],
            )?);
        }
    }
    let terminal = match replayed.last() {
        Some(previous) => build_attempt(
            previous.fold(),
            previous.ranges(),
            previous.legality(),
            &run.source,
            SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1,
            RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1,
            fold_policy,
            expected_budget,
        )?,
        None => build_attempt(
            selected,
            run.source.ranges(),
            run.source.legality(),
            &run.source,
            SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1,
            RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1,
            fold_policy,
            expected_budget,
        )?,
    };
    if terminal.fold.receipt().applied_count() != 0
        || terminal.fold.plan().source_selected != terminal.fold.plan().transformed_selected
    {
        return Err(OptimizedLiteralFoldCustodyError::TerminalAttemptApplied);
    }
    let mut previous_measure = run.source.legality().receipt().virtual_register_count();
    for step in &replayed {
        previous_measure = charge_step_measure(previous_measure, step)?;
    }
    let mut usage = OptimizationWorkUsage::default();
    for step in &replayed {
        usage = add_usage(usage, step_usage(step)?)?;
    }
    usage = add_usage(usage, attempt_usage(&terminal)?)?;
    ensure_selected_lowering_budget(usage, expected_budget)?;
    let action_count = applied_action_count(&replayed)?;
    let receipt = selected_lowering_custody_receipt(
        upstream,
        &run.selections,
        &run.selected_lowering_selections,
        &run.source,
        &replayed,
        &terminal,
        expected_budget,
        usage,
        run.source.legality().receipt().virtual_register_count(),
        action_count,
    );
    if replayed != run.steps || terminal != run.attempt || receipt != run.custody {
        return Err(OptimizedLiteralFoldCustodyError::StepMismatch { step: 0 });
    }
    Ok(receipt)
}

#[allow(clippy::too_many_arguments)]
fn build_step<S: ValidatedSelectedAnalysis>(
    selected: &S,
    liveness: &ValidatedLiveness,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    source: &StagedOptimizedAllocationLegality,
    choice_policy: SpillChoicePolicy,
    recovery_policy: RecoveryClassificationPolicy,
    fold_policy: LiteralFoldPolicy,
    budget: OptimizationWorkBudget,
) -> Result<StagedOptimizedLiteralFoldStep, OptimizedLiteralFoldCustodyError> {
    let attempt = build_attempt(
        selected,
        ranges,
        legality,
        source,
        choice_policy,
        recovery_policy,
        fold_policy,
        budget,
    )?;
    if attempt.fold.receipt().applied_count() == 0 {
        return Err(OptimizedLiteralFoldCustodyError::NoAppliedFold);
    }
    complete_attempt(attempt, selected, liveness, ranges, legality, source)
}

#[allow(clippy::too_many_arguments)]
fn build_attempt<S: ValidatedSelectedAnalysis>(
    selected: &S,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    source: &StagedOptimizedAllocationLegality,
    choice_policy: SpillChoicePolicy,
    recovery_policy: RecoveryClassificationPolicy,
    fold_policy: LiteralFoldPolicy,
    budget: OptimizationWorkBudget,
) -> Result<StagedOptimizedLiteralFoldAttempt, OptimizedLiteralFoldCustodyError> {
    let environment = source.register_environment();
    let choices = choose_spill_victims(
        legality,
        ranges,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        choice_policy,
        budget,
    )
    .map_err(OptimizedLiteralFoldCustodyError::SpillChoice)?;
    let recovery = classify_pressure_recovery(
        selected,
        ranges,
        legality,
        &choices,
        recovery_policy,
        budget,
    )
    .map_err(OptimizedLiteralFoldCustodyError::RecoveryClassification)?;
    let effect_catalog =
        prepared_machine_effect_catalog(environment.target(), environment.constraints())
            .map_err(OptimizedLiteralFoldCustodyError::MachineEffects)?;
    let fold = fold_selected_incoming_literal(
        selected,
        &recovery,
        source.allocator_availability(),
        environment.identity(),
        environment.constraints(),
        &environment.allocation_constraint_keys(),
        &effect_catalog,
        fold_policy,
        budget,
    )
    .map_err(OptimizedLiteralFoldCustodyError::Fold)?;
    Ok(StagedOptimizedLiteralFoldAttempt {
        choices,
        recovery,
        fold,
    })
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
    let StagedOptimizedLiteralFoldAttempt {
        choices,
        recovery,
        fold,
    } = attempt;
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
        choices,
        recovery,
        fold,
        liveness,
        ranges,
        legality,
    })
}

fn replay_step<S: ValidatedSelectedAnalysis>(
    step_index: usize,
    selected: &S,
    liveness: &ValidatedLiveness,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    source: &StagedOptimizedAllocationLegality,
    expected: &StagedOptimizedLiteralFoldStep,
) -> Result<StagedOptimizedLiteralFoldStep, OptimizedLiteralFoldCustodyError> {
    let replayed = build_step(
        selected,
        liveness,
        ranges,
        legality,
        source,
        expected.choices.receipt().policy(),
        expected.recovery.receipt().policy(),
        expected.fold.receipt().policy(),
        expected.fold.plan().budget,
    )?;
    if replayed != *expected {
        return Err(OptimizedLiteralFoldCustodyError::StepMismatch { step: step_index });
    }
    Ok(replayed)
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
