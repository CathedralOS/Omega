use super::{
    OptimizationSelections, OptimizationWorkBudget, OptimizationWorkUsage,
    RecoveryClassificationPolicy, SpillChoicePolicy,
};
use crate::selected_rewrites::{
    LiteralFoldPolicy, OptimizedLiteralFoldCustodyError, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, StagedOptimizedLiteralFoldAttempt,
    StagedOptimizedLiteralFoldAttemptReceipt, StagedOptimizedLiteralFoldIterationReceipt,
    StagedOptimizedLiteralFoldStep, StagedSelectedLoweringOptimizationCustodyReceipt,
    ValidatedLiteralFold, ValidatedRecoveryClassifications, ValidatedSpillChoices,
};
fn fold_evidence(
    choices: &ValidatedSpillChoices,
    recovery: &ValidatedRecoveryClassifications,
    fold: &ValidatedLiteralFold,
) -> StagedOptimizedLiteralFoldAttemptReceipt {
    StagedOptimizedLiteralFoldAttemptReceipt {
        choice_policy: choices.receipt().policy(),
        choice_usage: choices.receipt().usage(),
        recovery_policy: recovery.receipt().policy(),
        recovery_usage: recovery.receipt().usage(),
        fold_policy: fold.receipt().policy(),
        fold_usage: fold.receipt().usage(),
        applied_count: fold.receipt().applied_count(),
    }
}

pub(crate) fn iteration_receipt(
    step: &StagedOptimizedLiteralFoldStep,
) -> StagedOptimizedLiteralFoldIterationReceipt {
    StagedOptimizedLiteralFoldIterationReceipt {
        evidence: fold_evidence(&step.choices, &step.recovery, &step.fold),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn selected_lowering_custody_receipt(
    source_receipt: StagedOptimizedAllocationLegalityCustodyReceipt,
    selections: &OptimizationSelections,
    selected_lowering_selections: &OptimizationSelections,
    source: &StagedOptimizedAllocationLegality,
    steps: &[StagedOptimizedLiteralFoldStep],
    attempt: &StagedOptimizedLiteralFoldAttempt,
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
    iteration_bound: usize,
    action_count: usize,
) -> StagedSelectedLoweringOptimizationCustodyReceipt {
    StagedSelectedLoweringOptimizationCustodyReceipt {
        source: source_receipt,
        selections: selections.identity(),
        selected_lowering_selections: selected_lowering_selections.identity(),
        budget,
        usage,
        iteration_bound,
        action_count,
        initial_virtual_register_count: source.legality().receipt().virtual_register_count(),
        iterations: steps.iter().map(iteration_receipt).collect(),
        attempt: fold_evidence(&attempt.choices, &attempt.recovery, &attempt.fold),
        final_virtual_register_count: steps
            .last()
            .map(|step| step.legality.receipt().virtual_register_count())
            .unwrap_or_else(|| source.legality().receipt().virtual_register_count()),
    }
}

pub(crate) fn step_usage(
    step: &StagedOptimizedLiteralFoldStep,
) -> Result<OptimizationWorkUsage, OptimizedLiteralFoldCustodyError> {
    let choices_and_recovery = add_usage(
        step.choices.receipt().usage(),
        step.recovery.receipt().usage(),
    )?;
    add_usage(choices_and_recovery, step.fold.receipt().usage())
}

pub(crate) fn applied_action_count(
    steps: &[StagedOptimizedLiteralFoldStep],
) -> Result<usize, OptimizedLiteralFoldCustodyError> {
    steps.iter().try_fold(0_usize, |count, step| {
        count
            .checked_add(step.fold.receipt().applied_count())
            .ok_or(OptimizedLiteralFoldCustodyError::WorkOverflow)
    })
}

pub(crate) fn attempt_usage(
    attempt: &StagedOptimizedLiteralFoldAttempt,
) -> Result<OptimizationWorkUsage, OptimizedLiteralFoldCustodyError> {
    let choices_and_recovery = add_usage(
        attempt.choices.receipt().usage(),
        attempt.recovery.receipt().usage(),
    )?;
    add_usage(choices_and_recovery, attempt.fold.receipt().usage())
}

pub(crate) fn add_usage(
    left: OptimizationWorkUsage,
    right: OptimizationWorkUsage,
) -> Result<OptimizationWorkUsage, OptimizedLiteralFoldCustodyError> {
    crate::selected_rewrites::work_accounting::combine(left, right)
        .map_err(|_| OptimizedLiteralFoldCustodyError::WorkOverflow)
}

pub(crate) fn ensure_selected_lowering_budget(
    usage: OptimizationWorkUsage,
    budget: OptimizationWorkBudget,
) -> Result<(), OptimizedLiteralFoldCustodyError> {
    crate::selected_rewrites::work_accounting::admit(usage, budget, |required, budget| {
        OptimizedLiteralFoldCustodyError::SelectedLoweringBudgetExceeded { required, budget }
    })
}

pub(crate) fn validate_selected_lowering_policies(
    choices: &ValidatedSpillChoices,
    recovery: &ValidatedRecoveryClassifications,
    fold: &ValidatedLiteralFold,
    budget: OptimizationWorkBudget,
    fold_policy: LiteralFoldPolicy,
) -> Result<(), OptimizedLiteralFoldCustodyError> {
    if choices.receipt().policy() != SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1
        || recovery.receipt().policy()
            != RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1
        || fold.receipt().policy() != fold_policy
        || choices.plan().budget != budget
        || recovery.plan().budget != budget
        || fold.plan().budget != budget
    {
        return Err(OptimizedLiteralFoldCustodyError::SelectionProjectionMismatch);
    }
    Ok(())
}
