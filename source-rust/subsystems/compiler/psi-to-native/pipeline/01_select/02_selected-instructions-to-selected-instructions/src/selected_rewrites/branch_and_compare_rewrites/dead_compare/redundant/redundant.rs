pub(crate) mod admission;
pub(crate) fn remove_redundant_compare(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedRedundantCompare, RedundantCompareError> {
    super::admission::remove_compare(
        source,
        function_index,
        compare,
        environment,
        budget,
        admission::admit,
        |error| match error {
            DeadCompareError::IdentityOverflow => RedundantCompareError::IdentityOverflow,
            DeadCompareError::SourceMismatch
            | DeadCompareError::UnsupportedInstruction
            | DeadCompareError::UnsupportedUse
            | DeadCompareError::ConstraintMismatch
            | DeadCompareError::WorkBudgetExceeded
            | DeadCompareError::ReplayMismatch => RedundantCompareError::SourceMismatch,
        },
        |source, function_index, compare, proposed| {
            Ok(
                sealed!(ValidatedRedundantCompare, RedundantCompareReceipt, source, proposed, function_index: function_index, compare: compare),
            )
        },
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    successors: &[Vec<usize>],
    units: usize,
) -> Result<u64, RedundantCompareError> {
    let steps = compare_removal_steps(
        plan,
        function,
        successors,
        units,
        |cone| Ok(cone.per_unit_base),
        || RedundantCompareError::IdentityOverflow,
    )?;
    u64::try_from(steps).map_err(|_| RedundantCompareError::IdentityOverflow)
}

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;

use super::DeadCompareError;
use super::admission::compare_removal_steps;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;

validated_transformed_receipt!(ValidatedRedundantCompare, RedundantCompareReceipt);

rewrite_receipt!(RedundantCompareReceipt {
    function_index: usize,
    compare: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RedundantCompareError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(RedundantCompareError, "invalid redundant-compare removal");
