pub(crate) mod admission;
pub(crate) fn remove_equivalent_compare(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedEquivalentCompare, EquivalentCompareError> {
    super::admission::remove_compare(
        source,
        function_index,
        compare,
        environment,
        budget,
        admission::admit,
        |error| match error {
            DeadCompareError::IdentityOverflow => EquivalentCompareError::IdentityOverflow,
            DeadCompareError::SourceMismatch
            | DeadCompareError::UnsupportedInstruction
            | DeadCompareError::UnsupportedUse
            | DeadCompareError::ConstraintMismatch
            | DeadCompareError::WorkBudgetExceeded
            | DeadCompareError::ReplayMismatch => EquivalentCompareError::SourceMismatch,
        },
        |source, function_index, compare, proposed| {
            Ok(
                sealed!(ValidatedEquivalentCompare, EquivalentCompareReceipt, source, proposed, function_index: function_index, compare: compare),
            )
        },
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    successors: &[Vec<usize>],
    units: usize,
) -> Result<u64, EquivalentCompareError> {
    let steps = compare_removal_steps(
        plan,
        function,
        successors,
        units,
        |cone| {
            cone.per_unit_base
                .checked_add(
                    cone.elements
                        .checked_mul(cone.function_scan)
                        .and_then(|product| product.checked_mul(4))
                        .ok_or(EquivalentCompareError::IdentityOverflow)?,
                )
                .ok_or(EquivalentCompareError::IdentityOverflow)
        },
        || EquivalentCompareError::IdentityOverflow,
    )?;
    u64::try_from(steps).map_err(|_| EquivalentCompareError::IdentityOverflow)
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

validated_transformed_receipt!(ValidatedEquivalentCompare, EquivalentCompareReceipt);

rewrite_receipt!(EquivalentCompareReceipt {
    function_index: usize,
    compare: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EquivalentCompareError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(EquivalentCompareError, "invalid equivalent-compare removal");
