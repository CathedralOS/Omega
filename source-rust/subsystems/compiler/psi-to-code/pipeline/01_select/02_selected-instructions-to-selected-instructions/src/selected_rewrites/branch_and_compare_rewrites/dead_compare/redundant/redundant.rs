// We remove a flag-publishing compare instruction whose condition flags are
// already guaranteed by an earlier compare that reaches it without clobbering.
// Legality checking lives in `admission::admit`; `super::admission::remove_compare`
// runs the shared budget check, removes the instruction from the plan, and
// invokes our seal closure to build `ValidatedRedundantCompare`.
//
// Any non-overflow `DeadCompareError` from the shared removal helper is
// normalized to `RedundantCompareError::SourceMismatch` here because
// `admission::admit` already reports fine-grained rejection reasons before
// plan mutation begins.

pub(crate) mod admission;
pub(crate) fn remove_redundant_compare(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> (
    Result<ValidatedRedundantCompare, RedundantCompareError>,
    u64,
) {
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

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;

use super::DeadCompareError;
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
