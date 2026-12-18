// Value-equivalent compare removal. `remove_equivalent_compare` delegates to
// `dead_compare::admission::remove_compare` with `admission::admit`, which
// proves that every reaching flag producer compares the same 64-bit left/right
// values (either the same untouched virtual registers or matching materialized
// literals across `CompareI64`, `CompareI64Immediate`, and `CompareI64Zero`)
// and seals a `ValidatedEquivalentCompare` receipt.

pub(crate) mod admission;
pub(crate) fn remove_equivalent_compare(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> (
    Result<ValidatedEquivalentCompare, EquivalentCompareError>,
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

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;

use super::DeadCompareError;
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
