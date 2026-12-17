pub(crate) mod admission;
pub(crate) fn fold_selected_address(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    site: admission::AddressFoldSite,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedAddressFold, AddressFoldError> {
    let admitted = admission::admit(source, function_index, site, environment, budget)?;
    let mut transformed = source.selected_plan().clone();
    let function = &mut transformed.functions[function_index];
    let rewritten = admission::rewritten(&admitted);
    let access = rewritten.id;
    function.blocks[admitted.block_index].instructions[admitted.consumer_index] = rewritten;
    let changed_machine = function.machine;
    crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
        &mut transformed,
        &[changed_machine],
    );
    Ok(
        sealed!(ValidatedAddressFold, AddressFoldReceipt, source, transformed, function_index: function_index, access: access),
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
) -> Result<u64, AddressFoldError> {
    let largest_block = function
        .blocks
        .iter()
        .map(|block| block.instructions.len())
        .max()
        .unwrap_or(0);
    let steps = admission::rewrite_scan_steps(plan, function)?
        .checked_add(largest_block)
        .and_then(|total| total.checked_add(largest_block))
        .ok_or(AddressFoldError::IdentityOverflow)?;
    u64::try_from(steps).map_err(|_| AddressFoldError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;

validated_transformed_receipt!(ValidatedAddressFold, AddressFoldReceipt);

rewrite_receipt!(AddressFoldReceipt {
    function_index: usize,
    access: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AddressFoldError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedProducer,
    UnsupportedOffset,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(AddressFoldError, "invalid address fold");
