// Block-local displacement folding for selected memory instructions. When a
// load, store, packed load/store, or `AddressOffset` consumes a pointer
// produced by an earlier `AddressOffset` in the same block, we check that the
// base register is never overwritten between producer and consumer, add the two
// byte offsets without overflow, and verify target encoding limits (12-bit
// scaled immediate on AArch64; signed 32-bit displacement on x86-64). If
// admitted under the work budget, `fold_selected_address` rewrites the consumer
// in place to read the base register directly with the combined displacement,
// invalidates cached selected value ranges for that machine, and seals a
// `ValidatedAddressFold` receipt.
//
// Scope boundary: this pass only folds within a single basic block from the
// nearest `AddressOffset` producer and leaves the producer instruction in place
// (dead-code elimination removes it if unused). Non-x86-64/AArch64 targets
// reject all folds in `admission::admitted_offset`.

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
