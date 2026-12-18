// We replace a redundant integer zero- or sign-extension instruction with a
// plain `CopyI64` when `admission::admit` proves its input has a unique
// producer whose output is already normalized to the extension's width (for
// example narrow loads, prior extensions, boolean materializations, or in-range
// literals). We leave the output register intact so downstream copy removal can
// collapse it if local, invalidate selected value ranges for the modified
// machine, and seal `ValidatedRedundantExtension`.

pub(crate) mod admission;
pub(crate) fn remove_selected_redundant_extension(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    extension: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedRedundantExtension, RedundantExtensionError> {
    let admitted = admission::admit(source, function_index, extension, environment, budget)?;
    let mut transformed = source.selected_plan().clone();
    let function = &mut transformed.functions[function_index];
    function.blocks[admitted.block_index].instructions[admitted.extension_index] =
        admission::rewritten(&admitted);
    let changed_machine = function.machine;
    crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
        &mut transformed,
        &[changed_machine],
    );
    Ok(
        sealed!(ValidatedRedundantExtension, RedundantExtensionReceipt, source, transformed, function_index: function_index, extension: extension),
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
) -> Result<u64, RedundantExtensionError> {
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            function.blocks.iter().try_fold(total, |total, block| {
                total.checked_add(block.instructions.len())
            })
        })
        .ok_or(RedundantExtensionError::IdentityOverflow)?;
    u64::try_from(steps).map_err(|_| RedundantExtensionError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;

validated_transformed_receipt!(ValidatedRedundantExtension, RedundantExtensionReceipt);

rewrite_receipt!(RedundantExtensionReceipt {
    function_index: usize,
    extension: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RedundantExtensionError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedProducer,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(
    RedundantExtensionError,
    "invalid redundant-extension removal"
);
