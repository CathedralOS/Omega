// We remove a redundant same-block `CopyI64` instruction whose output virtual
// register is used only later in the same block without intervening writes to
// the input's shared home. `admission::admit` validates legality and budgets
// the scan via `copy_scan`; `admission::apply` rewrites those uses to the copy's
// input, shifts `boundary_settlements`, drops the copy and its output register,
// and redensifies all remaining virtual register IDs. We then invalidate
// selected value ranges for the modified machine and seal `ValidatedCopyRemoval`.

pub(crate) mod admission;
pub(crate) fn remove_selected_copy(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    copy: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedCopyRemoval, CopyRemovalError> {
    let admitted = admission::admit(source, function_index, copy, environment, budget)?;
    let mut transformed = source.selected_plan().clone();
    admission::apply(&admitted, &mut transformed.functions[function_index])?;
    let update = crate::selected_rewrites::rewrites::remove_register_ranges(
        &transformed.contracts,
        admitted.function.machine,
        &mut [admitted.function.virtual_registers[admitted.register_index].id],
    );
    crate::selected_rewrites::rewrites::publish_range_updates(&mut transformed.contracts, update);
    Ok(
        sealed!(ValidatedCopyRemoval, CopyRemovalReceipt, source, transformed, function_index: function_index, copy: copy),
    )
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
) -> Result<u64, CopyRemovalError> {
    let steps = copy_scan(plan, function).ok_or(CopyRemovalError::IdentityOverflow)?;
    u64::try_from(steps).map_err(|_| CopyRemovalError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedFunction, SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;

validated_transformed_receipt!(ValidatedCopyRemoval, CopyRemovalReceipt);

rewrite_receipt!(CopyRemovalReceipt {
    function_index: usize,
    copy: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopyRemovalError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedRegister,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(CopyRemovalError, "invalid copy removal");

pub(crate) fn copy_scan(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
) -> Option<usize> {
    crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            function.blocks.iter().try_fold(total, |total, block| {
                total
                    .checked_add(block.instructions.len())?
                    .checked_add(1)?
                    .checked_add(
                        crate::selected_rewrites::successors::terminator_successors(
                            &block.terminator,
                        )
                        .into_iter()
                        .map(|successor| {
                            successor.bindings.len()
                                + successor.structural_bindings.len()
                                + successor
                                    .structural_case
                                    .as_ref()
                                    .map_or(0, |case| case.payloads.len() + 1)
                        })
                        .sum::<usize>(),
                    )
            })
        })
        .and_then(|total| {
            total
                .checked_add(function.virtual_registers.len())?
                .checked_add(function.local_storage_slots.len())?
                .checked_add(function.memory_accesses.len())?
                .checked_add(function.calls.len())
        })
}
