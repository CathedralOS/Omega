pub(crate) mod admission;
pub(crate) mod pair;
pub(crate) fn fold_selected_copied_call_operand(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    producer: SelectedInstructionId,
    call: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedCopiedCallOperand, CopiedCallOperandError> {
    let admitted = admission::admit(
        source,
        function_index,
        producer,
        call,
        environment,
        effect_catalog,
        budget,
    )?;
    let mut transformed = source.selected_plan().clone();
    transformed.functions[function_index].blocks[admitted.block_index].instructions
        [admitted.position] = admission::rewritten(&admitted);
    let changed_machine = transformed.functions[function_index].machine;
    crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
        &mut transformed,
        &[changed_machine],
    );
    Ok(
        sealed!(ValidatedCopiedCallOperand, CopiedCallOperandReceipt, source, transformed, function_index: function_index, producer: producer, call: call),
    )
}

pub(crate) fn copied_call_operand_measured_steps(
    plan: &SelectedInstructionPlan,
    function: &selected_instructions::SelectedFunction,
    block: &selected_instructions::SelectedBlock,
) -> Result<u64, CopiedCallOperandError> {
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(block.instructions.len())?
                .checked_add(block.instructions.len())
        })
        .ok_or(CopiedCallOperandError::IdentityOverflow)?;
    u64::try_from(steps).map_err(|_| CopiedCallOperandError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{
    PreparedMachineEffectCatalog, SelectedInstructionId, SelectedInstructionPlan,
};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;

validated_transformed_receipt!(ValidatedCopiedCallOperand, CopiedCallOperandReceipt);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CopiedCallOperandReceipt {
    source_selected: Arc<SelectedInstructionPlan>,
    transformed_selected: Arc<SelectedInstructionPlan>,
    function_index: usize,
    producer: SelectedInstructionId,
    call: SelectedInstructionId,
    optimization_unit: OptimizationUnitIdentity,
    work_schedule: WorkScheduleIdentity,
}

impl CopiedCallOperandReceipt {
    receipt_accessor_rows!(ref CopiedCallOperandReceipt {
        function_index: usize,
        producer: SelectedInstructionId,
        call: SelectedInstructionId,
    });
}

receipt_selected_identities!(CopiedCallOperandReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopiedCallOperandError {
    SourceMismatch,
    UnsupportedConsumer,
    UnsupportedProducer,
    UnsupportedUse,
    ConstraintMismatch,
    EffectSurfaceMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(CopiedCallOperandError, "invalid copied call operand fold");
