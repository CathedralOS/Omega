pub(crate) mod admission;
pub(crate) mod pair;
pub(crate) fn fold_selected_constant_boolean(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    materialization: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> (Result<ValidatedConstantBoolean, ConstantBooleanError>, u64) {
    let mut work = crate::selected_rewrites::rewrites::condition_state::ConditionWork::new(budget);
    let result = admission::admit(
        source,
        function_index,
        materialization,
        environment,
        effect_catalog,
        &mut work,
    )
    .map(|admitted| {
        let mut transformed = source.selected_plan().clone();
        let function = &mut transformed.functions[function_index];
        function.blocks[admitted.block_index].instructions[admitted.materialization_index] =
            admission::rewritten(&admitted);
        let changed_machine = function.machine;
        crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
            &mut transformed,
            &[changed_machine],
        );
        sealed!(ValidatedConstantBoolean, ConstantBooleanReceipt, source, transformed, function_index: function_index, materialization: materialization)
    });
    (result, work.used())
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

validated_transformed_receipt!(ValidatedConstantBoolean, ConstantBooleanReceipt);

rewrite_receipt!(ConstantBooleanReceipt {
    function_index: usize,
    materialization: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantBooleanError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedUse,
    UnsupportedProducer,
    UnsupportedLiteral,
    ConstraintMismatch,
    EffectSurfaceMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(ConstantBooleanError, "invalid constant boolean fold");
