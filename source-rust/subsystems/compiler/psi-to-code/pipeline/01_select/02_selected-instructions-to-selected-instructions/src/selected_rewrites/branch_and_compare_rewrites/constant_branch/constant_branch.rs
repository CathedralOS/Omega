pub(crate) mod admission;
pub(crate) mod pair;
pub(crate) fn fold_selected_constant_branch(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    branch: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> (Result<ValidatedConstantBranch, ConstantBranchError>, u64) {
    let mut work = crate::selected_rewrites::rewrites::condition_state::ConditionWork::new(budget);
    let result = admission::admit(
        source,
        function_index,
        branch,
        environment,
        effect_catalog,
        &mut work,
    )
    .map(|admitted| {
        let mut transformed = source.selected_plan().clone();
        transformed.functions[function_index].blocks[admitted.block_index].terminator =
            admission::rewritten(&admitted);
        let changed_machine = transformed.functions[function_index].machine;
        crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
            &mut transformed,
            &[changed_machine],
        );
        sealed!(ValidatedConstantBranch, ConstantBranchReceipt, source, transformed, function_index: function_index, branch: branch)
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

validated_transformed_receipt!(ValidatedConstantBranch, ConstantBranchReceipt);

rewrite_receipt!(ConstantBranchReceipt {
    function_index: usize,
    branch: SelectedInstructionId,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantBranchError {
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

failed_display!(ConstantBranchError, "invalid constant branch fold");
