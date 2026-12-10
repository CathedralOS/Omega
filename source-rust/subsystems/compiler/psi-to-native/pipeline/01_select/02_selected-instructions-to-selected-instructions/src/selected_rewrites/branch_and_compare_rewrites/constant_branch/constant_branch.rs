pub(crate) mod admission;
pub(crate) mod pair;
pub(crate) fn fold_selected_constant_branch(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    branch: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedConstantBranch, ConstantBranchError> {
    let admitted = admission::admit(
        source,
        function_index,
        branch,
        environment,
        effect_catalog,
        budget,
    )?;
    let mut transformed = source.selected_plan().clone();
    transformed.functions[function_index].blocks[admitted.block_index].terminator =
        admission::rewritten(&admitted);
    Ok(
        sealed!(ValidatedConstantBranch, ConstantBranchReceipt, source, transformed, function_index: function_index, branch: branch),
    )
}

pub(crate) fn surface_sizes(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(usize, usize), ConstantBranchError> {
    let keys = environment.selected_keys();
    let mut flag_universe: Vec<RegisterUnitId> = Vec::new();
    for key in [
        keys.compare_i64,
        keys.compare_i64_immediate,
        keys.compare_i64_zero,
    ] {
        for &unit in &environment
            .constraint(key)
            .ok_or(ConstantBranchError::ConstraintMismatch)?
            .implicit_defs
        {
            if !flag_universe.contains(&unit) {
                flag_universe.push(unit);
            }
        }
    }
    let jump_row = environment
        .constraint(keys.jump)
        .ok_or(ConstantBranchError::ConstraintMismatch)?;
    let mut jump_surface: Vec<RegisterUnitId> = Vec::new();
    for &unit in jump_row
        .implicit_uses
        .iter()
        .chain(jump_row.implicit_defs.iter())
        .chain(jump_row.clobbers.iter())
    {
        if !jump_surface.contains(&unit) {
            jump_surface.push(unit);
        }
    }
    Ok((flag_universe.len(), jump_surface.len()))
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    successors: &[Vec<usize>],
    implicit_uses: usize,
    flag_universe: usize,
    jump_surface: usize,
    compare_defs: usize,
) -> Result<u64, ConstantBranchError> {
    let steps = crate::selected_rewrites::rewrites::constant_fold_steps(
        plan,
        function,
        successors,
        implicit_uses,
        flag_universe,
        jump_surface,
        compare_defs,
        || ConstantBranchError::IdentityOverflow,
    )?;
    u64::try_from(steps).map_err(|_| ConstantBranchError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterUnitId;
use selected_instructions::{
    PreparedMachineEffectCatalog, SelectedFunction, SelectedInstructionId, SelectedInstructionPlan,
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
