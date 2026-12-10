pub(crate) mod admission;
pub(crate) mod pair;
pub(crate) fn fold_selected_constant_boolean(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    materialization: SelectedInstructionId,
    environment: &ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedConstantBoolean, ConstantBooleanError> {
    let admitted = admission::admit(
        source,
        function_index,
        materialization,
        environment,
        effect_catalog,
        budget,
    )?;
    let mut transformed = source.selected_plan().clone();
    let function = &mut transformed.functions[function_index];
    function.blocks[admitted.block_index].instructions[admitted.materialization_index] =
        admission::rewritten(&admitted);
    Ok(
        sealed!(ValidatedConstantBoolean, ConstantBooleanReceipt, source, transformed, function_index: function_index, materialization: materialization),
    )
}

pub(crate) fn surface_sizes(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(usize, usize), ConstantBooleanError> {
    let keys = environment.selected_keys();
    let mut flag_universe: Vec<RegisterUnitId> = Vec::new();
    for key in [
        keys.compare_i64,
        keys.compare_i64_immediate,
        keys.compare_i64_zero,
    ] {
        for &unit in &environment
            .constraint(key)
            .ok_or(ConstantBooleanError::ConstraintMismatch)?
            .implicit_defs
        {
            if !flag_universe.contains(&unit) {
                flag_universe.push(unit);
            }
        }
    }
    let materialize_row = environment
        .constraint(
            keys.for_semantic(MachineSemanticKind::MaterializeI64)
                .ok_or(ConstantBooleanError::ConstraintMismatch)?,
        )
        .ok_or(ConstantBooleanError::ConstraintMismatch)?;
    let mut materialize_surface: Vec<RegisterUnitId> = Vec::new();
    for &unit in materialize_row
        .implicit_uses
        .iter()
        .chain(materialize_row.implicit_defs.iter())
        .chain(materialize_row.clobbers.iter())
    {
        if !materialize_surface.contains(&unit) {
            materialize_surface.push(unit);
        }
    }
    Ok((flag_universe.len(), materialize_surface.len()))
}

pub(crate) fn measured_steps(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    successors: &[Vec<usize>],
    implicit_uses: usize,
    flag_universe: usize,
    materialize_surface: usize,
    producer_defs: usize,
) -> Result<u64, ConstantBooleanError> {
    let steps = crate::selected_rewrites::rewrites::constant_fold_steps(
        plan,
        function,
        successors,
        implicit_uses,
        flag_universe,
        materialize_surface,
        producer_defs,
        || ConstantBooleanError::IdentityOverflow,
    )?;
    u64::try_from(steps).map_err(|_| ConstantBooleanError::IdentityOverflow)
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterUnitId;
use selected_instructions::{
    MachineSemanticKind, PreparedMachineEffectCatalog, SelectedFunction, SelectedInstructionId,
    SelectedInstructionPlan,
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
