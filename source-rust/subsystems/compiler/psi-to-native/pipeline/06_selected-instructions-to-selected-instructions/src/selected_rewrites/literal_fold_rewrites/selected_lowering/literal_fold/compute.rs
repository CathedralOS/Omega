pub(crate) mod actions;
pub(crate) mod constraints;
pub(crate) mod function_rewrite;
pub(crate) mod functions;
pub(crate) mod usage;

use optimization_core::OptimizationWorkBudget;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity,
};
use selected_instructions::{PreparedMachineEffectCatalog, SelectedInstructionPlan};
use std::sync::Arc;

use crate::selected_rewrites::{
    LiteralFoldError, LiteralFoldPlan, LiteralFoldPolicy, ValidatedAllocatorAvailability,
    ValidatedRecoveryClassifications, ValidatedSelectedAnalysis,
};

use constraints::select_admitted_pairs;
use functions::derive_function_folds;
use usage::{ensure_budget, fold_usage};

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_terminal_literal_fold<S: ValidatedSelectedAnalysis>(
    selected: &S,
    recovery: &ValidatedRecoveryClassifications,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    effect_catalog: &PreparedMachineEffectCatalog,
    policy: LiteralFoldPolicy,
    budget: OptimizationWorkBudget,
) -> Result<(LiteralFoldPlan, Arc<SelectedInstructionPlan>), LiteralFoldError> {
    let rows = select_admitted_pairs(constraints, selected_keys, policy, effect_catalog)?;
    let (functions, transformed) = derive_function_folds(selected, recovery, &rows)?;
    let usage = fold_usage(selected, &functions, &rows)?;
    ensure_budget(usage, budget)?;

    let transformed = Arc::new(transformed);
    let plan = LiteralFoldPlan {
        source_selected: selected.shared_selected_plan(),
        register_environment,
        allocator_availability: availability.receipt().identity(),
        machine_effect_catalog: effect_catalog.identity(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        policy,
        budget,
        usage,
        functions,
        transformed_selected: Arc::clone(&transformed),
    };
    Ok((plan, transformed))
}
