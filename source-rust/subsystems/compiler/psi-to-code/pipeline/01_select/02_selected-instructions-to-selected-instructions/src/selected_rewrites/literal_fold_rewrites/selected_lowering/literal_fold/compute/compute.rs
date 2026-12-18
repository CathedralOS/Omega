// We run one terminal literal-fold pass over a validated selected plan:
// 1. `constraints::select_admitted_pairs` filters the enabled `LiteralFoldPolicy`
//    rules against the target's register constraints and machine effect catalog.
// 2. `functions::derive_function_folds` validates dense IDs, finds single-use
//    `MaterializeI64` -> consumer folds (`actions.rs`), rewrites each matched
//    function and redensifies IDs (`function_rewrite.rs`), and invalidates
//    selected value ranges for changed machines.
// 3. `usage::fold_usage` and `usage::ensure_budget` charge the scan and swapped-
//    condition-flag audits against `OptimizationWorkBudget`.
//
// The returned `(LiteralFoldPlan, Arc<SelectedInstructionPlan>)` is sealed by
// `literal_fold::receipt`.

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
    ValidatedSelectedAnalysis,
};

use constraints::select_admitted_pairs;
use functions::derive_function_folds;
use usage::{ensure_budget, fold_usage};

pub(crate) fn compute_terminal_literal_fold<S: ValidatedSelectedAnalysis>(
    selected: &S,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    effect_catalog: &PreparedMachineEffectCatalog,
    policy: LiteralFoldPolicy,
    budget: OptimizationWorkBudget,
) -> Result<(LiteralFoldPlan, Arc<SelectedInstructionPlan>), LiteralFoldError> {
    let rows = select_admitted_pairs(constraints, selected_keys, policy, effect_catalog)?;
    let (functions, transformed) = derive_function_folds(selected, &rows)?;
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
