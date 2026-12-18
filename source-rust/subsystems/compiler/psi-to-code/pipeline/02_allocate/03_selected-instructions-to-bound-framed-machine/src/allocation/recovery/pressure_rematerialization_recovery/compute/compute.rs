// Computes a terminal pressure-rematerialization plan and its transformed `SelectedInstructionPlan`.
//
// We first validate the target's `MaterializeI64` constraint row via
// `materialize_constraint::select`, then walk every function in lockstep across
// the selected plan, live ranges, and recovery classifications (`build_functions`)
// to derive and apply each eligible rematerialization action. Finally, we count
// applied actions and rewritten uses, check the resulting work usage against
// `budget`, and share the transformed plan via `Arc` between the plan and output.

// Scope boundary: this module computes and budget-checks the rewrite only;
// sealing the public `PressureRematerializationReceipt` lives in the parent
// `pressure_rematerialization_recovery` anchor.

pub(crate) mod application;
pub(crate) mod candidate_action;
pub(crate) mod function_plans;
pub(crate) mod materialize_constraint;
pub(crate) mod selected_structure;
pub(crate) mod work;

use optimization_core::OptimizationWorkBudget;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity,
};

use crate::allocation::{
    PressureRematerializationError, PressureRematerializationPlan, PressureRematerializationPolicy,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedRecoveryClassifications,
    ValidatedSelectedAnalysis,
};

pub(crate) use function_plans::build_functions;

pub(crate) fn compute_terminal_pressure_rematerialization<S: ValidatedSelectedAnalysis>(
    selected: &S,
    ranges: &ValidatedLiveRanges,
    recovery: &ValidatedRecoveryClassifications,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: PressureRematerializationPolicy,
    budget: OptimizationWorkBudget,
) -> Result<ComputedPressureRematerialization, PressureRematerializationError> {
    let materialize = materialize_constraint::select(constraints, selected_keys)?;
    let (functions, transformed) = build_functions(
        selected.selected_plan(),
        ranges.plan(),
        recovery.plan(),
        materialize,
        policy,
    )?;
    let (applied, rewritten_uses) = work::action_counts(&functions)?;
    let usage = work::required_usage(selected.selected_plan(), applied, rewritten_uses)?;
    work::ensure_budget(usage, budget)?;

    let transformed = std::sync::Arc::new(transformed);
    let plan = PressureRematerializationPlan {
        source_selected: selected.shared_selected_plan(),
        register_environment,
        allocator_availability: availability.receipt().identity(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        policy,
        budget,
        usage,
        functions,
        transformed_selected: std::sync::Arc::clone(&transformed),
    };
    Ok(ComputedPressureRematerialization {
        plan,
        transformed,
        applied,
        rewritten_uses,
    })
}

pub(crate) struct ComputedPressureRematerialization {
    pub(crate) plan: PressureRematerializationPlan,
    pub(crate) transformed: std::sync::Arc<selected_instructions::SelectedInstructionPlan>, // Same `Arc` stored in `plan.transformed_selected`.
    pub(crate) applied: usize, // Count of functions that received an action (>= 1).
    pub(crate) rewritten_uses: usize, // Total rewritten use operands across all actions.
}
