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

#[allow(clippy::too_many_arguments)]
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
    pub(crate) transformed: std::sync::Arc<selected_instructions::SelectedInstructionPlan>,
    pub(crate) applied: usize,
    pub(crate) rewritten_uses: usize,
}
