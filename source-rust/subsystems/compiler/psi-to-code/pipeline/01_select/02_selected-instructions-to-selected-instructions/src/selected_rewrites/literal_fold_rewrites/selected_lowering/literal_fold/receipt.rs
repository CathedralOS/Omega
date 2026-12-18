// Packages a completed `LiteralFoldPlan` and its rewritten `SelectedInstructionPlan`
// into a `ValidatedLiteralFold` with its custody receipt.

use selected_instructions::SelectedInstructionPlan;
use std::sync::Arc;

use crate::selected_rewrites::{
    LiteralFoldPlan, LiteralFoldValidationReceipt, ValidatedLiteralFold,
};

pub(crate) fn admit_literal_fold(
    plan: LiteralFoldPlan,
    transformed: Arc<SelectedInstructionPlan>,
    applied_count: usize,
) -> ValidatedLiteralFold {
    let receipt = LiteralFoldValidationReceipt {
        register_environment: plan.register_environment,
        allocator_availability: plan.allocator_availability,
        machine_effect_catalog: plan.machine_effect_catalog,
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
        policy: plan.policy,
        usage: plan.usage,
        function_count: transformed.functions.len(),
        applied_count,
    };
    ValidatedLiteralFold {
        plan,
        transformed,
        receipt,
    }
}
