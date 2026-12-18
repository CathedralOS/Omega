// Binds a `PressureRematerializationReceipt` from a computed plan and its action counts.

use crate::allocation::{PressureRematerializationPlan, PressureRematerializationReceipt};

pub(crate) fn bind(
    plan: &PressureRematerializationPlan,
    function_count: usize,
    applied_count: usize,
    rewritten_use_count: usize,
) -> PressureRematerializationReceipt {
    PressureRematerializationReceipt {
        register_environment: plan.register_environment,
        allocator_availability: plan.allocator_availability,
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
        policy: plan.policy,
        usage: plan.usage,
        function_count,
        applied_count,
        rewritten_use_count,
    }
}
