// Builds the `RegisterHomeReceipt` summarizing a `RegisterHomePlan`'s register
// environment, allocator availability, and function/assignment counts.

use crate::allocation::{RegisterHomePlan, RegisterHomeReceipt};

pub(crate) fn build(plan: &RegisterHomePlan) -> RegisterHomeReceipt {
    RegisterHomeReceipt {
        register_environment: plan.register_environment,
        allocator_availability: plan.allocator_availability,
        function_count: plan.functions.len(),
        assignment_count: plan
            .functions
            .iter()
            .map(|function| function.assignments.len())
            .sum(),
    }
}
