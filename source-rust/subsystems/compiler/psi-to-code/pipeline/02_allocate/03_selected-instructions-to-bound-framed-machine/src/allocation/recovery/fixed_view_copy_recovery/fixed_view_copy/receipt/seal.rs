// Packages a `FixedViewCopyPlan` together with its `FixedViewCopyReceipt` capturing input identities, policy, work usage, and counts.

use selected_instructions::SelectedProgram;

use crate::allocation::{FixedViewCopyPlan, FixedViewCopyReceipt, MaterializedFixedViewCopies};

pub(crate) fn seal_copies(
    selected: &SelectedProgram,
    plan: FixedViewCopyPlan,
) -> MaterializedFixedViewCopies {
    let receipt = FixedViewCopyReceipt {
        register_environment: plan.register_environment,
        allocator_availability: plan.allocator_availability,
        optimization_unit: selected.optimization_unit(),
        work_schedule: selected.work_schedule(),
        policy: plan.policy,
        usage: plan.usage,
        function_count: plan.transformed.functions.len(),
        copy_count: plan.copies.len(),
    };
    MaterializedFixedViewCopies { plan, receipt }
}
