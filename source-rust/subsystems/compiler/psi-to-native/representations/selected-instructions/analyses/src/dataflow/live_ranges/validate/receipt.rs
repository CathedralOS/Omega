use super::{FunctionCounts, count_function};

use crate::{LiveRangeValidationReceipt, ValidatedLiveRanges};
use selected_instructions::LiveRangePlan;

pub fn admit(
    plan: LiveRangePlan,
    carried: &[bool],
    previous_counts: &[FunctionCounts],
) -> ValidatedLiveRanges {
    let function_counts: std::sync::Arc<[FunctionCounts]> = plan
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| match previous_counts.get(index) {
            Some(counts) if carried.get(index) == Some(&true) => *counts,
            _ => count_function(function),
        })
        .collect();
    let receipt = build_receipt(&plan, &function_counts);
    ValidatedLiveRanges {
        plan: plan.into(),
        receipt,
        function_counts,
    }
}

fn build_receipt(
    plan: &LiveRangePlan,
    function_counts: &[FunctionCounts],
) -> LiveRangeValidationReceipt {
    LiveRangeValidationReceipt {
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
        virtual_register_count: function_counts
            .iter()
            .map(|counts| counts.virtual_register_count)
            .sum(),
        virtual_fragment_count: function_counts
            .iter()
            .map(|counts| counts.virtual_fragment_count)
            .sum(),
    }
}
