// Seals a `LiveRangePlan` into `ValidatedLiveRanges`, reusing cached `FunctionCounts` for carried functions to emit `LiveRangeValidationReceipt`.

use super::{FunctionCounts, count_function};

use crate::{LiveRangeValidationReceipt, ValidatedLiveRanges};
use selected_instructions::LiveRangePlan;

pub fn admit(
    plan: LiveRangePlan,
    carried: &[bool],
    previous_counts: &[FunctionCounts],
) -> ValidatedLiveRanges {
    let mut virtual_register_count = 0usize;
    let mut virtual_fragment_count = 0usize;
    let mut function_counts = Vec::with_capacity(plan.functions.len());
    for (index, function) in plan.functions.iter().enumerate() {
        let counts = match previous_counts.get(index) {
            Some(counts) if carried.get(index) == Some(&true) => *counts,
            _ => count_function(function),
        };
        virtual_register_count += counts.virtual_register_count;
        virtual_fragment_count += counts.virtual_fragment_count;
        function_counts.push(counts);
    }
    let receipt = LiveRangeValidationReceipt {
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
        virtual_register_count,
        virtual_fragment_count,
    };
    ValidatedLiveRanges {
        plan: plan.into(),
        receipt,
        function_counts: function_counts.into(),
    }
}
