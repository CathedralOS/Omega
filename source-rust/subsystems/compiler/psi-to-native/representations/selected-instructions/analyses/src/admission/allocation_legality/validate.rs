mod counts;
pub(crate) use counts::{FunctionCounts, count_function};

use crate::{
    AllocationLegalityError, AllocationLegalityValidationReceipt, ValidatedAllocationLegality,
};
use register_homes::AllocationLegalityPlan;
pub fn admit(
    plan: AllocationLegalityPlan,
    carried: &[bool],
    previous_counts: &[FunctionCounts],
) -> Result<ValidatedAllocationLegality, AllocationLegalityError> {
    let mut point_count = 0usize;
    let mut candidate_count = 0usize;
    let mut function_counts = Vec::with_capacity(plan.functions.len());
    for (function_index, function) in plan.functions.iter().enumerate() {
        let overflow = || AllocationLegalityError::PointOverflow {
            function: function_index,
        };
        let counts = match previous_counts.get(function_index) {
            Some(counts) if carried.get(function_index) == Some(&true) => *counts,
            _ => count_function(function, function_index)?,
        };
        point_count = point_count
            .checked_add(counts.point_count)
            .ok_or_else(overflow)?;
        candidate_count = candidate_count
            .checked_add(counts.candidate_count)
            .ok_or_else(overflow)?;
        function_counts.push(counts);
    }
    let receipt = AllocationLegalityValidationReceipt {
        register_environment: plan.register_environment,
        allocator_availability: plan.allocator_availability,
        point_count,
        candidate_count,
        virtual_register_count: function_counts
            .iter()
            .map(|counts| counts.virtual_register_count)
            .sum(),
        entry_transition_count: function_counts
            .iter()
            .map(|counts| counts.entry_transition_count)
            .sum(),
    };
    Ok(ValidatedAllocationLegality {
        plan: plan.into(),
        receipt,
        function_counts: function_counts.into(),
    })
}
