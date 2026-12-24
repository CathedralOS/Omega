// Tallies virtual registers, covered live points, candidate-view pairings, and
// entry transitions for one function's allocation legality using checked math.

use crate::AllocationLegalityError;
use register_homes::FunctionAllocationLegality;

pub use selected_analysis_facts::LegalityFunctionCounts as FunctionCounts;

pub(crate) fn count_function(
    function: &FunctionAllocationLegality,
    function_index: usize,
) -> Result<FunctionCounts, AllocationLegalityError> {
    let overflow = || AllocationLegalityError::PointOverflow {
        function: function_index,
    };
    let mut point_count = 0usize;
    let mut candidate_count = 0usize;
    let mut entry_transition_count = 0usize;
    for register in &function.virtual_registers {
        entry_transition_count += register.entry_transitions.len();
        for span in function.spans(register) {
            let width = usize::try_from(span.end.0 - span.start.0).map_err(|_| overflow())?;
            point_count = point_count.checked_add(width).ok_or_else(overflow)?;
            let candidates = width
                .checked_mul(function.span_candidates(span).len())
                .ok_or_else(overflow)?;
            candidate_count = candidate_count
                .checked_add(candidates)
                .ok_or_else(overflow)?;
        }
    }
    Ok(FunctionCounts {
        virtual_register_count: function.virtual_registers.len(),
        point_count,
        candidate_count,
        entry_transition_count,
    })
}
