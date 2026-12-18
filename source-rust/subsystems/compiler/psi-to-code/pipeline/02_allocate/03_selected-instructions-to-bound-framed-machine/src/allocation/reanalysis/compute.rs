// Recomputes liveness, live ranges, and allocation legality over the transformed fixed-view copy graph for `reanalysis`.

use crate::allocation::{
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
};

use crate::allocation::StagedOptimizedFixedViewCopies;

use super::OptimizedSelectedReanalysisError;
use super::invariants::require_no_transitions;

pub(crate) fn compute_selected_reanalysis(
    transformation: &StagedOptimizedFixedViewCopies,
) -> Result<
    (
        ValidatedLiveness,
        ValidatedLiveRanges,
        ValidatedAllocationLegality,
    ),
    OptimizedSelectedReanalysisError,
> {
    let copies = transformation.copies();
    let liveness = analyze_liveness(copies).map_err(OptimizedSelectedReanalysisError::Liveness)?;
    let ranges = analyze_live_ranges(copies, &liveness)
        .map_err(OptimizedSelectedReanalysisError::LiveRanges)?;
    let environment = transformation.register_environment();
    let availability = transformation.allocator_availability();
    let legality = analyze_allocation_legality(
        &ranges,
        availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    )
    .map_err(OptimizedSelectedReanalysisError::AllocationLegality)?;
    require_no_transitions(&legality)?;
    Ok((liveness, ranges, legality))
}
