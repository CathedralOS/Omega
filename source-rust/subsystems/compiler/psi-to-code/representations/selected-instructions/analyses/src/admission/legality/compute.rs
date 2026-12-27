// Runs `analyze_allocation_legality` for staged live ranges, either propagating
// exhaustion errors or surfacing `NoCandidateViews` for recovery passes.

use crate::{AllocationLegalityError, ValidatedAllocatorAvailability, analyze_allocation_legality};

use crate::StagedOptimizedLiveRanges;
use crate::admission::allocation_legality::compute::AnalyzedFunction;

use super::custody::custody_receipt;
use super::{
    OptimizedAllocationLegalityCustodyError, PreparedAllocationLegality,
    StagedOptimizedAllocationLegality,
};

pub(super) fn compute_allocation_legality(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
) -> Result<StagedOptimizedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    let legality = analyze_allocation_legality(
        ranges.ranges(),
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    )
    .map_err(OptimizedAllocationLegalityCustodyError::Analysis)?;
    let custody = custody_receipt(ranges.custody(), availability.receipt().identity());
    Ok(StagedOptimizedAllocationLegality {
        ranges,
        availability,
        legality,
        custody,
    })
}

// Same legality derivation as `compute_allocation_legality`, but turns
// `NoCandidateViews` into `PreparedAllocationLegality::NoCandidateViews` so a
// caller can widen availability or run a recovery rewrite without losing
// ownership of `ranges` and `availability`. A leading function that
// `needs_recovery` names ends the derivation the same way.
pub(super) fn compute_allocation_legality_for_recovery<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
    needs_recovery: impl Fn(AnalyzedFunction<'_>) -> bool + Sync,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    match crate::admission::allocation_legality::analyze_allocation_legality_partial::<Workers>(
        ranges.ranges(),
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        needs_recovery,
    ) {
        Ok(Ok(legality)) => {
            let custody = custody_receipt(ranges.custody(), availability.receipt().identity());
            Ok(PreparedAllocationLegality::Ready(
                StagedOptimizedAllocationLegality {
                    ranges,
                    availability,
                    legality,
                    custody,
                },
            ))
        }
        Ok(Err(cached_legality)) => Ok(PreparedAllocationLegality::NoCandidateViews {
            ranges,
            availability,
            cached_legality,
        }),
        Err(AllocationLegalityError::NoCandidateViews { .. }) => {
            Ok(PreparedAllocationLegality::NoCandidateViews {
                ranges,
                availability,
                cached_legality: Vec::new(),
            })
        }
        Err(error) => Err(OptimizedAllocationLegalityCustodyError::Analysis(error)),
    }
}
