// Runs `analyze_allocation_legality` for staged live ranges, either propagating
// exhaustion errors or surfacing `NoCandidateViews` for recovery passes.

use crate::{AllocationLegalityError, ValidatedAllocatorAvailability, analyze_allocation_legality};

use crate::StagedOptimizedLiveRanges;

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
// ownership of `ranges` and `availability`.
pub(super) fn compute_allocation_legality_for_recovery(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    match analyze_allocation_legality(
        ranges.ranges(),
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    ) {
        Ok(legality) => {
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
        Err(AllocationLegalityError::NoCandidateViews { .. }) => {
            Ok(PreparedAllocationLegality::NoCandidateViews {
                ranges,
                availability,
            })
        }
        Err(error) => Err(OptimizedAllocationLegalityCustodyError::Analysis(error)),
    }
}
