// Runs the three-step fixed/precolored analysis chain (point intervals, split
// requirements, and segment-home assignment) over staged allocation legality.

use crate::allocation::{
    ValidatedFixedPrecoloredSegmentHomes, ValidatedFixedPrecoloredSplitRequirements,
    analyze_fixed_precolored_intervals, analyze_fixed_precolored_split_requirements,
    assign_fixed_precolored_segment_homes,
};
use optimization_core::OptimizationWorkBudget;
use register_homes::{
    FixedPrecoloredIntervalPolicy, FixedPrecoloredSegmentHomePolicy,
    FixedPrecoloredSplitRequirementPolicy,
};

use crate::allocation::StagedOptimizedAllocationLegality;

use super::OptimizedFixedPrecoloredSegmentHomeCustodyError;

pub(crate) fn derive(
    source: &StagedOptimizedAllocationLegality,
    budget: OptimizationWorkBudget,
) -> Result<
    (
        ValidatedFixedPrecoloredSplitRequirements,
        ValidatedFixedPrecoloredSegmentHomes,
    ),
    OptimizedFixedPrecoloredSegmentHomeCustodyError,
> {
    let ranges = source.ranges();
    let fixed = analyze_fixed_precolored_intervals(
        ranges,
        source.legality(),
        FixedPrecoloredIntervalPolicy::FixedConstraintPointIntervalsV1,
        budget,
    )
    .map_err(OptimizedFixedPrecoloredSegmentHomeCustodyError::FixedIntervals)?;
    let requirements = analyze_fixed_precolored_split_requirements(
        ranges,
        source.legality(),
        &fixed,
        FixedPrecoloredSplitRequirementPolicy::FixedUseBoundaryRequirementsV1,
        budget,
    )
    .map_err(OptimizedFixedPrecoloredSegmentHomeCustodyError::SplitRequirements)?;
    let environment = source.register_environment();
    let homes = assign_fixed_precolored_segment_homes(
        ranges,
        source.legality(),
        &requirements,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        FixedPrecoloredSegmentHomePolicy::MostConstrainedLowestCompatibleViewV1,
        budget,
    )
    .map_err(OptimizedFixedPrecoloredSegmentHomeCustodyError::SegmentHomes)?;
    Ok((requirements, homes))
}
