// Invokes fixed-view copy materialization against staged precolored segment
// homes and the register environment's allocation constraint keys.

use crate::allocation::rewrites::materialize_fixed_view_copies;
use crate::allocation::{FixedViewCopyPolicy, MaterializedFixedViewCopies};
use optimization_core::OptimizationWorkBudget;

use crate::allocation::StagedOptimizedFixedPrecoloredSegmentHomes;

use super::OptimizedFixedViewCopyCustodyError;

pub(crate) fn compute_fixed_view_copies(
    source: &StagedOptimizedFixedPrecoloredSegmentHomes,
    policy: FixedViewCopyPolicy,
    budget: OptimizationWorkBudget,
) -> Result<MaterializedFixedViewCopies, OptimizedFixedViewCopyCustodyError> {
    let environment = source.register_environment();
    materialize_fixed_view_copies(
        source.selected(),
        source.ranges(),
        source.legality(),
        source.split_requirements(),
        source.segment_homes(),
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        policy,
        budget,
    )
    .map_err(OptimizedFixedViewCopyCustodyError::Materialization)
}
