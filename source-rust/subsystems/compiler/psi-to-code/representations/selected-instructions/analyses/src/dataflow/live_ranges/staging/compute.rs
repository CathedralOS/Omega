// Adapts `analyze_live_ranges` for `StagedOptimizedLiveness`, wrapping analysis failures in `OptimizedLiveRangeCustodyError`.

use crate::{ValidatedLiveRanges, analyze_live_ranges};

use crate::StagedOptimizedLiveness;

use super::OptimizedLiveRangeCustodyError;

pub(super) fn compute_live_ranges(
    liveness: &StagedOptimizedLiveness,
) -> Result<ValidatedLiveRanges, OptimizedLiveRangeCustodyError> {
    analyze_live_ranges(liveness.selected(), liveness.liveness())
        .map_err(OptimizedLiveRangeCustodyError::Analysis)
}
