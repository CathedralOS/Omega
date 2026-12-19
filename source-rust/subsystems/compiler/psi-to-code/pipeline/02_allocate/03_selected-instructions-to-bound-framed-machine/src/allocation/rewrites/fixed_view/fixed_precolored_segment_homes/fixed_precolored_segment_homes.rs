// We stage or probe fixed/precolored split requirements and segment homes on
// top of `StagedOptimizedAllocationLegality` (`compute::derive`), carrying the
// validated requirements and homes forward for fixed-view copy materialization.
// Callers inspect `OptimizedFixedPrecoloredSegmentHomeCustodyError::capacity_decline`
// to distinguish recoverable segment pressure or budget exhaustion from
// structural defects.

pub(crate) mod compute;

use optimization_core::OptimizationWorkBudget;

use crate::allocation::{
    FixedPrecoloredIntervalError, FixedPrecoloredSegmentHomeError,
    FixedPrecoloredSplitRequirementError, StagedOptimizedAllocationLegality,
    ValidatedAllocationLegality, ValidatedAllocatorAvailability,
    ValidatedFixedPrecoloredSegmentHomes, ValidatedFixedPrecoloredSplitRequirements,
    ValidatedLiveRanges, WorkDefect,
};
use optimization_core::OptimizationSelections;
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::SelectedProgram;

pub fn probe_optimized_fixed_precolored_segment_homes(
    source: &StagedOptimizedAllocationLegality,
    budget: OptimizationWorkBudget,
) -> Result<(), OptimizedFixedPrecoloredSegmentHomeCustodyError> {
    compute::derive(source, budget)?;
    Ok(())
}

pub fn stage_optimized_fixed_precolored_segment_homes(
    source: StagedOptimizedAllocationLegality,
    budget: OptimizationWorkBudget,
) -> Result<
    StagedOptimizedFixedPrecoloredSegmentHomes,
    OptimizedFixedPrecoloredSegmentHomeCustodyError,
> {
    let (requirements, homes) = compute::derive(&source, budget)?;
    Ok(StagedOptimizedFixedPrecoloredSegmentHomes {
        source,
        requirements,
        homes,
    })
}

#[derive(Debug)]
pub struct StagedOptimizedFixedPrecoloredSegmentHomes {
    source: StagedOptimizedAllocationLegality, // Upstream legality stage kept intact for custody forwarding.
    requirements: ValidatedFixedPrecoloredSplitRequirements, // Split boundaries derived from fixed point intervals.
    homes: ValidatedFixedPrecoloredSegmentHomes, // Assigned segment homes under MostConstrainedLowestCompatibleViewV1.
}

impl StagedOptimizedFixedPrecoloredSegmentHomes {
    pub const fn source_legality_stage(&self) -> &StagedOptimizedAllocationLegality {
        &self.source
    }

    pub const fn selected(&self) -> &SelectedProgram {
        self.source.selected()
    }

    pub const fn ranges(&self) -> &ValidatedLiveRanges {
        self.source.ranges()
    }

    pub const fn legality(&self) -> &ValidatedAllocationLegality {
        self.source.legality()
    }

    pub const fn allocator_availability(&self) -> &ValidatedAllocatorAvailability {
        self.source.allocator_availability()
    }

    pub const fn register_environment(&self) -> &ValidatedTargetRegisterEnvironment {
        self.source.register_environment()
    }

    pub fn selections(&self) -> &OptimizationSelections {
        self.source.selections()
    }

    pub fn budget_per_pass(&self) -> OptimizationWorkBudget {
        self.source.budget_per_pass()
    }

    pub const fn split_requirements(&self) -> &ValidatedFixedPrecoloredSplitRequirements {
        &self.requirements
    }
    pub const fn segment_homes(&self) -> &ValidatedFixedPrecoloredSegmentHomes {
        &self.homes
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedFixedPrecoloredSegmentHomeCustodyError {
    FixedIntervals(FixedPrecoloredIntervalError),
    SplitRequirements(FixedPrecoloredSplitRequirementError),
    SegmentHomes(FixedPrecoloredSegmentHomeError),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedPrecoloredSegmentHomeDecline {
    SegmentPressure,
    BudgetExceeded,
}

impl OptimizedFixedPrecoloredSegmentHomeCustodyError {
    pub fn capacity_decline(&self) -> Option<FixedPrecoloredSegmentHomeDecline> {
        match self {
            Self::SegmentHomes(FixedPrecoloredSegmentHomeError::SegmentPressure { .. }) => {
                Some(FixedPrecoloredSegmentHomeDecline::SegmentPressure)
            }
            Self::FixedIntervals(FixedPrecoloredIntervalError::Work(
                WorkDefect::BudgetExceeded { .. },
            ))
            | Self::SplitRequirements(FixedPrecoloredSplitRequirementError::Work(
                WorkDefect::BudgetExceeded { .. },
            ))
            | Self::SegmentHomes(FixedPrecoloredSegmentHomeError::Work(
                WorkDefect::BudgetExceeded { .. },
            )) => Some(FixedPrecoloredSegmentHomeDecline::BudgetExceeded),
            Self::FixedIntervals(_) | Self::SplitRequirements(_) | Self::SegmentHomes(_) => None,
        }
    }
}

failed_display!(
    OptimizedFixedPrecoloredSegmentHomeCustodyError,
    "fixed/precolored segment-home staging failed"
);
