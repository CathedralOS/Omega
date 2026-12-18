// Fixed and precolored half-open point-interval analysis
// (`analyze_fixed_precolored_intervals`, `ValidatedFixedPrecoloredIntervals`).
// For every virtual register's fixed constraints (entry or operand sites), we
// verify that the constraint point falls in exactly one live-range fragment and
// one allocation-legality span whose sole legal candidate is that fixed
// `RegisterViewId`, reject early-clobber fixed defs, and emit a sorted table of
// half-open `[point, point + 1)` intervals per function.
//
// This module stops at materializing exact point intervals for already-declared
// fixed constraints. It does not choose register homes, insert copies, or split
// live ranges; downstream `fixed_precolored_split_requirements` and
// `fixed_precolored_segment_homes` handle partitioning and home assignment.

mod compute;

use crate::WorkDefect;
use register_homes::{FixedPrecoloredIntervalPlan, FixedPrecoloredIntervalPolicy};

pub fn analyze_fixed_precolored_intervals(
    ranges: &crate::ValidatedLiveRanges,
    legality: &crate::ValidatedAllocationLegality,
    policy: FixedPrecoloredIntervalPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedFixedPrecoloredIntervals, FixedPrecoloredIntervalError> {
    let plan = compute::compute(ranges, legality, policy, budget)?;
    Ok(ValidatedFixedPrecoloredIntervals { plan })
}

validated_plan_carrier!(ValidatedFixedPrecoloredIntervals: FixedPrecoloredIntervalPlan);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixedPrecoloredIntervalError {
    RootMismatch,
    FunctionMismatch {
        function: usize,
    },
    RegisterMismatch {
        function: usize,
        register: u32,
    },
    ConstraintPointMissing {
        function: usize,
        register: u32,
        point: u32,
    },
    ConstraintViewMismatch {
        function: usize,
        register: u32,
        view: u16,
    },
    UnsupportedEarlyClobberFixedConstraint {
        function: usize,
        register: u32,
        instruction: u32,
        operand: u16,
    },
    IntervalOverflow {
        function: usize,
        register: u32,
        point: u32,
    },
    Work(WorkDefect),
    UsageMismatch,
    NonCanonicalFunctions,
}

failed_display!(
    FixedPrecoloredIntervalError,
    "fixed/precolored interval analysis failed"
);
