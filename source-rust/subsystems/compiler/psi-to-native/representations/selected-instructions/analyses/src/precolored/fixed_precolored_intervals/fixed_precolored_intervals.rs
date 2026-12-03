/*
  Fixed and precolored half-open point-interval analysis
  (`analyze_fixed_precolored_intervals`, `ValidatedFixedPrecoloredIntervals`).

  Resolves existing fixed register view constraints on virtual live ranges to
  exact half-open point intervals without choosing homes, inserting copies, or
  splitting ranges.
*/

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
