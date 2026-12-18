// Validates shared plan roots, dispatches per-function split-requirement
// derivation, and seals work-budget usage into `FixedPrecoloredSplitRequirementPlan`.

mod cuts;
mod function;
mod partition;
mod topology;

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

use crate::work_accounting::Work;
use crate::{
    FixedPrecoloredSplitRequirementError, ValidatedAllocationLegality,
    ValidatedFixedPrecoloredIntervals, ValidatedLiveRanges,
};
use register_homes::{
    FixedPrecoloredIntervalPolicy, FixedPrecoloredSplitRequirementPlan,
    FixedPrecoloredSplitRequirementPolicy, FunctionAllocationLegality,
    FunctionFixedPrecoloredIntervals, FunctionFixedPrecoloredSplitRequirements,
};
use selected_instructions::FunctionLiveRanges;

pub fn compute(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    fixed: &ValidatedFixedPrecoloredIntervals,
    policy: FixedPrecoloredSplitRequirementPolicy,
    budget: OptimizationWorkBudget,
) -> Result<FixedPrecoloredSplitRequirementPlan, FixedPrecoloredSplitRequirementError> {
    roots(ranges, legality, fixed)?;
    match policy {
        FixedPrecoloredSplitRequirementPolicy::FixedUseBoundaryRequirementsV1 => {}
    }
    let mut work = Work::new(OptimizationWorkUsage {
        validation_steps: 1,
        iterations: 2,
        ..Default::default()
    });
    let functions = family(
        &ranges.plan().functions,
        &legality.plan().functions,
        &fixed.plan().functions,
        &mut work,
    )?;
    let usage = work.finish(budget)?;
    Ok(FixedPrecoloredSplitRequirementPlan {
        selected: ranges.plan().selected.clone(),
        register_environment: legality.receipt().register_environment(),
        allocator_availability: legality.receipt().allocator_availability(),
        optimization_unit: ranges.receipt().optimization_unit(),
        work_schedule: ranges.receipt().work_schedule(),
        target: ranges.plan().target,
        policy,
        budget,
        usage,
        functions,
    })
}

fn roots(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    fixed: &ValidatedFixedPrecoloredIntervals,
) -> Result<(), FixedPrecoloredSplitRequirementError> {
    if fixed.plan().register_environment != legality.receipt().register_environment()
        || fixed.plan().allocator_availability != legality.receipt().allocator_availability()
        || fixed.plan().optimization_unit != ranges.receipt().optimization_unit()
        || fixed.plan().work_schedule != ranges.receipt().work_schedule()
        || fixed.plan().policy != FixedPrecoloredIntervalPolicy::FixedConstraintPointIntervalsV1
        || (!std::sync::Arc::ptr_eq(&legality.plan().selected, &ranges.plan().selected)
            && legality.plan().selected != ranges.plan().selected)
        || (!std::sync::Arc::ptr_eq(&fixed.plan().selected, &ranges.plan().selected)
            && fixed.plan().selected != ranges.plan().selected)
    {
        return Err(FixedPrecoloredSplitRequirementError::RootMismatch);
    }
    Ok(())
}

fn family(
    ranges: &[std::sync::Arc<FunctionLiveRanges>],
    legality: &[std::sync::Arc<FunctionAllocationLegality>],
    fixed: &[FunctionFixedPrecoloredIntervals],
    work: &mut Work,
) -> Result<Vec<FunctionFixedPrecoloredSplitRequirements>, FixedPrecoloredSplitRequirementError> {
    if ranges.len() != legality.len() || ranges.len() != fixed.len() {
        return Err(FixedPrecoloredSplitRequirementError::RootMismatch);
    }
    ranges
        .iter()
        .zip(legality)
        .zip(fixed)
        .enumerate()
        .map(|(function, ((ranges, legality), fixed))| {
            function::derive(function, ranges, legality, fixed, work)
        })
        .collect()
}
