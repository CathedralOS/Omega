// Orchestrates root validation, per-function segment-home derivation, and
// work-budget accounting for `FixedPrecoloredSegmentHomePlan`.

mod conflicts;

mod functions;
mod placement;
mod roots;

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};

use crate::work_accounting::Work;

use crate::{
    FixedPrecoloredSegmentHomeError, ValidatedAllocationLegality,
    ValidatedFixedPrecoloredSplitRequirements, ValidatedLiveRanges,
};
use register_homes::{FixedPrecoloredSegmentHomePlan, FixedPrecoloredSegmentHomePolicy};

pub fn compute(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: FixedPrecoloredSegmentHomePolicy,
    budget: OptimizationWorkBudget,
) -> Result<FixedPrecoloredSegmentHomePlan, FixedPrecoloredSegmentHomeError> {
    roots::validate(
        ranges,
        legality,
        requirements,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
    )?;
    match policy {
        FixedPrecoloredSegmentHomePolicy::MostConstrainedLowestCompatibleViewV1 => {}
    }
    let mut work = Work::new(OptimizationWorkUsage {
        rule_evaluations: 1,
        validation_steps: 1,
        commits: 1,
        iterations: 1,
        ..Default::default()
    });
    let functions = functions::derive(
        &requirements.plan().functions,
        &ranges.plan().functions,
        physical,
        &mut work,
    )?;
    let usage = work.finish(budget)?;
    Ok(FixedPrecoloredSegmentHomePlan {
        selected: ranges.plan().selected.clone(),
        register_environment,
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
