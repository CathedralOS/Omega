// Verifies that live ranges, allocation legality, split requirements, and the
// physical register environment all agree on the same program and target.

use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, infrastructure_environment_agrees,
};

use crate::{
    FixedPrecoloredSegmentHomeError, ValidatedAllocationLegality,
    ValidatedFixedPrecoloredSplitRequirements, ValidatedLiveRanges,
};
use register_homes::FixedPrecoloredSplitRequirementPolicy;

pub(super) fn validate(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<(), FixedPrecoloredSegmentHomeError> {
    let split = requirements.plan();
    if split.register_environment != register_environment
        || split.allocator_availability != legality.receipt().allocator_availability()
        || split.optimization_unit != ranges.receipt().optimization_unit()
        || split.work_schedule != ranges.receipt().work_schedule()
        || split.target != ranges.plan().target
        || split.policy != FixedPrecoloredSplitRequirementPolicy::FixedUseBoundaryRequirementsV1
        || (!std::sync::Arc::ptr_eq(&split.selected, &ranges.plan().selected)
            && split.selected != ranges.plan().selected)
        || (!std::sync::Arc::ptr_eq(&legality.plan().selected, &ranges.plan().selected)
            && legality.plan().selected != ranges.plan().selected)
        || !infrastructure_environment_agrees(
            ranges.plan().target,
            physical,
            constraints,
            reservations,
            selected_keys,
            register_environment,
        )
    {
        return Err(FixedPrecoloredSegmentHomeError::RootMismatch);
    }
    Ok(())
}
