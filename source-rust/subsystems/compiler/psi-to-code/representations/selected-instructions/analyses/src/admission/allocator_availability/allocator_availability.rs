/*
  Explicit allocator physical-view availability policy materialization
  (`materialize_allocator_availability`, `ValidatedAllocatorAvailability`).

  Materializes and replays the named `AllocatorAvailabilityPolicy` controlling
  unconstrained physical register view availability for a target register
  environment.
*/

use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
pub mod compute;

use register_homes::AllocatorAvailabilityPlan;
use register_homes::AllocatorAvailabilityPolicy;
use register_model::{RegisterClassId, RegisterViewId};

pub fn materialize_allocator_availability(
    register_environment: TargetRegisterEnvironmentIdentity,
    target: target::NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: AllocatorAvailabilityPolicy,
) -> Result<ValidatedAllocatorAvailability, AllocatorAvailabilityError> {
    let plan = compute::compute_terminal_allocator_availability(
        register_environment,
        target,
        physical,
        constraints,
        reservations,
        selected_keys,
        policy,
    )?;
    let receipt = AllocatorAvailabilityValidationReceipt {
        identity: register_homes::allocator_availability_identity(&plan),
        register_environment,
        physical: physical.identity(),
        reservations: reservations.identity(),
    };
    Ok(ValidatedAllocatorAvailability { plan, receipt })
}

pub use selected_analysis_facts::AllocatorAvailabilityValidationReceipt;

validated_plan_carrier!(
    ValidatedAllocatorAvailability: AllocatorAvailabilityPlan,
    AllocatorAvailabilityValidationReceipt
);

impl ValidatedAllocatorAvailability {
    #[inline]
    pub(crate) fn unconstrained_views(&self, class: RegisterClassId) -> Option<&[RegisterViewId]> {
        self.plan
            .classes
            .get(usize::from(class.0))
            .filter(|row| row.class == class)
            .or_else(|| self.plan.classes.iter().find(|row| row.class == class))
            .map(|row| row.unconstrained_views.as_slice())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocatorAvailabilityError {
    RootMismatch,
    NonCanonicalAllowlist,
    UnknownView { view: u16 },
    ViewNotEnvironmentAllocatable { view: u16 },
    NonCanonicalPlan,
    PlanMismatch,
}

failed_display!(
    AllocatorAvailabilityError,
    "terminal allocator-availability derivation failed"
);

#[cfg(test)]
mod tests;
