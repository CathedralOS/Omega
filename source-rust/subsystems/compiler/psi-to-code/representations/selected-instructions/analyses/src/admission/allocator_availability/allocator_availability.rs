// Explicit allocator physical-view availability policy materialization
// (`materialize_allocator_availability`, `ValidatedAllocatorAvailability`).
//
// Given a target register environment and an `AllocatorAvailabilityPolicy`, we
// verify that the target, physical register model, constraints, reservations,
// and environment identity all match, then project the policy onto every
// register class to produce the sorted list of unconstrained physical views
// that allocation legality may consider. The resulting plan is sealed with a
// content-addressed `AllocatorAvailabilityValidationReceipt`.

// Unit tests in `tests.rs` verify platform-reserved register exclusions (such
// as `x18` on macOS and Windows ARM64 vs. Linux ARM64) under both the default
// policy and explicit allowlists.

use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
pub mod compute;
mod views;
pub(crate) use views::ViewSet;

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
    Ok(ValidatedAllocatorAvailability::from_plan(
        plan,
        receipt,
        physical,
        reservations,
    ))
}

pub use selected_analysis_facts::AllocatorAvailabilityValidationReceipt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedAllocatorAvailability {
    pub(crate) plan: AllocatorAvailabilityPlan,
    pub(crate) receipt: AllocatorAvailabilityValidationReceipt,
    pub(crate) classes: std::sync::Arc<[views::ClassViews]>,
}

impl ValidatedAllocatorAvailability {
    pub(crate) fn from_plan(
        plan: AllocatorAvailabilityPlan,
        receipt: AllocatorAvailabilityValidationReceipt,
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
    ) -> Self {
        let classes = views::ClassViews::prepare(&plan, physical, reservations);
        Self {
            plan,
            receipt,
            classes,
        }
    }

    pub const fn plan(&self) -> &AllocatorAvailabilityPlan {
        &self.plan
    }

    pub const fn receipt(&self) -> &AllocatorAvailabilityValidationReceipt {
        &self.receipt
    }

    #[inline]
    pub(crate) fn unconstrained_views(&self, class: RegisterClassId) -> Option<&[RegisterViewId]> {
        // Fast-path direct index when `plan.classes` is dense and identity-ordered;
        // fall back to a linear scan if class IDs are sparse or reordered.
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
    /// Target, physical model, constraints, reservations, or environment identity disagree.
    RootMismatch,
    /// Explicit allowlist is not strictly ascending (unsorted or contains duplicates).
    NonCanonicalAllowlist,
    UnknownView {
        view: u16,
    },
    /// Requested view is marked non-allocatable or overlaps a reserved register unit.
    ViewNotEnvironmentAllocatable {
        view: u16,
    },
}

failed_display!(
    AllocatorAvailabilityError,
    "terminal allocator-availability derivation failed"
);

#[cfg(test)]
mod tests;
