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
    class_rows: std::sync::Arc<[Option<usize>]>,
    pub(crate) classes: std::sync::Arc<[views::ClassViews]>,
}

impl ValidatedAllocatorAvailability {
    pub(crate) fn from_plan(
        plan: AllocatorAvailabilityPlan,
        receipt: AllocatorAvailabilityValidationReceipt,
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
    ) -> Self {
        let count = plan
            .classes
            .iter()
            .map(|row| usize::from(row.class.0) + 1)
            .max()
            .unwrap_or_default();
        let mut class_rows = vec![None; count];
        for (index, row) in plan.classes.iter().enumerate() {
            class_rows[usize::from(row.class.0)] = Some(index);
        }
        let classes = views::ClassViews::prepare(&plan, &class_rows, physical, reservations);
        Self {
            plan,
            receipt,
            class_rows: class_rows.into(),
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
        let index = (*self.class_rows.get(usize::from(class.0))?)?;
        Some(&self.plan.classes[index].unconstrained_views)
    }

    /// Union of all allocatable, non-reserved architectural units belonging to
    /// register classes actually present in `function.virtual_registers`.
    /// Returns `None` (fail-closed, keep all units) if any class or unit falls
    /// outside the inline bitmask domain.
    pub(crate) fn function_used_unit_mask(
        &self,
        function: &selected_instructions::SelectedFunction,
    ) -> Option<register_model::RegisterMask> {
        let mut seen_classes = 0u64;
        let mut mask = register_model::RegisterMask::EMPTY;
        for register in &function.virtual_registers {
            let class_index = usize::from(register.class.0);
            if class_index < 64 {
                let bit = 1u64 << class_index;
                if (seen_classes & bit) != 0 {
                    continue;
                }
                seen_classes |= bit;
            }
            let class_views = self.classes.get(class_index)?;
            mask |= class_views.all_units_mask()?;
        }
        Some(mask)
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
