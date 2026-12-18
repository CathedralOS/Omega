// Validates register-environment root identities and filters each register
// class's views against the requested `AllocatorAvailabilityPolicy`.

use register_model::{
    PreparedRegisterConstraintCatalog, RegisterViewId, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, target_register_environment_identity,
};
use target::NativeTarget;

use crate::AllocatorAvailabilityError;
use register_homes::{
    AllocatorAvailabilityPlan, AllocatorAvailabilityPolicy, RegisterClassAvailability,
};

// Membership predicate for the two availability policies without allocating a
// second table when an explicit allowlist is already sorted.
enum AdmittedViews<'a> {
    DenseFlags(Vec<bool>), // O(1) lookup by `RegisterViewId` for `AllEnvironmentAllocatableViewsV1`.
    SortedAllowlist(&'a [RegisterViewId]), // Strictly ascending validated allowlist slice queried via binary search.
}

impl AdmittedViews<'_> {
    #[inline]
    fn contains(&self, view: RegisterViewId) -> bool {
        match self {
            Self::DenseFlags(flags) => flags.get(usize::from(view.0)).copied().unwrap_or(false),
            Self::SortedAllowlist(views) => views.binary_search(&view).is_ok(),
        }
    }
}

pub(crate) fn compute_terminal_allocator_availability(
    register_environment: TargetRegisterEnvironmentIdentity,
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: AllocatorAvailabilityPolicy,
) -> Result<AllocatorAvailabilityPlan, AllocatorAvailabilityError> {
    if target.architecture != physical.model().architecture
        || constraints.physical_identity() != physical.identity()
        || reservations.physical_identity() != physical.identity()
        || reservations.target() != target
        || register_environment
            != target_register_environment_identity(
                target,
                physical,
                constraints,
                reservations,
                selected_keys,
            )
    {
        return Err(AllocatorAvailabilityError::RootMismatch);
    }
    let admitted = admitted_views(physical, reservations, &policy)?;
    let classes = physical
        .model()
        .classes
        .iter()
        .map(|class| RegisterClassAvailability {
            class: class.id,
            unconstrained_views: class
                .views
                .iter()
                .copied()
                .filter(|view| admitted.contains(*view))
                .collect(),
        })
        .collect();
    Ok(AllocatorAvailabilityPlan {
        register_environment,
        physical: physical.identity(),
        policy,
        classes,
    })
}

fn admitted_views<'a>(
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    policy: &'a AllocatorAvailabilityPolicy,
) -> Result<AdmittedViews<'a>, AllocatorAvailabilityError> {
    let reserved = reservations.reserved_units();
    let is_environment_allocatable = |view: &register_model::RegisterView| {
        view.allocatable
            && view
                .units
                .iter()
                .chain(&view.write_units)
                .all(|unit| reserved.binary_search(unit).is_err())
    };
    match policy {
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1 => {
            let views = &physical.model().views;
            let max_id = views
                .iter()
                .map(|view| usize::from(view.id.0))
                .max()
                .unwrap_or(0);
            let mut flags = vec![false; max_id + 1];
            for view in views {
                if is_environment_allocatable(view) {
                    flags[usize::from(view.id.0)] = true;
                }
            }
            Ok(AdmittedViews::DenseFlags(flags))
        }
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views } => {
            // Require strict ascending order (sorted and duplicate-free) so
            // downstream binary searches are sound and policy identities stay canonical.
            if views.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Err(AllocatorAvailabilityError::NonCanonicalAllowlist);
            }
            for view_id in views {
                let Some(view) = physical.model().view(*view_id) else {
                    return Err(AllocatorAvailabilityError::UnknownView { view: view_id.0 });
                };
                if !is_environment_allocatable(view) {
                    return Err(AllocatorAvailabilityError::ViewNotEnvironmentAllocatable {
                        view: view_id.0,
                    });
                }
            }
            Ok(AdmittedViews::SortedAllowlist(views.as_slice()))
        }
    }
}
