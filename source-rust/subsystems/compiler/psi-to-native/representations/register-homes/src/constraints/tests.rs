use super::{
    AllocatorAvailabilityPlan, AllocatorAvailabilityPolicy, RegisterClassAvailability,
    allocator_availability_identity,
};
use register_model::{
    PhysicalRegisterModelIdentity, RegisterClassId, RegisterViewId,
    TargetRegisterEnvironmentIdentity,
};

fn plan() -> AllocatorAvailabilityPlan {
    AllocatorAvailabilityPlan {
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([1; 32]),
        physical: PhysicalRegisterModelIdentity::from_bytes([2; 32]),
        policy: AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 {
            views: vec![RegisterViewId(1)],
        },
        classes: vec![RegisterClassAvailability {
            class: RegisterClassId(0),
            unconstrained_views: vec![RegisterViewId(1)],
        }],
    }
}

#[test]
fn identity_binds_every_availability_domain() {
    let baseline = allocator_availability_identity(&plan());
    let mut changes = Vec::new();

    let mut changed = plan();
    changed.register_environment = TargetRegisterEnvironmentIdentity::from_bytes([3; 32]);
    changes.push(changed);
    let mut changed = plan();
    changed.physical = PhysicalRegisterModelIdentity::from_bytes([4; 32]);
    changes.push(changed);
    let mut changed = plan();
    changed.policy = AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1;
    changes.push(changed);
    let mut changed = plan();
    changed.classes[0].class = RegisterClassId(1);
    changes.push(changed);
    let mut changed = plan();
    changed.classes[0].unconstrained_views[0] = RegisterViewId(2);
    changes.push(changed);

    assert_eq!(baseline, allocator_availability_identity(&plan()));
    for changed in changes {
        assert_ne!(baseline, allocator_availability_identity(&changed));
    }
}
