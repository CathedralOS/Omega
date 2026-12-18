// Support tests verifying allocator-availability digest framing and literal-fold policy bitmasks.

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

    // Verify streaming encoder matches exact legacy byte-for-byte framing.
    let mut expected_bytes = Vec::new();
    expected_bytes.extend_from_slice(b"omega.terminal-allocator-availability.v1\0");
    expected_bytes.extend_from_slice(&[1; 32]);
    expected_bytes.extend_from_slice(&[2; 32]);
    expected_bytes.push(1);
    expected_bytes.extend_from_slice(&1u64.to_le_bytes());
    expected_bytes.extend_from_slice(&1u16.to_le_bytes());
    expected_bytes.extend_from_slice(&1u64.to_le_bytes());
    expected_bytes.extend_from_slice(&0u16.to_le_bytes());
    expected_bytes.extend_from_slice(&1u64.to_le_bytes());
    expected_bytes.extend_from_slice(&1u16.to_le_bytes());
    let expected = crate::digest_encoder::content_identity(&expected_bytes);
    assert_eq!(baseline.bytes(), expected);
}

#[test]
fn literal_fold_policy_bitmask_roundtrip_and_bounds() {
    use crate::literal_fold::LiteralFoldPolicy;

    let empty = LiteralFoldPolicy::empty();
    assert_eq!(empty.canonical_bits(), 0);
    assert!(!empty.contains(empty));
    assert!(!LiteralFoldPolicy::EXACT_ADD.contains(empty));
    assert_eq!(LiteralFoldPolicy::from_canonical_bits(0), None);
    assert_eq!(LiteralFoldPolicy::from_canonical_bits(1 << 23), None);

    let combined =
        LiteralFoldPolicy::EXACT_ADD.union(LiteralFoldPolicy::SATURATING_SUBTRACT_UPPER_BOUND);
    assert!(combined.contains(LiteralFoldPolicy::EXACT_ADD));
    assert!(combined.contains(LiteralFoldPolicy::SATURATING_SUBTRACT_UPPER_BOUND));
    assert!(!combined.contains(LiteralFoldPolicy::COMPARE));
    assert_eq!(
        LiteralFoldPolicy::from_canonical_bits(combined.canonical_bits()),
        Some(combined)
    );
    let all = LiteralFoldPolicy::from_canonical_bits((1 << 23) - 1).unwrap();
    assert!(all.contains(combined));
}
