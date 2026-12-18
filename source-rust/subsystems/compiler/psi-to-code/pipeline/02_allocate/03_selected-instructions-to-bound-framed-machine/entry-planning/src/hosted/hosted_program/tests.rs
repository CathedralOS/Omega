// Unit tests for `plan_storage` stack alignment, overhead rounding, and malformed `PrivateRamExtent` rejection.
use super::*;

#[test]
fn fixed_stack_closes_overhead_alignment_and_minimum_storage() {
    let target = target::NativeTarget::windows_x64();
    let recipe = PrivateRamExtent {
        alignment: 64,
        contents_bytes: 3,
        observation_header_bytes: 5,
    };
    let plan = plan_storage(target, Some(1), 40, [recipe].into_iter()).unwrap();
    assert_eq!(plan.stack_byte_count, 64);
    assert_eq!(plan.private_ram, [recipe]);
    assert!(plan_storage(target, None, 40, [].into_iter()).is_err());
    assert!(plan_storage(target, Some(u64::MAX), 40, [].into_iter()).is_err());
    for bad in [
        PrivateRamExtent {
            alignment: 0,
            ..recipe
        },
        PrivateRamExtent {
            alignment: 3,
            ..recipe
        },
        PrivateRamExtent {
            contents_bytes: u64::MAX,
            ..recipe
        },
        PrivateRamExtent {
            observation_header_bytes: u64::MAX,
            ..recipe
        },
    ] {
        assert!(plan_storage(target, Some(1), 40, [bad].into_iter()).is_err());
    }
}
