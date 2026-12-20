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

#[test]
fn linux_stack_selection_includes_the_wrapper_and_fails_closed_on_overflow() {
    use machine_code::hosted_entry::LinuxStack;
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
    ] {
        for mode in [
            HostedEntryMode::LoaderStack,
            HostedEntryMode::LinuxArguments,
        ] {
            let overhead = crate::hosted_entry::loader_call_overhead(target, mode);
            let limit = target.loader_stack_supply_bytes(0).unwrap()
                - target::LOADER_STACK_HEADROOM_BYTES
                - overhead;
            for hosted in [true, false] {
                let plan = |frames| LinuxStack::plan(target, frames, overhead, hosted);
                assert_eq!(plan(limit), Some(LinuxStack::Initial));
                let Some(LinuxStack::Mapped { mapping_bytes }) = plan(limit + 1) else {
                    panic!("expected guarded mapping")
                };
                assert_eq!(mapping_bytes % LinuxStack::GUARD, 0);
                let margin = if hosted {
                    8 << 20
                } else {
                    target::LOADER_STACK_HEADROOM_BYTES
                };
                assert!(mapping_bytes > limit + overhead + margin + LinuxStack::GUARD);
                assert_eq!(plan(u64::MAX), None);
                assert_eq!(plan(i64::MAX as u64), None);
            }
        }
    }
}
