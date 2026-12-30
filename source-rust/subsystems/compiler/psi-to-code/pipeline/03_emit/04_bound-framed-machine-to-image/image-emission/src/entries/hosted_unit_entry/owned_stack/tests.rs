// Unit tests for `owned_stack`: verifies x86-64 owned-stack switch validation and single-bit
// mutation rejection across Windows, Linux, and macOS.

use super::super::tests::{EXIT_THUNK, placed_hosted_code};
use super::*;
use machine_code::hosted_entry::HostedEntryMode;

#[test]
fn stack_switch_replay_rejects_changed_backing_call_restore_and_completion() {
    let address = 0x10000u64;
    let entry = 0x8000u64;
    let bss = 0x30000u64;
    let partitions = HostedEntryPartitions {
        saved_continuation_offset: 0,
        stack_offset: 16,
        stack_byte_count: 9 * 1024 * 1024,
        allocation_offset: 16 + 9 * 1024 * 1024,
        end_offset: 16 + 9 * 1024 * 1024,
    };
    for target in [
        target::NativeTarget::windows_x64(),
        target::NativeTarget::linux_x64(),
        target::NativeTarget::macos_x64(),
    ] {
        let bytes = placed_hosted_code(
            target,
            HostedEntryMode::OwnedStack,
            address,
            entry,
            bss,
            bss + partitions.allocation_offset,
        );
        let exit = (target == target::NativeTarget::windows_x64()).then_some(EXIT_THUNK);
        validate_x86_64(target, &bytes, address, entry, bss, partitions, exit).unwrap();
        if exit.is_some() {
            assert!(
                validate_x86_64(target, &bytes, address, entry, bss, partitions, None).is_err()
            );
            assert!(
                validate_x86_64(
                    target,
                    &bytes,
                    address,
                    entry,
                    bss,
                    partitions,
                    Some(EXIT_THUNK + 4)
                )
                .is_err()
            );
        }
        if target == target::NativeTarget::linux_x64() {
            assert_eq!(&bytes[26..28], &[0x31, 0xff]);
            let mut overlong = bytes.clone();
            overlong.splice(26..28, [0xbf, 0, 0, 0, 0]);
            assert!(
                validate_x86_64(target, &overlong, address, entry, bss, partitions, exit).is_err()
            );
        }
        for bit in 0..bytes.len() * 8 {
            let mut changed = bytes.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_x86_64(target, &changed, address, entry, bss, partitions, exit).is_err(),
                "{target:?} bit {bit}"
            );
        }
        assert!(
            validate_x86_64(target, &bytes, address, entry, bss + 16, partitions, exit).is_err()
        );
        assert!(
            validate_x86_64(target, &bytes, address, entry + 4, bss, partitions, exit).is_err()
        );
        assert!(
            validate_x86_64(
                target,
                &bytes[..bytes.len() - 1],
                address,
                entry,
                bss,
                partitions,
                exit
            )
            .is_err()
        );
    }
}
