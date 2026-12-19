// Unit tests for `owned_stack`: verifies x86-64 owned-stack switch validation and single-bit
// mutation rejection across Windows, Linux, and macOS.

use super::*;
use crate::entries::hosted_entry_storage::HostedEntryStorage;

#[test]
fn stack_switch_replay_rejects_changed_backing_call_restore_and_completion() {
    let mut symbols = arena::Arena::new();
    let scratch = symbols.insert(native_object::SymbolPlan::default());
    let stack_top = symbols.insert(native_object::SymbolPlan::default());
    let storage = HostedEntryStorage {
        scratch,
        stack_top,
        private_ram: Vec::new(),
        observation_headers: Vec::new(),
    };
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
        use entry_planning::test_support::hosted_entry::plan_hosted_entry;
        use machine_code::hosted_entry::{EntrySymbol, HostedEntryMode};
        use placement::encoding::test_support::encode_hosted_entry;
        let plan = plan_hosted_entry(target, HostedEntryMode::OwnedStack, &[]).unwrap();
        let encoded = encode_hosted_entry(plan).unwrap();
        let mut bytes = encoded.bytes;
        let mut pointers = Vec::new();
        for fixup in encoded.fixups {
            match fixup.destination {
                EntrySymbol::Body => {
                    let delta =
                        i32::try_from(entry as i128 - address as i128 - fixup.offset as i128 - 4)
                            .unwrap();
                    bytes[fixup.offset..fixup.offset + 4].copy_from_slice(&delta.to_le_bytes());
                }
                EntrySymbol::Scratch => pointers.push((fixup.offset, storage.scratch)),
                EntrySymbol::StackTop => pointers.push((fixup.offset, storage.stack_top)),
                EntrySymbol::PrivateRam(_)
                | EntrySymbol::ObservationHeader(_)
                | EntrySymbol::Import(_) => panic!("unexpected unit entry relocation"),
            }
        }
        for (field, symbol) in pointers {
            let destination = if symbol == scratch {
                bss
            } else {
                bss + partitions.allocation_offset
            };
            let displacement =
                i32::try_from(destination as i128 - (address + field as u64 + 4) as i128).unwrap();
            bytes[field..field + 4].copy_from_slice(&displacement.to_le_bytes());
        }
        validate_x86_64(target, &bytes, address, entry, bss, partitions).unwrap();
        if target == target::NativeTarget::linux_x64() {
            assert_eq!(&bytes[26..28], &[0x31, 0xff]);
            let mut overlong = bytes.clone();
            overlong.splice(26..28, [0xbf, 0, 0, 0, 0]);
            assert!(validate_x86_64(target, &overlong, address, entry, bss, partitions).is_err());
        }
        for bit in 0..bytes.len() * 8 {
            let mut changed = bytes.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_x86_64(target, &changed, address, entry, bss, partitions).is_err(),
                "{target:?} bit {bit}"
            );
        }
        assert!(validate_x86_64(target, &bytes, address, entry, bss + 16, partitions).is_err());
        assert!(validate_x86_64(target, &bytes, address, entry + 4, bss, partitions).is_err());
        assert!(
            validate_x86_64(
                target,
                &bytes[..bytes.len() - 1],
                address,
                entry,
                bss,
                partitions
            )
            .is_err()
        );
    }
}
