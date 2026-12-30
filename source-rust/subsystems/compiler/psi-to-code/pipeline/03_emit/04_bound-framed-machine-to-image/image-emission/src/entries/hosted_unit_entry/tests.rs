// Unit tests for `hosted_unit_entry`: verifies loader-stack and AArch64 owned-stack shim
// validation plus PE32+, ELF64, and Mach-O `LC_MAIN` header entry-point checks.

pub(super) const EXIT_THUNK: u64 = 0x9000;

pub(super) fn placed_hosted_code(
    target: target::NativeTarget,
    mode: machine_code::hosted_entry::HostedEntryMode,
    address: u64,
    entry: u64,
    scratch: u64,
    stack_top: u64,
) -> Vec<u8> {
    use entry_planning::test_support::hosted_entry::plan_hosted_entry;
    use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol, HostedEntryMode};
    use placement::encoding::test_support::encode_hosted_entry;
    let code = encode_hosted_entry(plan_hosted_entry(target, mode, &[]).unwrap()).unwrap();
    let mut bytes = code.bytes;
    for fixup in code.fixups {
        let destination = match fixup.destination {
            EntrySymbol::Body => entry,
            EntrySymbol::Scratch => scratch,
            EntrySymbol::StackTop => stack_top,
            // The loader checker sees the exit call before image relocation.
            EntrySymbol::Import(0)
                if mode == machine_code::hosted_entry::HostedEntryMode::LoaderStack =>
            {
                continue;
            }
            EntrySymbol::Import(0) if mode == HostedEntryMode::OwnedStack => EXIT_THUNK,
            EntrySymbol::PrivateRam(_)
            | EntrySymbol::ObservationHeader(_)
            | EntrySymbol::Import(_) => panic!("unexpected unit entry address"),
        };
        let origin = address + fixup.offset as u64;
        let field = &mut bytes[fixup.offset..fixup.offset + 4];
        let mut word = u32::from_le_bytes(field.try_into().unwrap());
        match fixup.kind {
            EntryFixupKind::X86Relative32 => {
                word = i32::try_from(destination as i128 - origin as i128 - 4).unwrap() as u32
            }
            EntryFixupKind::Aarch64Branch26 => {
                word |= ((destination as i128 - origin as i128) / 4) as u32 & 0x03ff_ffff
            }
            EntryFixupKind::Aarch64Page21 => {
                let pages = ((destination & !4095) as i128 - (origin & !4095) as i128) / 4096;
                let value = pages as u32 & 0x1f_ffff;
                word |= (value & 3) << 29 | (value >> 2) << 5;
            }
            EntryFixupKind::Aarch64PageOffset12 => word |= (destination as u32 & 4095) << 10,
        }
        field.copy_from_slice(&word.to_le_bytes());
    }
    bytes
}

#[test]
fn planned_loader_entries_preserve_all_hosted_target_encodings() {
    use machine_code::hosted_entry::HostedEntryMode;
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::macos_x64(),
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::windows_x64(),
        target::NativeTarget::windows_arm64(),
    ] {
        for (address, entry) in [(0x4000, 0x1000), (0x2000, 0x7800)] {
            let bytes =
                placed_hosted_code(target, HostedEntryMode::LoaderStack, address, entry, 0, 0);
            assert!(
                crate::hosted_loader::matches_entry(
                    target,
                    address as usize,
                    entry as usize,
                    &bytes
                ),
                "{target:?}"
            );
            assert!(!crate::hosted_loader::matches_entry(
                target,
                address as usize,
                entry as usize + 4,
                &bytes
            ));
            for index in 0..bytes.len() {
                let mut modified = bytes.clone();
                modified[index] ^= 1;
                assert!(
                    !crate::hosted_loader::matches_entry(
                        target,
                        address as usize,
                        entry as usize,
                        &modified
                    ),
                    "{target:?} changed byte at {index}"
                );
            }
        }
    }
}

#[test]
fn planned_aarch64_owned_entries_pass_independent_byte_and_address_checks() {
    use machine_code::hosted_entry::HostedEntryMode;
    let partitions = crate::entries::hosted_entry_storage::HostedEntryPartitions {
        saved_continuation_offset: 0,
        stack_offset: 16,
        stack_byte_count: 9 * 1024 * 1024,
        allocation_offset: 16 + 9 * 1024 * 1024,
        end_offset: 16 + 9 * 1024 * 1024,
    };
    for target in [
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::windows_arm64(),
    ] {
        for address in [0x1000, 0x1ffc] {
            let entry = 0x6000;
            let bss = 0x30000;
            let bytes = placed_hosted_code(
                target,
                HostedEntryMode::OwnedStack,
                address,
                entry,
                bss,
                bss + partitions.allocation_offset,
            );
            let validate = |bytes: &[u8], destination| {
                crate::entries::hosted_receiver::instructions::validate_aarch64(
                    target,
                    bytes,
                    address,
                    destination,
                    bss,
                    partitions,
                    &[],
                    (target == target::NativeTarget::windows_arm64()).then_some(EXIT_THUNK),
                )
            };
            validate(&bytes, entry).unwrap();
            assert!(validate(&bytes, entry + 4).is_err());
            for bit in 0..bytes.len() * 8 {
                let mut corrupt = bytes.clone();
                corrupt[bit / 8] ^= 1 << (bit % 8);
                assert!(validate(&corrupt, entry).is_err(), "{target:?} bit {bit}");
            }
        }
    }
}

use super::{elf_entry_points_to, main_points_to, pe_entry_points_to};
#[test]
fn darwin_main_requires_exact_adapter_offset_and_target_header() {
    let mut bytes = vec![0u8; 208];
    for (offset, word) in [
        (0, 0xfeed_facfu32),
        (4, 0x0100_000c),
        (16, 2),
        (20, 176),
        (32, 0x19),
        (36, 152),
        (96, 1),
        (152, 4096),
        (184, 0x8000_0028),
        (188, 24),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
    }
    bytes[104..120].copy_from_slice(b"__text\0\0\0\0\0\0\0\0\0\0");
    bytes[192..192 + 8].copy_from_slice(&4160u64.to_le_bytes());
    let arm64 = target::NativeTarget::macos_arm64();
    assert!(main_points_to(&bytes, 64, arm64));
    assert!(!main_points_to(&bytes, 68, arm64));
    assert!(!main_points_to(
        &bytes,
        64,
        target::NativeTarget::macos_x64()
    ));
    assert!(!main_points_to(
        &bytes,
        64,
        target::NativeTarget::linux_x64()
    ));
    let mut intel = bytes.clone();
    intel[4..4 + 4].copy_from_slice(&0x0100_0007u32.to_le_bytes());
    assert!(main_points_to(
        &intel,
        64,
        target::NativeTarget::macos_x64()
    ));
    assert!(!main_points_to(&intel, 64, arm64));
    for offset in [0, 4, 16, 20, 36, 96, 104, 152, 184, 188, 192] {
        let mut hostile = bytes.clone();
        hostile[offset] ^= 1;
        assert!(!main_points_to(&hostile, 64, arm64), "offset {offset}");
    }
    assert!(!main_points_to(&bytes[..207], 64, arm64));
}
#[test]
fn windows_pe_entry_selects_the_exact_adapter_bytes() {
    let shim = vec![0x90; 16];
    for (target, machine) in [
        (target::NativeTarget::windows_x64(), 0x8664u16),
        (target::NativeTarget::windows_arm64(), 0xaa64u16),
    ] {
        let other_target = if target == target::NativeTarget::windows_x64() {
            target::NativeTarget::windows_arm64()
        } else {
            target::NativeTarget::windows_x64()
        };
        let mut bytes = vec![0u8; 0x400];
        bytes[0..2].copy_from_slice(b"MZ");
        bytes[0x3c..0x3c + 4].copy_from_slice(&0x80u32.to_le_bytes());
        bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
        let coff = 0x84;
        bytes[coff..coff + 2].copy_from_slice(&machine.to_le_bytes());
        bytes[coff + 2..coff + 2 + 2].copy_from_slice(&1u16.to_le_bytes());
        bytes[coff + 16..coff + 16 + 2].copy_from_slice(&240u16.to_le_bytes());
        let optional = coff + 20;
        bytes[optional..optional + 2].copy_from_slice(&0x20bu16.to_le_bytes());
        bytes[optional + 16..optional + 16 + 4].copy_from_slice(&0x1020u32.to_le_bytes());
        let header = optional + 240;
        bytes[header..header + 8].copy_from_slice(b".text\0\0\0");
        bytes[header + 12..header + 12 + 4].copy_from_slice(&0x1000u32.to_le_bytes());
        bytes[header + 16..header + 16 + 4].copy_from_slice(&0x200u32.to_le_bytes());
        bytes[header + 20..header + 20 + 4].copy_from_slice(&0x200u32.to_le_bytes());
        bytes[0x220..0x230].copy_from_slice(&shim);
        assert!(pe_entry_points_to(&bytes, target, 0x20, &shim));
        assert!(!pe_entry_points_to(&bytes, other_target, 0x20, &shim));
        assert!(!pe_entry_points_to(
            &bytes,
            target::NativeTarget::linux_arm64(),
            0x20,
            &shim
        ));
        assert!(!pe_entry_points_to(&bytes, target, 0x24, &shim));
        assert!(!pe_entry_points_to(&bytes, target, 0x20, &[0x91; 16]));
        for offset in [
            0,
            0x3c,
            0x80,
            coff,
            coff + 16,
            optional,
            optional + 16,
            header,
            header + 12,
            header + 20,
            0x220,
        ] {
            let mut hostile = bytes.clone();
            hostile[offset] ^= 1;
            assert!(
                !pe_entry_points_to(&hostile, target, 0x20, &shim),
                "{target:?} offset {offset:#x}"
            );
        }
        assert!(!pe_entry_points_to(&bytes[..0x22f], target, 0x20, &shim));
    }
}
#[test]
fn linux_elf_entry_selects_the_exact_adapter_bytes() {
    let shim = vec![0x90; 19];
    let text_address = 0x401000u64;
    let mut bytes = vec![0u8; 0x2000];
    bytes[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    bytes[4] = 2;
    bytes[5] = 1;
    bytes[16..16 + 2].copy_from_slice(&2u16.to_le_bytes());
    bytes[18..18 + 2].copy_from_slice(&62u16.to_le_bytes());
    bytes[24..32].copy_from_slice(&(text_address + 0x140).to_le_bytes());
    bytes[32..32 + 8].copy_from_slice(&64u64.to_le_bytes());
    bytes[54..54 + 2].copy_from_slice(&56u16.to_le_bytes());
    bytes[56..56 + 2].copy_from_slice(&2u16.to_le_bytes());
    bytes[64..64 + 4].copy_from_slice(&1u32.to_le_bytes());
    bytes[68..68 + 4].copy_from_slice(&5u32.to_le_bytes());
    bytes[72..72 + 8].copy_from_slice(&0u64.to_le_bytes());
    bytes[80..80 + 8].copy_from_slice(&0x400000u64.to_le_bytes());
    bytes[96..96 + 8].copy_from_slice(&0x1200u64.to_le_bytes());
    bytes[120..120 + 4].copy_from_slice(&1u32.to_le_bytes());
    bytes[124..124 + 4].copy_from_slice(&6u32.to_le_bytes());
    bytes[128..128 + 8].copy_from_slice(&0x2000u64.to_le_bytes());
    bytes[136..136 + 8].copy_from_slice(&0x402000u64.to_le_bytes());
    bytes[152..152 + 8].copy_from_slice(&0x100u64.to_le_bytes());
    bytes[0x1140..0x1140 + 19].copy_from_slice(&shim);
    assert!(elf_entry_points_to(&bytes, 62, text_address, 0x140, &shim));
    assert!(!elf_entry_points_to(&bytes, 62, text_address, 0x144, &shim));
    assert!(!elf_entry_points_to(
        &bytes,
        183,
        text_address,
        0x140,
        &shim
    ));
    assert!(!elf_entry_points_to(
        &bytes,
        62,
        text_address,
        0x140,
        &[0x91; 19]
    ));
    for offset in [0, 4, 16, 18, 24, 64, 68, 0x1140] {
        let mut hostile = bytes.clone();
        hostile[offset] ^= 1;
        assert!(
            !elf_entry_points_to(&hostile, 62, text_address, 0x140, &shim),
            "offset {offset:#x}"
        );
    }
    assert!(!elf_entry_points_to(
        &bytes[..0x1140 + 18],
        62,
        text_address,
        0x140,
        &shim
    ));
}
