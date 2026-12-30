// Unit tests for Step 2 dynamic ELF relocation classification, `.rela.dyn` encoding, `.got.plt` header layout, and AArch64 fixup alignment checks.

use super::{classify_import_relocations, resolve_dynamic_relocations};
use crate::image_elf::dynamic_layout::{DynamicSectionIndex, plan_dynamic_layout};
use crate::image_elf::imports::canonical_referenced_imports;
use crate::image_elf::test_support::{
    IMPORTS, UTF8_IMPORTS, dynamic_import_inputs, text_entry, versioned_import,
};
use image::{FinalImageRelocation, FinalImageSection};
use native_object::RelocationKind;
use target::TargetProfile;

#[test]
fn data_slot_import_relocations_emit_exact_general_rela_rows() {
    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let mut image = crate::image_elf::test_support::import_image(target, 8, 2);
        image.memory.data = vec![0; 16].into();
        text_entry(&mut image, 0);
        let symbol = versioned_import(
            &mut image,
            "__omega_data_sym",
            b"libdata.so",
            b"data_entry",
            b"V1",
            target,
            "valid",
        );
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 8,
                byte_width: 8,
                symbol_handle: symbol,
                addend: 12,
                kind: RelocationKind::Absolute64,
            });
        let interp = crate::image_elf::test_support::interpreter(target);
        let plan = plan_dynamic_layout(&image, &interp).unwrap();
        let resolved = resolve_dynamic_relocations(&image, &plan).unwrap();
        assert_eq!(plan.linkage.general_relocations.len(), 1);
        assert_eq!(resolved.rela_dyn_bytes.len(), 24);
        let r_offset = u64::from_le_bytes(resolved.rela_dyn_bytes[0..8].try_into().unwrap());
        let r_info = u64::from_le_bytes(resolved.rela_dyn_bytes[8..16].try_into().unwrap());
        let r_addend = i64::from_le_bytes(resolved.rela_dyn_bytes[16..24].try_into().unwrap());
        assert_eq!(r_offset, plan.image_layout.data_address + 8);
        assert_eq!(r_info >> 32, 1);
        assert_eq!(
            r_info & 0xffff_ffff,
            match target {
                TargetProfile::LinuxX64 => 1,
                TargetProfile::LinuxArm64 => 257,
                TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::IosArm64
                | TargetProfile::IosArm64Simulator
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
                | TargetProfile::UefiX64
                | TargetProfile::CrossPlatformCli
                | TargetProfile::LocalUnchecked
                | TargetProfile::AlphaBootstrap
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm32Freestanding
                | TargetProfile::Wasm32WasiP2
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm64Freestanding
                | TargetProfile::LinuxRiscv64 => unreachable!(),
            }
        );
        assert_eq!(r_addend, 12);
    }
}

#[test]
fn malformed_call_placeholders_and_overlapping_relocations_reject() {
    let target = TargetProfile::LinuxX64;
    let (mut bad_opcode, _, imports) =
        dynamic_import_inputs(target, &IMPORTS, "__omega_bad_", "valid", "valid");
    let bindings = crate::image_elf::dynamic_tables::build_dynamic_import_tables(
        &imports,
        b"/lib64/ld-linux-x86-64.so.2",
    )
    .unwrap()
    .contents
    .bindings;
    bad_opcode.memory.text[0] = 0x90;
    assert!(classify_import_relocations(target, &bad_opcode, &imports, &bindings).is_err());

    let mut unaligned_data = crate::image_elf::test_support::import_image(target, 8, 1);
    unaligned_data.memory.data = vec![0; 16].into();
    let symbol = versioned_import(
        &mut unaligned_data,
        "__omega_unaligned",
        b"liba.so",
        b"sym",
        b"V1",
        target,
        "valid",
    );
    unaligned_data
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset: 4,
            byte_width: 8,
            symbol_handle: symbol,
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    let imports = canonical_referenced_imports(&unaligned_data).unwrap();
    let bindings = crate::image_elf::dynamic_tables::build_dynamic_import_tables(
        &imports,
        b"/lib64/ld-linux-x86-64.so.2",
    )
    .unwrap()
    .contents
    .bindings;
    assert!(classify_import_relocations(target, &unaligned_data, &imports, &bindings).is_err());
}

#[test]
fn got_plt_header_words_and_import_custody_match_target_abi() {
    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let (mut image, interp, _) =
            dynamic_import_inputs(target, &UTF8_IMPORTS, "__omega_got_", "valid", "valid");
        text_entry(&mut image, 0);
        let plan = plan_dynamic_layout(&image, &interp).unwrap();
        let resolved = resolve_dynamic_relocations(&image, &plan).unwrap();
        let got0 = u64::from_le_bytes(resolved.got_plt_bytes[0..8].try_into().unwrap());
        let got1 = u64::from_le_bytes(resolved.got_plt_bytes[8..16].try_into().unwrap());
        let got2 = u64::from_le_bytes(resolved.got_plt_bytes[16..24].try_into().unwrap());
        assert_eq!(got1, 0);
        assert_eq!(got2, 0);
        match target {
            TargetProfile::LinuxX64 => assert_eq!(
                got0,
                plan.section(DynamicSectionIndex::DynamicTable)
                    .virtual_address
            ),
            TargetProfile::LinuxArm64 => assert_eq!(got0, 0),
            TargetProfile::MacosArm64
            | TargetProfile::MacosX64
            | TargetProfile::IosArm64
            | TargetProfile::IosArm64Simulator
            | TargetProfile::WindowsX64
            | TargetProfile::WindowsArm64
            | TargetProfile::UefiX64
            | TargetProfile::CrossPlatformCli
            | TargetProfile::LocalUnchecked
            | TargetProfile::AlphaBootstrap
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm32Freestanding
            | TargetProfile::Wasm32WasiP2
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm64Freestanding
            | TargetProfile::LinuxRiscv64 => unreachable!(),
        }
        assert_eq!(resolved.import_data_regions.regions.len(), IMPORTS.len());
    }
}

#[test]
fn apply_fixup_rejects_misaligned_aarch64_sites_and_targets() {
    use super::{FixupKind, apply_fixup};

    // Negative: misaligned offset or source_address on ADRP/BL must fail even when
    // target - source is a multiple of 4.
    let mut bytes = [0u8; 12];
    assert!(
        apply_fixup(
            &mut bytes,
            2,
            FixupKind::Aarch64Page21,
            0x40_1000,
            0x40_2000
        )
        .is_err()
    );
    assert!(
        apply_fixup(
            &mut bytes,
            0,
            FixupKind::Aarch64Page21,
            0x40_1002,
            0x40_2000
        )
        .is_err()
    );
    assert!(
        apply_fixup(
            &mut bytes,
            0,
            FixupKind::Aarch64Branch26,
            0x40_1002,
            0x40_1006
        )
        .is_err()
    );
    assert!(
        apply_fixup(
            &mut bytes,
            0,
            FixupKind::Aarch64Branch26,
            0x40_1000,
            0x40_1002
        )
        .is_err()
    );

    // Positive twins: 4-byte aligned offset, source_address, and branch target succeed.
    let mut adrp = 0x9000_0010u32.to_le_bytes();
    assert!(apply_fixup(&mut adrp, 0, FixupKind::Aarch64Page21, 0x40_1000, 0x40_2000).is_ok());
    let mut bl = 0x9400_0000u32.to_le_bytes();
    assert!(apply_fixup(&mut bl, 0, FixupKind::Aarch64Branch26, 0x40_1000, 0x40_1004).is_ok());
}
