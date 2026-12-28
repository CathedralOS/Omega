// Unit tests for Step 3 dynamic ELF64 byte emission, callback relocation resolution, custody retention on error, and fragment disjointness.

use super::emit_elf_dynamic_executable;
use crate::image_elf::constants::elf_page_size;
use crate::image_elf::test_support::{
    IMPORTS, UTF8_IMPORTS, dynamic_import_inputs, import_fixture_interpreter_path,
    import_with_text_relocations, interpreter, text_entry,
};
use arena::Handle;
use image::{
    FinalImage, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation, FinalImageSection,
    FinalImageSymbol,
};
use native_object::{RelocationKind, SymbolKind};
use target::{TargetProfile, normalize_elf_interpreter_plan};

const PRIVATE_CALLBACK_OFFSET: usize = 40;
const CALLBACK_MATERIALIZATION_OFFSET: usize = 8;
const CALLBACK_POINTER_DATA_OFFSET: usize = 8;

fn read_u16(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes(bytes[offset..offset + 2].try_into().unwrap())
}

fn read_u32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn read_u64(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

fn callback_image(target: TargetProfile) -> FinalImage {
    let mut image = FinalImage::with_capacity(
        target.native_target(),
        FinalImageMemory {
            text: vec![0; 64],
            data: (0_u8..24).map(|byte| byte.wrapping_add(0x30)).collect(),
            bss_size: 16,
            bss_alignment: 8,
        },
        Handle::invalid(),
        3,
        1,
        4,
    );
    image.memory.data[CALLBACK_POINTER_DATA_OFFSET..CALLBACK_POINTER_DATA_OFFSET + 8].fill(0);
    text_entry(&mut image, 24);
    let private_callback = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "__omega_private_callback".into(),
        section: FinalImageSection::Text,
        offset: PRIVATE_CALLBACK_OFFSET,
        size: 8,
        kind: SymbolKind::Function,
    });
    let import = crate::image_elf::test_support::versioned_import(
        &mut image,
        "__omega_callback_registrar",
        b"libcallback-registrar.so",
        b"register_callback",
        b"CALLBACK_1",
        target,
        "versioned import locator",
    );

    let mut relocate = |section, offset, byte_width, symbol_handle, kind| {
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section,
                offset,
                byte_width,
                symbol_handle,
                addend: 0,
                kind,
            });
    };
    match target {
        TargetProfile::LinuxX64 => {
            relocate(
                FinalImageSection::Text,
                1,
                4,
                import,
                RelocationKind::X86_64Relative32,
            );
            relocate(
                FinalImageSection::Text,
                CALLBACK_MATERIALIZATION_OFFSET + 3,
                4,
                private_callback,
                RelocationKind::X86_64Relative32,
            );
            image.memory.text[0] = 0xe8;
            image.memory.text[CALLBACK_MATERIALIZATION_OFFSET..CALLBACK_MATERIALIZATION_OFFSET + 3]
                .copy_from_slice(&[0x48, 0x8d, 0x05]);
        }
        TargetProfile::LinuxArm64 => {
            relocate(
                FinalImageSection::Text,
                0,
                4,
                import,
                RelocationKind::Aarch64Branch26,
            );
            relocate(
                FinalImageSection::Text,
                CALLBACK_MATERIALIZATION_OFFSET,
                4,
                private_callback,
                RelocationKind::Aarch64Page21,
            );
            relocate(
                FinalImageSection::Text,
                CALLBACK_MATERIALIZATION_OFFSET + 4,
                4,
                private_callback,
                RelocationKind::Aarch64PageOffset12,
            );
            image.memory.text[0..4].copy_from_slice(&[0, 0, 0, 0x94]);
            image.memory.text[CALLBACK_MATERIALIZATION_OFFSET..CALLBACK_MATERIALIZATION_OFFSET + 8]
                .copy_from_slice(&[0, 0, 0, 0x90, 0, 0, 0, 0x91]);
        }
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
    relocate(
        FinalImageSection::Data,
        CALLBACK_POINTER_DATA_OFFSET,
        8,
        private_callback,
        RelocationKind::Absolute64,
    );
    image
}

fn file_offset_of(file: &[u8], address: u64) -> usize {
    const PT_LOAD: u32 = 1;
    let phoff = read_u64(file, 32) as usize;
    let phentsize = usize::from(read_u16(file, 54));
    let phnum = usize::from(read_u16(file, 56));
    for index in 0..phnum {
        let header = phoff + index * phentsize;
        if read_u32(file, header) != PT_LOAD {
            continue;
        }
        let file_offset = read_u64(file, header + 8);
        let virtual_address = read_u64(file, header + 16);
        let file_size = read_u64(file, header + 32);
        if (virtual_address..virtual_address + file_size).contains(&address) {
            return (file_offset + (address - virtual_address)) as usize;
        }
    }
    panic!("address 0x{address:x} is not file-backed by any PT_LOAD segment");
}

fn materialized_callback_address(target: TargetProfile, text: &[u8], text_address: u64) -> u64 {
    let instruction_address = text_address + CALLBACK_MATERIALIZATION_OFFSET as u64;
    match target {
        TargetProfile::LinuxX64 => {
            let displacement = read_u32(text, CALLBACK_MATERIALIZATION_OFFSET + 3).cast_signed();
            (instruction_address + 7).wrapping_add_signed(i64::from(displacement))
        }
        TargetProfile::LinuxArm64 => {
            let adrp = read_u32(text, CALLBACK_MATERIALIZATION_OFFSET);
            let add = read_u32(text, CALLBACK_MATERIALIZATION_OFFSET + 4);
            let page_immediate = (((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 0b11);
            let signed_pages = i64::from(((page_immediate << 11) as i32) >> 11);
            let page = (instruction_address & !0xfff).wrapping_add_signed(signed_pages * 4096);
            page + u64::from((add >> 10) & 0xfff)
        }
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
}

#[test]
fn dynamic_image_resolves_callback_address_and_data_pointer_to_the_private_function() {
    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let admitted = emit_elf_dynamic_executable(callback_image(target), interpreter(target))
            .expect("import-bearing image with a private callback emits");
        let output = admitted.output();
        let text_address = output.final_image_layout.text_address;
        let data_address = output.final_image_layout.data_address;
        let private_callback = text_address + PRIVATE_CALLBACK_OFFSET as u64;

        assert_eq!(
            materialized_callback_address(target, &output.final_text_bytes, text_address),
            private_callback
        );
        assert_eq!(
            read_u64(&output.final_data_bytes, CALLBACK_POINTER_DATA_OFFSET),
            private_callback
        );
        let text_file_offset = file_offset_of(&output.bytes, text_address);
        assert_eq!(
            &output.bytes[text_file_offset..text_file_offset + 64],
            output.final_text_bytes.as_ref()
        );
        let data_file_offset = file_offset_of(&output.bytes, data_address);
        assert_eq!(
            read_u64(
                &output.bytes,
                data_file_offset + CALLBACK_POINTER_DATA_OFFSET
            ),
            private_callback
        );
        assert_eq!(
            output.final_text_bytes.as_ptr(),
            output.bytes[text_file_offset..].as_ptr()
        );
        assert_eq!(
            output.final_data_bytes.as_ptr(),
            output.bytes[data_file_offset..].as_ptr()
        );
        assert_eq!(
            admitted.image().memory.text.as_slice(),
            output.final_text_bytes.as_slice()
        );
        assert_eq!(
            admitted.image().memory.data.as_slice(),
            output.final_data_bytes.as_slice()
        );

        let payloads = [
            output.bytes.as_ptr(),
            output.final_text_bytes.as_ptr(),
            output.final_data_bytes.as_ptr(),
            output.final_import_data_bytes.as_ptr(),
        ];
        let regions = (
            output.executable_regions.regions.as_ptr(),
            output.data_regions.regions.as_ptr(),
            output.import_data_regions.regions.as_ptr(),
        );
        let emitted = admitted.into_emitted();
        let output = emitted.output();
        assert_eq!(
            payloads,
            [
                output.bytes.as_ptr(),
                output.final_text_bytes.as_ptr(),
                output.final_data_bytes.as_ptr(),
                output.final_import_data_bytes.as_ptr()
            ]
        );
        assert_eq!(
            regions,
            (
                output.executable_regions.regions.as_ptr(),
                output.data_regions.regions.as_ptr(),
                output.import_data_regions.regions.as_ptr()
            )
        );
    }
}

#[test]
fn both_linux_targets_emit_deterministic_elf64_headers_sections_and_dynamic_tags() {
    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let (mut image, _, _) =
            dynamic_import_inputs(target, &UTF8_IMPORTS, "__omega_e2e_", "valid", "valid");
        text_entry(&mut image, 0);
        let interp = normalize_elf_interpreter_plan(
            import_fixture_interpreter_path(target).to_vec(),
            target,
        )
        .unwrap();
        let first = emit_elf_dynamic_executable(image.clone(), interp.clone()).unwrap();
        let second = emit_elf_dynamic_executable(image, interp).unwrap();
        assert_eq!(first.output().bytes, second.output().bytes);

        let bytes = &first.output().bytes;
        assert!(bytes.starts_with(b"\x7fELF\x02\x01\x01"));
        assert_eq!(read_u16(bytes, 16), 2);
        assert_eq!(
            read_u16(bytes, 18),
            match target {
                TargetProfile::LinuxX64 => 62,
                TargetProfile::LinuxArm64 => 183,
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
        assert_eq!(read_u16(bytes, 56), 5);
        assert_eq!(read_u16(bytes, 60), 14);
        assert_eq!(read_u16(bytes, 62), 13);

        // Check that every PT_LOAD segment honours its target's page alignment.
        let page_size = elf_page_size(target.native_target().architecture);
        for index in 1..=3 {
            let ph = 64 + index * 56;
            assert_eq!(read_u32(bytes, ph), 1);
            assert_eq!(read_u64(bytes, ph + 48), page_size);
        }
        assert_eq!(
            first.output().import_data_regions.regions.len(),
            UTF8_IMPORTS.len()
        );
    }
}

#[test]
fn non_utf8_import_symbol_rejects_with_custody_in_relocation_resolution() {
    let target = TargetProfile::LinuxX64;
    let (mut image, interp, _) =
        dynamic_import_inputs(target, &IMPORTS, "__omega_raw_", "valid", "valid");
    text_entry(&mut image, 0);
    let error = emit_elf_dynamic_executable(image, interp)
        .expect_err("non-UTF-8 symbol in GOT region custody must reject");
    assert_eq!(error.stage(), "relocation-resolution");
    assert_eq!(
        error.diagnostic().refusal_kind,
        Some(diagnostics::RefusalKind::Native(
            diagnostics::NativeRefusalKind::ElfImageEmissionFailed
        ))
    );
}

#[test]
fn mixed_versioned_and_component_only_dynamic_executables_emit_cleanly() {
    let target = TargetProfile::LinuxX64;
    let mut image = crate::image_elf::test_support::import_image(target, 8, 2);
    text_entry(&mut image, 0);
    let locator =
        target::NormalizedComponentLocator::for_image(target, b"component bytes", [9; 32]).unwrap();
    image.memory.text[16] = 0xe8;
    import_with_text_relocations(
        &mut image,
        "__omega_comp_only",
        FinalImageImportPlan::Normalized(locator.into()),
        &[17],
    );
    let interp = interpreter(target);
    let emitted = emit_elf_dynamic_executable(image, interp)
        .expect("component-only dynamic ELF executable emits");
    let bytes = &emitted.output().bytes;
    let section_headers = read_u64(bytes, 40) as usize;
    let section_count = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
    for index in 0..section_count {
        let section_type = read_u32(bytes, section_headers + index * 64 + 4);
        assert_ne!(section_type, 0x6fff_fffe, "unexpected SHT_GNU_VERNEED");
    }
    // Locate PT_DYNAMIC and verify DT_VERSYM / DT_VERNEED are omitted and DT_FLAGS=DF_BIND_NOW is present.
    let dyn_ph = 64 + 4 * 56;
    assert_eq!(read_u32(bytes, dyn_ph), 2);
    let dyn_off = read_u64(bytes, dyn_ph + 8) as usize;
    let dyn_size = read_u64(bytes, dyn_ph + 32) as usize;
    let mut tags = Vec::new();
    for offset in (dyn_off..dyn_off + dyn_size).step_by(16) {
        tags.push((
            i64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap()),
            read_u64(bytes, offset + 8),
        ));
    }
    assert!(
        tags.contains(&(30, 8)),
        "DT_FLAGS = DF_BIND_NOW must be present"
    );
    assert!(
        !tags
            .iter()
            .any(|(tag, _)| matches!(tag, 0x6fff_fff0 | 0x6fff_fffe | 0x6fff_ffff))
    );
}

#[test]
fn rejection_retains_unmodified_image_and_interpreter_custody() {
    let target = TargetProfile::LinuxX64;
    let empty = FinalImage::with_capacity(
        target.native_target(),
        FinalImageMemory::default(),
        Handle::invalid(),
        0,
        0,
        0,
    );
    let interp = interpreter(target);
    let error = emit_elf_dynamic_executable(empty.clone(), interp.clone())
        .expect_err("no-import image must reject");
    assert_eq!(error.stage(), "layout-planning");
    let (returned_image, returned_interp, _) = error.into_parts();
    assert_eq!(returned_image, empty);
    assert_eq!(returned_interp, interp);

    let wrong_interp = interpreter(TargetProfile::LinuxArm64);
    let error = emit_elf_dynamic_executable(callback_image(target), wrong_interp.clone())
        .expect_err("target mismatch must reject");
    assert_eq!(error.stage(), "layout-planning");
    let (_, returned_interp, _) = error.into_parts();
    assert_eq!(returned_interp, wrong_interp);
}

#[test]
fn file_fragments_may_abut_but_never_share_a_byte() {
    use super::require_disjoint_fragments;
    assert!(require_disjoint_fragments(&mut [64..128, 0..64, 128..130]).is_ok());
    let overlap = require_disjoint_fragments(&mut [64..128, 0..65]).unwrap_err();
    assert_eq!(
        overlap.refusal_kind,
        Some(diagnostics::RefusalKind::Native(
            diagnostics::NativeRefusalKind::ElfImageEmissionFailed
        ))
    );
    // A fragment inside a wider one overlaps even with nothing between them.
    assert!(require_disjoint_fragments(&mut [0..100, 10..20, 100..101]).is_err());
}
