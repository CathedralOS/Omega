// Unit tests for PE32+ executable emission, section omission, 32-bit RVA bounds, and `.reloc` placement.

use crate::constants::{IMAGE_BASE, TEXT_RVA};
use crate::emit_pe_executable;
use crate::test_helpers::{emit_default_pe, read_u16, read_u32, returning_image_for};
use image::{
    FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageRelocation, FinalImageSection,
    FinalImageSymbol,
};
use native_object::{RelocationKind, SymbolKind};
use target::NativeTarget;

fn returning_image() -> FinalImage {
    returning_image_for(NativeTarget::windows_x64())
}

#[test]
fn import_free_image_omits_empty_read_only_section() {
    for (target, expected_machine, expected_format, expected_dll_characteristics) in [
        (
            NativeTarget::windows_x64(),
            0x8664u16,
            "pe64-x86_64-executable",
            0x0100u16,
        ),
        (
            NativeTarget::windows_arm64(),
            0xaa64u16,
            "pe64-arm64-executable",
            0x0140u16,
        ),
    ] {
        let output = emit_default_pe(returning_image_for(target)).expect("emit image");
        assert_eq!(output.format.as_ref(), expected_format);
        let bytes = &output.bytes;
        let pe_offset = read_u32(bytes, 0x3c) as usize;
        assert_eq!(read_u16(bytes, pe_offset + 4), expected_machine);
        assert_eq!(
            read_u16(bytes, pe_offset + 6),
            1,
            "only .text has storage to publish"
        );
        let optional_header = pe_offset + 24;
        assert_eq!(
            read_u16(bytes, optional_header + 70),
            expected_dll_characteristics,
            "ARM64 PE images must set DYNAMIC_BASE even without .reloc"
        );
        let optional_size = read_u16(bytes, pe_offset + 20) as usize;
        let sections_offset = optional_header + optional_size;
        assert_eq!(&bytes[sections_offset..sections_offset + 8], b".text\0\0\0");
        assert_eq!(bytes.len(), 0x400);
    }
}

#[test]
fn efi_application_image_is_an_import_free_subsystem_10_pe32_plus() {
    let output = emit_pe_executable(
        returning_image(),
        10,
        target::WINDOWS_LOADER_STACK_RESERVE_BYTES,
    )
    .expect("emit image");
    let bytes = &output.bytes;
    let pe_offset = read_u32(bytes, 0x3c) as usize;
    let optional_header = pe_offset + 4 + 20;
    assert_eq!(
        read_u16(bytes, optional_header),
        0x20b,
        "PE32+ optional header magic"
    );
    assert_eq!(
        read_u16(bytes, optional_header + 68),
        10,
        "EFI_APPLICATION subsystem"
    );
    let directory = |index: usize| {
        let offset = optional_header + 112 + index * 8;
        (read_u32(bytes, offset), read_u32(bytes, offset + 4))
    };
    assert_eq!(directory(1), (0, 0), "no import directory");
    assert_eq!(directory(12), (0, 0), "no import address table");
}

#[test]
fn optional_sections_publish_only_their_owned_ranges() {
    const INITIALIZED_BYTES: [u8; 5] = [7, 11, 5, 13, 3];
    const ZERO_FILL_BYTES: usize = 13;

    for (target, profile) in [
        (
            NativeTarget::windows_x64(),
            target::TargetProfile::WindowsX64,
        ),
        (
            NativeTarget::windows_arm64(),
            target::TargetProfile::WindowsArm64,
        ),
    ] {
        for has_imports in [false, true] {
            for has_data in [false, true] {
                for has_bss in [false, true] {
                    let mut image = returning_image_for(target);
                    let mut names: Vec<&[u8; 8]> = vec![b".text\0\0\0"];
                    if has_imports {
                        let symbol_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
                            name: "ExitProcess".into(),
                            kind: SymbolKind::Import,
                            ..Default::default()
                        });
                        let locator = target::normalize_foreign_locator(
                            target::ForeignLocatorCandidate::PeByName {
                                library: b"KERNEL32.dll".to_vec(),
                                export: b"ExitProcess".to_vec(),
                            },
                            profile,
                        )
                        .expect("valid KERNEL32 locator");
                        image.symbol_table.imports.insert(FinalImageImport {
                            symbol_handle,
                            import: FinalImageImportPlan::Normalized(locator.into()),
                        });
                        image::test_support::install_imports(&mut image);
                        names.push(b".rdata\0\0");
                    }
                    if has_data {
                        image.memory.data = INITIALIZED_BYTES.to_vec().into();
                        names.push(b".data\0\0\0");
                    }
                    if has_bss {
                        image.memory.bss_size = ZERO_FILL_BYTES;
                        names.push(b".bss\0\0\0\0");
                    }
                    let output = emit_default_pe(image).expect("emit image");
                    let bytes = &output.bytes;
                    let pe_offset = read_u32(bytes, 0x3c) as usize;
                    assert_eq!(usize::from(read_u16(bytes, pe_offset + 6)), names.len());
                    let optional_size = read_u16(bytes, pe_offset + 20) as usize;
                    let size_of_image = read_u32(bytes, pe_offset + 24 + 56) as usize;
                    let mut virtual_end = 0;
                    for (section_index, name) in names.iter().enumerate() {
                        let header = pe_offset + 24 + optional_size + 40 * section_index;
                        assert_eq!(&bytes[header..header + 8], *name);
                        let virtual_size = read_u32(bytes, header + 8) as usize;
                        let virtual_address = read_u32(bytes, header + 12) as usize;
                        assert!(virtual_size > 0);
                        assert!(virtual_address >= virtual_end);
                        virtual_end = virtual_address + virtual_size;
                        assert!(virtual_end <= size_of_image);
                        let raw_size = read_u32(bytes, header + 16) as usize;
                        let raw_offset = read_u32(bytes, header + 20) as usize;
                        assert!(raw_offset + raw_size <= bytes.len());
                        if *name == b".text\0\0\0" {
                            assert_eq!(
                                output.final_text_bytes.as_ptr(),
                                bytes[raw_offset..].as_ptr()
                            );
                        }
                        if *name == b".data\0\0\0" {
                            assert_eq!(
                                output.final_data_bytes.as_ptr(),
                                bytes[raw_offset..].as_ptr()
                            );
                            assert_eq!(virtual_size, INITIALIZED_BYTES.len());
                            assert!(raw_size >= virtual_size);
                            assert_eq!(
                                &bytes[raw_offset..raw_offset + virtual_size],
                                &INITIALIZED_BYTES,
                            );
                        }
                        if *name == b".bss\0\0\0\0" {
                            assert_eq!(virtual_size, ZERO_FILL_BYTES);
                            assert_eq!(raw_size, 0);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn image_extent_beyond_a_32_bit_rva_is_refused() {
    // PE32+ stores `SizeOfImage` and every section RVA in 32 bits. A
    // `.bss` reaching the last addressable page must emit with that exact
    // size; one more byte, or a size that wraps at 2^32, must be refused
    // instead of being truncated into a smaller zero-fill section.
    let size_of_image = |bytes: &[u8]| read_u32(bytes, read_u32(bytes, 0x3c) as usize + 80);
    let mut probe = returning_image();
    probe.memory.bss_size = 1;
    let probe = emit_default_pe(probe).expect("emit image");
    let bss_rva = usize::try_from(probe.final_image_layout.bss_address - IMAGE_BASE).unwrap();
    let last_page_end = 0xffff_f000usize;

    let mut largest = returning_image();
    largest.memory.bss_size = last_page_end - bss_rva;
    let largest = emit_default_pe(largest).expect("largest addressable .bss");
    assert_eq!(size_of_image(&largest.bytes), 0xffff_f000);
    assert_eq!(largest.bss_bytes, last_page_end - bss_rva);

    for bss_size in [last_page_end - bss_rva + 1, 1usize << 32] {
        let mut image = returning_image();
        image.memory.bss_size = bss_size;
        let error =
            emit_default_pe(image).expect_err("a .bss past the 32-bit RVA space must be refused");
        assert!(
            error
                .message
                .contains("exceeds the 32-bit PE address space"),
            "{bss_size:#x}: {}",
            error.message
        );
    }
}

#[test]
fn import_free_image_runs_on_windows() {
    if !cfg!(all(
        target_os = "windows",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )) {
        eprintln!("SKIP: requires a Windows x86-64 or ARM64 loader");
        return;
    }
    let output = emit_default_pe(returning_image_for(NativeTarget::host())).expect("emit image");
    let path = std::env::temp_dir().join(format!("omega-pe-return-{}.exe", std::process::id()));
    std::fs::write(&path, &output.bytes).expect("write executable");
    let result = std::process::Command::new(&path).output();
    std::fs::remove_file(&path).expect("remove executable");
    let result = result.expect("Windows must load an import-free PE");
    assert_eq!(result.status.code(), Some(42), "{result:?}");
}

#[test]
fn emitted_reloc_section_matches_the_planned_data_rva() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        for (text_padding, expected_data_rva) in [(0usize, 0x2000usize), (0x1200, 0x3000)] {
            let mut image = returning_image_for(target);
            let base_len = image.memory.text.len();
            image.memory.text.resize(base_len + text_padding, 0x90);
            image.memory.data = vec![0; 8].into();
            let entry = image.symbol_table.entry_symbol;
            image
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Data,
                    offset: 0,
                    byte_width: 8,
                    symbol_handle: entry,
                    addend: 0,
                    kind: RelocationKind::Absolute64,
                });

            let output = emit_default_pe(image).expect("emit image");
            let bytes = &output.bytes;
            let pe_offset = read_u32(bytes, 0x3c) as usize;
            assert_eq!(
                read_u16(bytes, pe_offset + 6),
                3,
                "text, data and the carried reloc table"
            );
            let optional_size = read_u16(bytes, pe_offset + 20) as usize;
            let section = |index: usize| {
                let header = pe_offset + 24 + optional_size + 40 * index;
                (
                    &bytes[header..header + 8],
                    read_u32(bytes, header + 8) as usize,
                    read_u32(bytes, header + 12) as usize,
                    read_u32(bytes, header + 20) as usize,
                )
            };
            assert_eq!(section(0).0, b".text\0\0\0");
            assert_eq!(section(1).0, b".data\0\0\0");
            assert_eq!(section(2).0, b".reloc\0\0");
            let data_rva = section(1).2;
            assert_eq!(data_rva, expected_data_rva, "the padded .text moves .data");

            let (_, reloc_virtual_size, reloc_rva, reloc_raw) = section(2);
            assert_eq!(reloc_virtual_size, 12);
            let directory = pe_offset + 24 + 112 + 5 * 8;
            assert_eq!(
                (
                    read_u32(bytes, directory) as usize,
                    read_u32(bytes, directory + 4) as usize
                ),
                (reloc_rva, reloc_virtual_size)
            );
            assert_eq!(reloc_rva, data_rva + 0x1000);
            assert_eq!(
                read_u32(bytes, reloc_raw) as usize,
                data_rva,
                "page RVA is the planned RVA"
            );
            assert_eq!(read_u32(bytes, reloc_raw + 4), 12);
            assert_eq!(
                read_u16(bytes, reloc_raw + 8),
                0xa000 | (data_rva as u16 & 0xFFF)
            );
            assert_eq!(
                output.final_data_bytes.as_ref(),
                (IMAGE_BASE + u64::from(TEXT_RVA)).to_le_bytes()
            );
        }
    }
}

#[test]
fn rejects_empty_text_invalid_bss_alignment_and_out_of_bounds_or_misaligned_entry() {
    // 1. Empty .text is refused so .rdata/.data cannot collide with .text at TEXT_RVA.
    let mut empty_text = returning_image();
    empty_text.memory.text.clear();
    assert!(emit_default_pe(empty_text).is_err());

    // 2. Non-power-of-two BSS alignment and BSS alignment exceeding SECTION_ALIGNMENT (4096) are refused.
    for (bss_size, bss_alignment) in [(0, 0), (16, 3), (16, 8192)] {
        let mut bad_bss = returning_image();
        bad_bss.memory.bss_size = bss_size;
        bad_bss.memory.bss_alignment = bss_alignment;
        assert!(
            emit_default_pe(bad_bss).is_err(),
            "bss_size={bss_size}, bss_alignment={bss_alignment} must be rejected"
        );
    }
    let mut page_aligned_bss = returning_image();
    page_aligned_bss.memory.bss_size = 16;
    page_aligned_bss.memory.bss_alignment = 4096;
    assert!(emit_default_pe(page_aligned_bss).is_ok());

    // 3. Entry offset past .text (x64) or misaligned / straddling (ARM64) is refused.
    let mut x64_past_end = returning_image();
    let entry_handle = x64_past_end.symbol_table.entry_symbol;
    x64_past_end
        .symbol_table
        .symbols
        .get_mut(entry_handle)
        .offset = x64_past_end.memory.text.len();
    assert!(emit_default_pe(x64_past_end).is_err());

    // Offset 4 is aligned, but a seven-byte section truncates the instruction.
    for (bad_arm64_offset, text_len) in [(2, 8), (6, 8), (8, 8), (4, 7)] {
        let mut arm64_bad = returning_image_for(NativeTarget::windows_arm64());
        arm64_bad.memory.text.truncate(text_len);
        let entry_handle = arm64_bad.symbol_table.entry_symbol;
        let entry = arm64_bad.symbol_table.symbols.get_mut(entry_handle);
        entry.offset = bad_arm64_offset;
        entry.size = text_len - bad_arm64_offset;
        assert!(
            emit_default_pe(arm64_bad).is_err(),
            "ARM64 entry offset {bad_arm64_offset} into {text_len}-byte .text must be rejected"
        );
    }
    let mut arm64_valid = returning_image_for(NativeTarget::windows_arm64());
    let entry_handle = arm64_valid.symbol_table.entry_symbol;
    let entry = arm64_valid.symbol_table.symbols.get_mut(entry_handle);
    entry.offset = 4;
    entry.size = 4;
    assert!(emit_default_pe(arm64_valid).is_ok());
}
