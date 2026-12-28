// Unit and PE-emission integration tests for AArch64 hosted receiver instruction validation,
// including exhaustive single-bit mutation rejection on Windows ARM64.

use super::{Reader, ReaderWords};

fn macos_reader(words: &[u32], address: u64) -> Reader<'_> {
    Reader {
        words: ReaderWords::Words(words),
        position: 0,
        address,
        target: target::NativeTarget::macos_arm64(),
    }
}

#[test]
fn original_byte_initialization_refuses_other_residence_or_missing_store() {
    let words = [
        0x9000_0009,
        0x9108_0129,
        0x5280_016a,
        0x3900_012a,
        0x9100_0529,
    ];
    let mut reader = macos_reader(&words, 0x1000);
    assert!(reader.initialize(0x1200, &[11]).is_ok());
    let mut other = macos_reader(&words, 0x1000);
    assert!(other.initialize(0x1204, &[11]).is_err());
    for (position, replacement) in [(2, 0x5280_018a), (3, 0xd503_201f), (4, 0x9100_0929)] {
        let mut corrupted = words;
        corrupted[position] = replacement;
        let mut reader = macos_reader(&corrupted, 0x1000);
        assert!(reader.initialize(0x1200, &[11]).is_err());
    }
}

#[test]
fn original_argument_register_and_full_width_observation_count_are_exact() {
    let addresses = [0x9000_0000, 0x9108_0000];
    let mut reader = macos_reader(&addresses, 0x1000);
    assert!(reader.address(0, 0x1200).is_ok());
    let mut substituted = macos_reader(&addresses, 0x1000);
    assert!(substituted.address(1, 0x1200).is_err());
    let count = [0xd280_0002, 0xf2a0_0022];
    let mut reader = macos_reader(&count, 0);
    assert!(reader.count(2, 65536).is_ok());
    let mut truncated = macos_reader(&count, 0);
    assert!(truncated.count(2, 0).is_err());
}

#[test]
fn observation_error_path_cannot_skip_the_fail_closed_exit() {
    for word in [0x5400_0082, 0x5400_00a3, 0x1400_0005] {
        let words = [word];
        let mut reader = macos_reader(&words, 0);
        assert!(reader.conditional_branch(2, 5).is_err());
    }
    let words = [0x5400_00a2];
    let mut reader = macos_reader(&words, 0);
    assert!(reader.conditional_branch(2, 5).is_ok());
}

#[test]
fn windows_arm64_hosted_receiver_emits_valid_pe_imports_thunks_and_rejects_mutations() {
    use arena::Handle;
    use entry_planning::test_support::hosted_entry::{ReceiverStorage, plan_hosted_entry};
    use entry_planning::test_support::plan_import_program;
    use image::{
        FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation,
        FinalImageSection, FinalImageSymbol,
    };
    use machine_code::hosted_entry::{
        EntryFixupKind, EntrySymbol, HostedEntryMode, WINDOWS_RECEIVER_IMPORTS,
    };
    use native_object::{RelocationKind, SymbolKind};
    use placement::encoding::test_support::encode_hosted_entry;
    use placement::encoding::test_support::encode_import_program;

    let target = target::NativeTarget::windows_arm64();
    let rows = [
        super::WindowsArm64ReceiverRow {
            alignment: 16,
            contents: &[0x29, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00],
            observation_header: b"OMEGARAM-ROW-1".to_vec(),
            runtime_position: 1,
        },
        super::WindowsArm64ReceiverRow {
            alignment: 8,
            contents: &[0x11, 0x22, 0x33, 0x44],
            observation_header: b"OMEGARAM-ROW-0".to_vec(),
            runtime_position: 0,
        },
    ];
    let storage = rows
        .iter()
        .map(|row| ReceiverStorage {
            contents: row.contents.to_vec(),
            observation_header: row.observation_header.clone(),
            runtime_position: row.runtime_position,
        })
        .collect::<Vec<_>>();
    let planned_entry = plan_hosted_entry(target, HostedEntryMode::Receiver, &storage)
        .expect("plan windows_arm64 receiver");
    let planned_imports = plan_import_program(
        target,
        planned_entry.imports().iter().cloned().map(Into::into),
    )
    .expect("plan windows_arm64 imports");
    let encoded_entry = encode_hosted_entry(planned_entry).expect("encode windows_arm64 receiver");
    let encoded_imports = encode_import_program(planned_imports);

    // Lay out .bss partitions: 16-byte Scratch, 64-byte owned stack, two aligned rows.
    let saved_offset = 0u64;
    let stack_offset = 16u64;
    let stack_bytes = 64u64;
    let allocation_offset = stack_offset + stack_bytes;
    let mut cursor = allocation_offset;
    let mut ram_offsets = Vec::new();
    let mut header_offsets = Vec::new();
    for row in &rows {
        let start = (cursor + row.alignment - 1) & !(row.alignment - 1);
        let header = start + row.contents.len() as u64;
        cursor = header + row.observation_header.len() as u64;
        ram_offsets.push(start);
        header_offsets.push(header);
    }
    let partitions = super::super::HostedEntryPartitions {
        saved_continuation_offset: saved_offset,
        stack_offset,
        stack_byte_count: stack_bytes,
        allocation_offset,
        end_offset: cursor,
    };

    // Place body (`ret`) at offset 0 and the receiver shim at offset 4.
    let body_bytes = 0xd65f_03c0u32.to_le_bytes();
    let shim_offset = body_bytes.len();
    let mut text = Vec::with_capacity(shim_offset + encoded_entry.bytes.len());
    text.extend_from_slice(&body_bytes);
    text.extend_from_slice(&encoded_entry.bytes);

    let mut final_image = FinalImage::with_capacity(
        target,
        FinalImageMemory {
            text,
            data: Vec::new(),
            bss_size: partitions.end_offset as usize,
            bss_alignment: 16,
        },
        Handle::invalid(),
        16,
        encoded_entry.imports.len(),
        encoded_entry.fixups.len(),
    );
    final_image.import_program = encoded_imports;
    let body_sym = final_image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "body".into(),
        section: FinalImageSection::Text,
        offset: 0,
        size: body_bytes.len(),
        kind: SymbolKind::Function,
    });
    let shim_sym = final_image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "omega_windows_arm64_installed_entry_ram".into(),
        section: FinalImageSection::Text,
        offset: shim_offset,
        size: encoded_entry.bytes.len(),
        kind: SymbolKind::Function,
    });
    final_image.symbol_table.entry_symbol = shim_sym;

    let scratch_sym = final_image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "omega_hosted_saved_continuation".into(),
        section: FinalImageSection::Bss,
        offset: saved_offset as usize,
        size: 16,
        kind: SymbolKind::Object,
    });
    let stack_top_sym = final_image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "omega_hosted_stack_top".into(),
        section: FinalImageSection::Bss,
        offset: allocation_offset as usize,
        size: 0,
        kind: SymbolKind::Object,
    });
    let mut ram_syms = Vec::new();
    let mut header_syms = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        ram_syms.push(final_image.symbol_table.symbols.insert(FinalImageSymbol {
            name: format!("ram_{index}").into(),
            section: FinalImageSection::Bss,
            offset: ram_offsets[index] as usize,
            size: row.contents.len(),
            kind: SymbolKind::Object,
        }));
        header_syms.push(final_image.symbol_table.symbols.insert(FinalImageSymbol {
            name: format!("hdr_{index}").into(),
            section: FinalImageSection::Bss,
            offset: header_offsets[index] as usize,
            size: row.observation_header.len(),
            kind: SymbolKind::Object,
        }));
    }
    let mut import_syms = Vec::new();
    for locator in &encoded_entry.imports {
        let handle = final_image.symbol_table.symbols.insert(FinalImageSymbol {
            name: native_object::normalized_foreign_import_symbol_name(locator).into(),
            section: FinalImageSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Import,
        });
        final_image.symbol_table.imports.insert(FinalImageImport {
            symbol_handle: handle,
            import: FinalImageImportPlan::Normalized(locator.clone().into()),
        });
        import_syms.push(handle);
    }
    for fixup in &encoded_entry.fixups {
        let symbol_handle = match fixup.destination {
            EntrySymbol::Body => body_sym,
            EntrySymbol::Scratch => scratch_sym,
            EntrySymbol::StackTop => stack_top_sym,
            EntrySymbol::PrivateRam(i) => ram_syms[i],
            EntrySymbol::ObservationHeader(i) => header_syms[i],
            EntrySymbol::Import(i) => import_syms[i],
        };
        let kind = match fixup.kind {
            EntryFixupKind::Aarch64Branch26 => RelocationKind::Aarch64Branch26,
            EntryFixupKind::Aarch64Page21 => RelocationKind::Aarch64Page21,
            EntryFixupKind::Aarch64PageOffset12 => RelocationKind::Aarch64PageOffset12,
            EntryFixupKind::X86Relative32 => {
                panic!("unexpected x86 relocation on windows_arm64")
            }
        };
        final_image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: shim_offset + fixup.offset,
                byte_width: 4,
                symbol_handle,
                addend: fixup.addend,
                kind,
            });
    }

    let emitted = image::emitted_direct_executable_output(
        image_pe::emit_pe_executable(final_image, 3, target::WINDOWS_LOADER_STACK_RESERVE_BYTES)
            .expect("emit Windows ARM64 PE executable"),
    );
    let pe = &emitted.bytes;

    // 1. Independently verify PE32+ headers, machine word 0xAA64, DYNAMIC_BASE, and entry point.
    assert_eq!(&pe[0..2], b"MZ");
    let pe_off = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&pe[pe_off..pe_off + 4], b"PE\0\0");
    let machine = u16::from_le_bytes(pe[pe_off + 4..pe_off + 6].try_into().unwrap());
    assert_eq!(
        machine, 0xaa64,
        "COFF machine must be IMAGE_FILE_MACHINE_ARM64"
    );
    let optional = pe_off + 24;
    assert_eq!(
        u16::from_le_bytes(pe[optional..optional + 2].try_into().unwrap()),
        0x20b,
        "PE32+ optional magic"
    );
    let dll_characteristics =
        u16::from_le_bytes(pe[optional + 70..optional + 72].try_into().unwrap());
    assert_eq!(
        dll_characteristics & 0x0140,
        0x0140,
        "ARM64 PE must set NX_COMPAT and DYNAMIC_BASE"
    );
    let shim_bytes =
        &emitted.final_text_bytes[shim_offset..shim_offset + encoded_entry.bytes.len()];
    assert!(crate::entries::hosted_unit_entry::pe_entry_points_to(
        pe,
        target,
        shim_offset,
        shim_bytes,
    ));
    assert!(!crate::entries::hosted_unit_entry::pe_entry_points_to(
        pe,
        target::NativeTarget::windows_x64(),
        shim_offset,
        shim_bytes,
    ));

    // 2. Independently parse PE Import Directory (dir 1) and IAT (dir 12) in .rdata.
    let dir = |index: usize| {
        let off = optional + 112 + index * 8;
        (
            u32::from_le_bytes(pe[off..off + 4].try_into().unwrap()),
            u32::from_le_bytes(pe[off + 4..off + 8].try_into().unwrap()),
        )
    };
    let (import_dir_rva, import_dir_size) = dir(1);
    let (iat_rva, iat_size) = dir(12);
    assert_ne!(import_dir_rva, 0);
    assert_eq!(
        import_dir_size, 40,
        "1 kernel32.dll descriptor + null terminator"
    );
    assert_eq!(iat_size, 6 * 8, "5 64-bit IAT slots + null terminator");
    assert_eq!(iat_rva % 8, 0, "ARM64 IAT must be 8-byte aligned");

    let rdata = &emitted.final_import_data_bytes;
    let rva_to_rdata = |rva: u32| (rva - import_dir_rva) as usize;
    let ilt_rva = u32::from_le_bytes(rdata[0..4].try_into().unwrap());
    let dll_name_rva = u32::from_le_bytes(rdata[12..16].try_into().unwrap());
    let desc_iat_rva = u32::from_le_bytes(rdata[16..20].try_into().unwrap());
    assert_eq!(desc_iat_rva, iat_rva);
    assert_eq!(
        &rdata[20..40],
        &[0u8; 20],
        "null terminator import descriptor"
    );
    let dll_start = rva_to_rdata(dll_name_rva);
    assert_eq!(
        &rdata[dll_start..dll_start + b"kernel32.dll\0".len()],
        b"kernel32.dll\0"
    );
    let mut iat_slot_vas = Vec::new();
    for (slot, expected_export) in WINDOWS_RECEIVER_IMPORTS.iter().enumerate() {
        let ilt_entry = u64::from_le_bytes(
            rdata[rva_to_rdata(ilt_rva) + slot * 8..rva_to_rdata(ilt_rva) + (slot + 1) * 8]
                .try_into()
                .unwrap(),
        );
        let iat_entry = u64::from_le_bytes(
            rdata[rva_to_rdata(iat_rva) + slot * 8..rva_to_rdata(iat_rva) + (slot + 1) * 8]
                .try_into()
                .unwrap(),
        );
        assert_eq!(ilt_entry, iat_entry);
        let hint_name = rva_to_rdata(ilt_entry as u32);
        let name_bytes = expected_export.as_bytes();
        assert_eq!(
            &rdata[hint_name + 2..hint_name + 2 + name_bytes.len()],
            name_bytes
        );
        assert_eq!(rdata[hint_name + 2 + name_bytes.len()], 0);
        iat_slot_vas.push(0x1_4000_0000u64 + u64::from(iat_rva) + (slot as u64) * 8);
    }

    // 3. Independently decode every 12-byte AArch64 import thunk (`adrp x16; ldr x16; br x16`)
    //    and verify it targets the exact IAT slot virtual address.
    let thunk_regions: Vec<_> = emitted
        .executable_regions
        .regions
        .iter()
        .filter(|region| region.origin == image::FinalExecutableRegionOrigin::ImportThunk)
        .collect();
    assert_eq!(thunk_regions.len(), WINDOWS_RECEIVER_IMPORTS.len());
    for (region, expected_slot_va) in thunk_regions.iter().zip(&iat_slot_vas) {
        assert_eq!(region.byte_count, 12);
        let thunk_bytes =
            &emitted.final_text_bytes[region.section_offset..region.section_offset + 12];
        let w0 = u32::from_le_bytes(thunk_bytes[0..4].try_into().unwrap());
        let w1 = u32::from_le_bytes(thunk_bytes[4..8].try_into().unwrap());
        let w2 = u32::from_le_bytes(thunk_bytes[8..12].try_into().unwrap());
        assert_eq!(w0 & !0x60ff_ffe0, 0x9000_0010, "adrp x16");
        assert_eq!(w1 & !0x003f_fc00, 0xf940_0210, "ldr x16, [x16, #imm]");
        assert_eq!(w2, 0xd61f_0200, "br x16");
        let immediate = ((w0 >> 5) & 0x7ffff) << 2 | ((w0 >> 29) & 3);
        let signed_pages = (i64::from(immediate) << 43) >> 43;
        let thunk_va = emitted.final_image_layout.text_address + region.section_offset as u64;
        let page_va = (thunk_va & !0xfff)
            .checked_add_signed(signed_pages * 4096)
            .unwrap();
        let scaled_off = u64::from((w1 >> 10) & 0xfff) * 8;
        assert_eq!(page_va + scaled_off, *expected_slot_va);
    }

    // 4. Validate every instruction in the emitted receiver shim.
    let shim_address = emitted.final_image_layout.text_address + shim_offset as u64;
    let selected_entry = emitted.final_image_layout.text_address;
    super::validate_windows_arm64_rows(
        shim_bytes,
        shim_address,
        selected_entry,
        &emitted,
        partitions,
        &rows,
    )
    .expect("emitted Windows ARM64 receiver shim must validate cleanly");

    // 5. Negative controls: every single bit flip in the shim must reject.
    for bit in 0..shim_bytes.len() * 8 {
        let mut corrupted = shim_bytes.to_vec();
        corrupted[bit / 8] ^= 1 << (bit % 8);
        assert!(
            super::validate_windows_arm64_rows(
                &corrupted,
                shim_address,
                selected_entry,
                &emitted,
                partitions,
                &rows,
            )
            .is_err(),
            "bit {bit} mutation must reject"
        );
    }

    // Negative controls: wrong entry, wrong BSS, truncated bytes, missing/duplicate import.
    assert!(
        super::validate_windows_arm64_rows(
            shim_bytes,
            shim_address,
            selected_entry + 4,
            &emitted,
            partitions,
            &rows,
        )
        .is_err()
    );
    assert!(
        super::validate_windows_arm64_rows(
            &shim_bytes[..shim_bytes.len() - 4],
            shim_address,
            selected_entry,
            &emitted,
            partitions,
            &rows,
        )
        .is_err()
    );
    for remove_index in 0..WINDOWS_RECEIVER_IMPORTS.len() {
        let mut missing_import = emitted.clone();
        let thunk_positions: Vec<usize> = missing_import
            .executable_regions
            .regions
            .iter()
            .enumerate()
            .filter_map(|(idx, r)| {
                (r.origin == image::FinalExecutableRegionOrigin::ImportThunk).then_some(idx)
            })
            .collect();
        missing_import
            .executable_regions
            .regions
            .remove(thunk_positions[remove_index]);
        assert!(
            super::validate_windows_arm64_rows(
                shim_bytes,
                shim_address,
                selected_entry,
                &missing_import,
                partitions,
                &rows,
            )
            .is_err(),
            "missing import {remove_index} must reject"
        );
    }
    let mut shifted_bss = emitted.clone();
    shifted_bss.final_image_layout.bss_address += 16;
    assert!(
        super::validate_windows_arm64_rows(
            shim_bytes,
            shim_address,
            selected_entry,
            &shifted_bss,
            partitions,
            &rows,
        )
        .is_err()
    );
}

#[test]
fn windows_x86_64_and_unix_arm64_hosted_receivers_stay_valid() {
    use arena::Handle;
    use entry_planning::test_support::hosted_entry::{ReceiverStorage, plan_hosted_entry};
    use entry_planning::test_support::plan_import_program;
    use image::{
        FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation,
        FinalImageSection, FinalImageSymbol,
    };
    use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol, HostedEntryMode};
    use native_object::{RelocationKind, SymbolKind};
    use placement::encoding::test_support::encode_hosted_entry;
    use placement::encoding::test_support::encode_import_program;

    let storage = [ReceiverStorage {
        contents: vec![0x29, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00],
        observation_header: b"OMEGARAM-X64-TEST".to_vec(),
        runtime_position: 0,
    }];
    // Windows x86-64 PE emission + shared import lookup verification.
    let x64 = target::NativeTarget::windows_x64();
    let planned = plan_hosted_entry(x64, HostedEntryMode::Receiver, &storage)
        .expect("plan windows_x64 receiver");
    let imports = plan_import_program(x64, planned.imports().iter().cloned().map(Into::into))
        .expect("plan windows_x64 imports");
    let encoded = encode_hosted_entry(planned).expect("encode windows_x64");
    let encoded_imports = encode_import_program(imports);
    let shim_offset = 1usize;
    let mut text = vec![0xc3u8];
    text.extend_from_slice(&encoded.bytes);
    let mut image = FinalImage::with_capacity(
        x64,
        FinalImageMemory {
            text,
            data: Vec::new(),
            bss_size: 256,
            bss_alignment: 16,
        },
        Handle::invalid(),
        12,
        encoded.imports.len(),
        encoded.fixups.len(),
    );
    image.import_program = encoded_imports;
    let body = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "body".into(),
        section: FinalImageSection::Text,
        offset: 0,
        size: 1,
        kind: SymbolKind::Function,
    });
    let shim = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "omega_windows_x86_64_installed_entry_ram".into(),
        section: FinalImageSection::Text,
        offset: shim_offset,
        size: encoded.bytes.len(),
        kind: SymbolKind::Function,
    });
    image.symbol_table.entry_symbol = shim;
    let scratch = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "scratch".into(),
        section: FinalImageSection::Bss,
        offset: 0,
        size: 16,
        kind: SymbolKind::Object,
    });
    let stack_top = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "stack_top".into(),
        section: FinalImageSection::Bss,
        offset: 112,
        size: 0,
        kind: SymbolKind::Object,
    });
    let ram = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "ram0".into(),
        section: FinalImageSection::Bss,
        offset: 112,
        size: storage[0].contents.len(),
        kind: SymbolKind::Object,
    });
    let hdr = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "hdr0".into(),
        section: FinalImageSection::Bss,
        offset: 112 + storage[0].contents.len(),
        size: storage[0].observation_header.len(),
        kind: SymbolKind::Object,
    });
    let mut import_syms = Vec::new();
    for locator in &encoded.imports {
        let handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: native_object::normalized_foreign_import_symbol_name(locator).into(),
            section: FinalImageSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Import,
        });
        image.symbol_table.imports.insert(FinalImageImport {
            symbol_handle: handle,
            import: FinalImageImportPlan::Normalized(locator.clone().into()),
        });
        import_syms.push(handle);
    }
    for fixup in &encoded.fixups {
        assert_eq!(fixup.kind, EntryFixupKind::X86Relative32);
        let symbol_handle = match fixup.destination {
            EntrySymbol::Body => body,
            EntrySymbol::Scratch => scratch,
            EntrySymbol::StackTop => stack_top,
            EntrySymbol::PrivateRam(0) => ram,
            EntrySymbol::ObservationHeader(0) => hdr,
            EntrySymbol::Import(i) => import_syms[i],
            other @ EntrySymbol::PrivateRam(_) | other @ EntrySymbol::ObservationHeader(_) => {
                panic!("unexpected symbol {other:?}")
            }
        };
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: shim_offset + fixup.offset,
                byte_width: 4,
                symbol_handle,
                addend: fixup.addend,
                kind: RelocationKind::X86_64Relative32,
            });
    }
    let emitted = image::emitted_direct_executable_output(
        image_pe::emit_pe_executable(image, 3, target::WINDOWS_LOADER_STACK_RESERVE_BYTES)
            .expect("emit Windows x86-64 PE"),
    );
    let x64_shim = &emitted.final_text_bytes[shim_offset..shim_offset + encoded.bytes.len()];
    assert!(crate::entries::hosted_unit_entry::pe_entry_points_to(
        &emitted.bytes,
        x64,
        shim_offset,
        x64_shim,
    ));
    assert_eq!(
        super::super::windows_receiver_import_addresses(x64, &emitted, &|| {
            diagnostics::Diagnostic::error("unexpected")
        })
        .expect("five Windows x64 receiver imports")
        .len(),
        5
    );

    // Darwin and Linux ARM64 syscall receivers still plan and encode with zero imports.
    for unix_arm64 in [
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::macos_arm64(),
    ] {
        let planned = plan_hosted_entry(unix_arm64, HostedEntryMode::Receiver, &storage)
            .expect("plan Unix ARM64 receiver");
        assert!(planned.imports().is_empty(), "{unix_arm64:?}");
        let encoded = encode_hosted_entry(planned).expect("encode Unix ARM64 receiver");
        assert!(encoded.bytes.len().is_multiple_of(4), "{unix_arm64:?}");
    }
}
