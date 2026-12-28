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

fn read_u16(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes(bytes[offset..offset + 2].try_into().unwrap())
}

fn read_u32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn read_u64(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

struct WindowsReceiverFixture<'a> {
    target: target::NativeTarget,
    body_bytes: &'a [u8],
    shim_name: &'a str,
    bss_size: usize,
    stack_top_offset: usize,
    ram_offsets: &'a [usize],
    header_offsets: &'a [usize],
}

fn emit_windows_receiver_pe(
    fixture: &WindowsReceiverFixture<'_>,
    storage: &[entry_planning::test_support::hosted_entry::ReceiverStorage],
) -> (image::EmittedImageOutput, usize, usize) {
    use arena::Handle;
    use entry_planning::test_support::hosted_entry::plan_hosted_entry;
    use entry_planning::test_support::plan_import_program;
    use image::{
        FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation,
        FinalImageSection, FinalImageSymbol,
    };
    use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol, HostedEntryMode};
    use native_object::{RelocationKind, SymbolKind};
    use placement::encoding::test_support::{encode_hosted_entry, encode_import_program};

    let planned_entry = plan_hosted_entry(fixture.target, HostedEntryMode::Receiver, storage)
        .expect("plan windows receiver");
    let planned_imports = plan_import_program(
        fixture.target,
        planned_entry.imports().iter().cloned().map(Into::into),
    )
    .expect("plan windows imports");
    let encoded_entry = encode_hosted_entry(planned_entry).expect("encode windows receiver");
    let encoded_imports = encode_import_program(planned_imports);

    let shim_offset = fixture.body_bytes.len();
    let shim_len = encoded_entry.bytes.len();
    let mut text = Vec::with_capacity(shim_offset + shim_len);
    text.extend_from_slice(fixture.body_bytes);
    text.extend_from_slice(&encoded_entry.bytes);

    let mut final_image = FinalImage::with_capacity(
        fixture.target,
        FinalImageMemory {
            text,
            data: Vec::new(),
            bss_size: fixture.bss_size,
            bss_alignment: 16,
        },
        Handle::invalid(),
        16,
        encoded_entry.imports.len(),
        encoded_entry.fixups.len(),
    );
    final_image.import_program = encoded_imports;
    let add_symbol = |image: &mut FinalImage,
                      name: String,
                      section: FinalImageSection,
                      offset: usize,
                      size: usize,
                      kind: SymbolKind| {
        image.symbol_table.symbols.insert(FinalImageSymbol {
            name: name.into(),
            section,
            offset,
            size,
            kind,
        })
    };
    let body_symbol = add_symbol(
        &mut final_image,
        "body".into(),
        FinalImageSection::Text,
        0,
        shim_offset,
        SymbolKind::Function,
    );
    let shim_symbol = add_symbol(
        &mut final_image,
        fixture.shim_name.into(),
        FinalImageSection::Text,
        shim_offset,
        shim_len,
        SymbolKind::Function,
    );
    final_image.symbol_table.entry_symbol = shim_symbol;
    let scratch_symbol = add_symbol(
        &mut final_image,
        "omega_hosted_saved_continuation".into(),
        FinalImageSection::Bss,
        0,
        16,
        SymbolKind::Object,
    );
    let stack_top_symbol = add_symbol(
        &mut final_image,
        "omega_hosted_stack_top".into(),
        FinalImageSection::Bss,
        fixture.stack_top_offset,
        0,
        SymbolKind::Object,
    );
    let mut ram_symbols = Vec::with_capacity(storage.len());
    let mut header_symbols = Vec::with_capacity(storage.len());
    for (index, row) in storage.iter().enumerate() {
        ram_symbols.push(add_symbol(
            &mut final_image,
            format!("ram_{index}"),
            FinalImageSection::Bss,
            fixture.ram_offsets[index],
            row.contents.len(),
            SymbolKind::Object,
        ));
        header_symbols.push(add_symbol(
            &mut final_image,
            format!("hdr_{index}"),
            FinalImageSection::Bss,
            fixture.header_offsets[index],
            row.observation_header.len(),
            SymbolKind::Object,
        ));
    }
    let mut import_symbols = Vec::with_capacity(encoded_entry.imports.len());
    for locator in &encoded_entry.imports {
        let handle = add_symbol(
            &mut final_image,
            native_object::normalized_foreign_import_symbol_name(locator),
            FinalImageSection::None,
            0,
            0,
            SymbolKind::Import,
        );
        final_image.symbol_table.imports.insert(FinalImageImport {
            symbol_handle: handle,
            import: FinalImageImportPlan::Normalized(locator.clone().into()),
        });
        import_symbols.push(handle);
    }
    for fixup in &encoded_entry.fixups {
        let symbol_handle = match fixup.destination {
            EntrySymbol::Body => body_symbol,
            EntrySymbol::Scratch => scratch_symbol,
            EntrySymbol::StackTop => stack_top_symbol,
            EntrySymbol::PrivateRam(index) => ram_symbols[index],
            EntrySymbol::ObservationHeader(index) => header_symbols[index],
            EntrySymbol::Import(index) => import_symbols[index],
        };
        let kind = match (fixture.target.architecture, fixup.kind) {
            (target::Architecture::Aarch64, EntryFixupKind::Aarch64Branch26) => {
                RelocationKind::Aarch64Branch26
            }
            (target::Architecture::Aarch64, EntryFixupKind::Aarch64Page21) => {
                RelocationKind::Aarch64Page21
            }
            (target::Architecture::Aarch64, EntryFixupKind::Aarch64PageOffset12) => {
                RelocationKind::Aarch64PageOffset12
            }
            (target::Architecture::Aarch64, EntryFixupKind::X86Relative32) => {
                unreachable!("Windows ARM64 hosted entry cannot emit x86_64 fixups")
            }
            (target::Architecture::X86_64, EntryFixupKind::X86Relative32) => {
                RelocationKind::X86_64Relative32
            }
            (
                target::Architecture::X86_64,
                EntryFixupKind::Aarch64Branch26
                | EntryFixupKind::Aarch64Page21
                | EntryFixupKind::Aarch64PageOffset12,
            ) => unreachable!("Windows x86_64 hosted entry emits relative32 fixups"),
            (
                target::Architecture::Wasm32
                | target::Architecture::Wasm64
                | target::Architecture::Alpha
                | target::Architecture::Riscv64,
                _,
            ) => unreachable!("Windows PE receiver tests only target AArch64 or x86_64"),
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
            .expect("emit Windows PE executable"),
    );
    (emitted, shim_offset, shim_len)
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
    assert!(
        macos_reader(&words, 0x1000)
            .initialize(0x1200, &[11])
            .is_ok()
    );
    assert!(
        macos_reader(&words, 0x1000)
            .initialize(0x1204, &[11])
            .is_err()
    );
    for (position, replacement) in [(2, 0x5280_018a), (3, 0xd503_201f), (4, 0x9100_0929)] {
        let mut corrupted = words;
        corrupted[position] = replacement;
        assert!(
            macos_reader(&corrupted, 0x1000)
                .initialize(0x1200, &[11])
                .is_err()
        );
    }
}

#[test]
fn original_argument_register_and_full_width_observation_count_are_exact() {
    let addresses = [0x9000_0000, 0x9108_0000];
    assert!(macos_reader(&addresses, 0x1000).address(0, 0x1200).is_ok());
    assert!(macos_reader(&addresses, 0x1000).address(1, 0x1200).is_err());
    let count = [0xd280_0002, 0xf2a0_0022];
    assert!(macos_reader(&count, 0).count(2, 65536).is_ok());
    assert!(macos_reader(&count, 0).count(2, 0).is_err());
}

#[test]
fn observation_error_path_cannot_skip_the_fail_closed_exit() {
    for word in [0x5400_0082, 0x5400_00a3, 0x1400_0005] {
        assert!(macos_reader(&[word], 0).conditional_branch(2, 5).is_err());
    }
    assert!(
        macos_reader(&[0x5400_00a2], 0)
            .conditional_branch(2, 5)
            .is_ok()
    );
}

#[test]
fn windows_arm64_hosted_receiver_emits_valid_pe_imports_thunks_and_rejects_mutations() {
    use entry_planning::test_support::hosted_entry::ReceiverStorage;
    use machine_code::hosted_entry::WINDOWS_RECEIVER_IMPORTS;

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
    let storage: Vec<_> = rows
        .iter()
        .map(|row| ReceiverStorage {
            contents: row.contents.to_vec(),
            observation_header: row.observation_header.clone(),
            runtime_position: row.runtime_position,
        })
        .collect();

    // Lay out .bss partitions: 16-byte Scratch, 64-byte owned stack, two aligned rows.
    let allocation_offset = 80u64;
    let mut cursor = allocation_offset;
    let mut ram_offsets = Vec::new();
    let mut header_offsets = Vec::new();
    for row in &rows {
        let start = (cursor + row.alignment - 1) & !(row.alignment - 1);
        let header = start + row.contents.len() as u64;
        cursor = header + row.observation_header.len() as u64;
        ram_offsets.push(start as usize);
        header_offsets.push(header as usize);
    }
    let partitions = super::super::HostedEntryPartitions {
        saved_continuation_offset: 0,
        stack_offset: 16,
        stack_byte_count: 64,
        allocation_offset,
        end_offset: cursor,
    };

    let body_bytes = 0xd65f_03c0u32.to_le_bytes();
    let (emitted, shim_offset, shim_len) = emit_windows_receiver_pe(
        &WindowsReceiverFixture {
            target,
            body_bytes: &body_bytes,
            shim_name: "omega_windows_arm64_installed_entry_ram",
            bss_size: partitions.end_offset as usize,
            stack_top_offset: allocation_offset as usize,
            ram_offsets: &ram_offsets,
            header_offsets: &header_offsets,
        },
        &storage,
    );
    let pe = &emitted.bytes;

    // 1. Independently verify PE32+ headers, machine word 0xAA64, DYNAMIC_BASE, and entry point.
    assert_eq!(&pe[0..2], b"MZ");
    let pe_offset = read_u32(pe, 0x3c) as usize;
    assert_eq!(&pe[pe_offset..pe_offset + 4], b"PE\0\0");
    assert_eq!(
        read_u16(pe, pe_offset + 4),
        0xaa64,
        "COFF machine must be IMAGE_FILE_MACHINE_ARM64"
    );
    let optional = pe_offset + 24;
    assert_eq!(read_u16(pe, optional), 0x20b, "PE32+ optional magic");
    assert_eq!(
        read_u16(pe, optional + 70) & 0x0140,
        0x0140,
        "ARM64 PE must set NX_COMPAT and DYNAMIC_BASE"
    );
    let shim_bytes = &emitted.final_text_bytes[shim_offset..shim_offset + shim_len];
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
        let offset = optional + 112 + index * 8;
        (read_u32(pe, offset), read_u32(pe, offset + 4))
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
    let ilt_rva = read_u32(rdata, 0);
    let dll_name_rva = read_u32(rdata, 12);
    assert_eq!(read_u32(rdata, 16), iat_rva);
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
        let ilt_entry = read_u64(rdata, rva_to_rdata(ilt_rva) + slot * 8);
        let iat_entry = read_u64(rdata, rva_to_rdata(iat_rva) + slot * 8);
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
        let adrp_word = read_u32(thunk_bytes, 0);
        let ldr_word = read_u32(thunk_bytes, 4);
        let br_word = read_u32(thunk_bytes, 8);
        assert_eq!(adrp_word & !0x60ff_ffe0, 0x9000_0010, "adrp x16");
        assert_eq!(ldr_word & !0x003f_fc00, 0xf940_0210, "ldr x16, [x16, #imm]");
        assert_eq!(br_word, 0xd61f_0200, "br x16");
        let immediate = ((adrp_word >> 5) & 0x7ffff) << 2 | ((adrp_word >> 29) & 3);
        let signed_pages = (i64::from(immediate) << 43) >> 43;
        let thunk_va = emitted.final_image_layout.text_address + region.section_offset as u64;
        let page_va = (thunk_va & !0xfff)
            .checked_add_signed(signed_pages * 4096)
            .unwrap();
        let scaled_offset = u64::from((ldr_word >> 10) & 0xfff) * 8;
        assert_eq!(page_va + scaled_offset, *expected_slot_va);
    }

    // 4. Validate every instruction in the emitted receiver shim.
    let shim_address = emitted.final_image_layout.text_address + shim_offset as u64;
    let selected_entry = emitted.final_image_layout.text_address;
    let validate = |bytes: &[u8], entry: u64, image_output: &image::EmittedImageOutput| {
        super::validate_windows_arm64_rows(
            bytes,
            shim_address,
            entry,
            image_output,
            partitions,
            &rows,
        )
    };
    validate(shim_bytes, selected_entry, &emitted)
        .expect("emitted Windows ARM64 receiver shim must validate cleanly");

    // 5. Negative controls: every single bit flip in the shim must reject.
    for bit in 0..shim_bytes.len() * 8 {
        let mut corrupted = shim_bytes.to_vec();
        corrupted[bit / 8] ^= 1 << (bit % 8);
        assert!(
            validate(&corrupted, selected_entry, &emitted).is_err(),
            "bit {bit} mutation must reject"
        );
    }

    // Negative controls: wrong entry, wrong BSS, truncated bytes, missing import.
    assert!(validate(shim_bytes, selected_entry + 4, &emitted).is_err());
    assert!(
        validate(
            &shim_bytes[..shim_bytes.len() - 4],
            selected_entry,
            &emitted
        )
        .is_err()
    );
    for remove_index in 0..WINDOWS_RECEIVER_IMPORTS.len() {
        let mut missing_import = emitted.clone();
        let thunk_position = missing_import
            .executable_regions
            .regions
            .iter()
            .enumerate()
            .filter_map(|(index, region)| {
                (region.origin == image::FinalExecutableRegionOrigin::ImportThunk).then_some(index)
            })
            .nth(remove_index)
            .unwrap();
        missing_import
            .executable_regions
            .regions
            .remove(thunk_position);
        assert!(
            validate(shim_bytes, selected_entry, &missing_import).is_err(),
            "missing import {remove_index} must reject"
        );
    }
    let mut shifted_bss = emitted.clone();
    shifted_bss.final_image_layout.bss_address += 16;
    assert!(validate(shim_bytes, selected_entry, &shifted_bss).is_err());
}

#[test]
fn windows_x86_64_and_unix_arm64_hosted_receivers_stay_valid() {
    use entry_planning::test_support::hosted_entry::{ReceiverStorage, plan_hosted_entry};
    use machine_code::hosted_entry::HostedEntryMode;
    use placement::encoding::test_support::encode_hosted_entry;

    let storage = [ReceiverStorage {
        contents: vec![0x29, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00],
        observation_header: b"OMEGARAM-X64-TEST".to_vec(),
        runtime_position: 0,
    }];
    // Windows x86-64 PE emission + shared import lookup verification.
    let x64 = target::NativeTarget::windows_x64();
    let (emitted, shim_offset, shim_len) = emit_windows_receiver_pe(
        &WindowsReceiverFixture {
            target: x64,
            body_bytes: &[0xc3u8],
            shim_name: "omega_windows_x86_64_installed_entry_ram",
            bss_size: 256,
            stack_top_offset: 112,
            ram_offsets: &[112],
            header_offsets: &[112 + storage[0].contents.len()],
        },
        &storage,
    );
    let x64_shim = &emitted.final_text_bytes[shim_offset..shim_offset + shim_len];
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
