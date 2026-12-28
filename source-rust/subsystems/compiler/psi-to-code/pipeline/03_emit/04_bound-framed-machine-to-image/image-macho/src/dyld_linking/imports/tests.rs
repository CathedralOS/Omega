// Unit tests for Mach-O import thunk installation, bind encoding, and pairing validation.

use super::{
    install_import_thunks, patch_import_thunks, validate_import_thunk_footprints,
    write_macho_bind_info_for_segment,
};
use crate::dyld_linking::load_commands::write_macho_load_dylib_command;
use crate::isa::MachoIsa;
use arena::Handle;
use calling_conventions::{MachineRegister, MachineState, MachineStateSet};
use image::{
    FinalExecutableRegionOrigin, FinalImage, FinalImageImport, FinalImageImportPlan,
    FinalImageLayout, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
};
use native_object::SymbolKind;
use target::{
    ForeignLocatorCandidate, MachoPlatform, NativeTarget, TargetProfile, normalize_foreign_locator,
};

const TEST_LAYOUT: FinalImageLayout = FinalImageLayout {
    text_address: 0x1000,
    data_address: 0x2000,
    bss_address: 0x3000,
};

fn insert_write_import(image: &mut FinalImage) -> Handle<FinalImageSymbol> {
    let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_write".into(),
        kind: SymbolKind::Import,
        ..FinalImageSymbol::default()
    });
    let profile = if image.target == NativeTarget::macos_x64() {
        TargetProfile::MacosX64
    } else {
        TargetProfile::MacosArm64
    };
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
            symbol: b"_write".to_vec(),
        },
        profile,
    )
    .expect("valid libSystem locator");
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: symbol,
        import: FinalImageImportPlan::Normalized(locator.into()),
    });
    image::test_support::install_imports(image);
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            symbol_handle: symbol,
            ..FinalImageRelocation::default()
        });
    symbol
}

fn image_with_referenced_import() -> FinalImage {
    let mut image = crate::test_support::image(NativeTarget::macos_arm64(), Default::default());
    insert_write_import(&mut image);
    image
}

fn image_with_normalized_import(
    install_name: Vec<u8>,
    bind_symbol: Vec<u8>,
    diagnostic_symbol: &str,
) -> FinalImage {
    let mut image = image_with_referenced_import();
    let symbol_handle = image
        .symbol_table
        .imports
        .iter()
        .next()
        .expect("one import symbol")
        .1
        .symbol_handle;
    image.symbol_table.symbols.get_mut(symbol_handle).name = diagnostic_symbol.into();
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name,
            symbol: bind_symbol,
        },
        TargetProfile::MacosArm64,
    )
    .expect("valid structural Mach-O locator");
    let import_handle = image
        .symbol_table
        .imports
        .iter()
        .next()
        .expect("one referenced import")
        .0;
    image.symbol_table.imports.get_mut(import_handle).import =
        FinalImageImportPlan::Normalized((locator).into());
    image::test_support::install_imports(&mut image);
    image
}

fn patch_test_thunks(image: &mut FinalImage, thunks: &[super::MachoImportThunk]) {
    patch_import_thunks(image, &TEST_LAYOUT, thunks).expect("test Mach-O thunk should patch");
}

#[test]
fn image_writer_requires_the_closed_import_program() {
    let mut image = image_with_referenced_import();
    image.import_program.imports.clear();
    let error =
        install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos).unwrap_err();
    assert!(error.message.contains("closed encoded program"));
    assert!(image.memory.text.is_empty());

    let mut image = image_with_referenced_import();
    image.import_program.imports[0].body.operands[0].offset = 4;
    let error =
        install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos).unwrap_err();
    assert!(error.message.contains("operand contract"));
    assert!(image.memory.text.is_empty());
}

#[test]
fn installed_import_thunks_enter_the_executable_region_inventory() {
    let mut image = image_with_referenced_import();

    let imports = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect("valid libSystem import");
    patch_test_thunks(&mut image, &imports.thunks);
    validate_import_thunk_footprints(&image, &imports.thunks)
        .expect("patched Mach-O thunk bytes should validate");

    assert_eq!(imports.thunks.len(), 1);
    assert_eq!(image.executable_regions.len(), 1);
    assert_eq!(
        image.executable_regions[0].origin,
        FinalExecutableRegionOrigin::ImportThunk
    );
    assert_eq!(image.executable_regions[0].byte_count, 12);
    assert_eq!(image.executable_regions[0].symbol.as_ref(), "_write");
    let footprint = image.executable_regions[0]
        .footprint
        .as_ref()
        .expect("validated thunk should carry footprint evidence");
    assert!(
        footprint
            .registers()
            .contains(MachineRegister::Aarch64X(16))
    );
}

#[test]
fn mutated_import_thunk_opcode_rejects_final_validation() {
    let mut image = image_with_referenced_import();
    let imports = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect("valid libSystem import");
    patch_test_thunks(&mut image, &imports.thunks);
    image.memory.text[9] = 0;

    let diagnostic = validate_import_thunk_footprints(&image, &imports.thunks)
        .expect_err("mutated Mach-O thunk opcode must reject");
    assert!(diagnostic.message.contains("canonical slot branch"));
}

#[test]
fn x86_64_import_thunks_emit_and_validate_the_closed_jmp_rip_form() {
    let mut image = crate::test_support::image(NativeTarget::macos_x64(), Default::default());
    insert_write_import(&mut image);

    let imports = install_import_thunks(&mut image, MachoIsa::X86_64, MachoPlatform::Macos)
        .expect("valid x86-64 libSystem import");
    assert_eq!(imports.thunks.len(), 1);
    assert_eq!(image.executable_regions[0].byte_count, 6);
    assert_eq!(image.memory.text.len(), 6);
    assert_eq!(image.memory.data.len(), 8);

    patch_import_thunks(&mut image, &TEST_LAYOUT, &imports.thunks)
        .expect("x86-64 Mach-O thunk should patch");
    assert_eq!(&image.memory.text[..], &[0xff, 0x25, 0xfa, 0x0f, 0, 0]);

    validate_import_thunk_footprints(&image, &imports.thunks)
        .expect("patched x86-64 thunk bytes should validate");
    let footprint = image.executable_regions[0]
        .footprint
        .as_ref()
        .expect("validated thunk should carry footprint evidence");
    assert!(!footprint.registers().contains(MachineRegister::X86Rax));
    assert!(
        footprint
            .machine_state()
            .contains_all(MachineStateSet::new([MachineState::InstructionPointer]))
    );
}

#[test]
fn x86_64_mutated_import_thunk_rejects_final_validation() {
    let mut image = crate::test_support::image(NativeTarget::macos_x64(), Default::default());
    insert_write_import(&mut image);
    let imports = install_import_thunks(&mut image, MachoIsa::X86_64, MachoPlatform::Macos)
        .expect("valid x86-64 libSystem import");
    patch_import_thunks(&mut image, &TEST_LAYOUT, &imports.thunks).expect("patch");
    image.memory.text[0] = 0xff;
    image.memory.text[1] = 0x24;

    assert!(validate_import_thunk_footprints(&image, &imports.thunks).is_err());
}

#[test]
fn normalized_macho_locator_emits_exact_raw_load_and_bind_bytes() {
    let install_name = b"/tmp/lib\xffomega.dylib".to_vec();
    let bind_symbol = b"_raw_\xfe_entry".to_vec();
    let mut image = image_with_normalized_import(
        install_name.clone(),
        bind_symbol.clone(),
        "unrelated diagnostic label",
    );

    let imports = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect("normalized Mach-O import");

    assert_eq!(imports.thunks.len(), 1);
    assert_eq!(
        imports.thunks[0].symbol.as_ref(),
        "unrelated diagnostic label"
    );
    assert_eq!(imports.thunks[0].bind_symbol, bind_symbol);
    assert_eq!(imports.thunks[0].library, install_name);
    assert_eq!(imports.thunks[0].dylib_ordinal, 2);
    assert_eq!(imports.dylibs.len(), 2);
    let mut load_command_buffer =
        image::OutputBuffer::with_exact_capacity(imports.dylibs[1].command_size().unwrap())
            .unwrap();
    write_macho_load_dylib_command(&mut load_command_buffer, &imports.dylibs[1])
        .expect("valid dylib load command");
    let load_command = load_command_buffer.into_image_bytes().unwrap();
    assert_eq!(
        &load_command[24..24 + install_name.len()],
        install_name.as_slice()
    );
    let mut bind_info = Vec::new();
    write_macho_bind_info_for_segment(&mut bind_info, &imports.thunks, 2)
        .expect("executable DATA segment fits");
    let mut expected_prefix = vec![0x12, 0x40];
    expected_prefix.extend(&bind_symbol);
    expected_prefix.push(0);
    assert!(bind_info.starts_with(&expected_prefix));
}

#[test]
fn normalized_macho_imports_deduplicate_raw_install_names_and_share_ordinal() {
    let install_name = b"/tmp/libomega-custom.dylib".to_vec();
    let mut image =
        image_with_normalized_import(install_name.clone(), b"_first".to_vec(), "first diagnostic");
    let second_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "second diagnostic".into(),
        kind: SymbolKind::Import,
        ..FinalImageSymbol::default()
    });
    let second_locator = normalize_foreign_locator(
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: install_name.clone(),
            symbol: b"_second".to_vec(),
        },
        TargetProfile::MacosArm64,
    )
    .expect("second normalized locator");
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: second_symbol,
        import: FinalImageImportPlan::Normalized((second_locator).into()),
    });
    image::test_support::install_imports(&mut image);
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            symbol_handle: second_symbol,
            ..FinalImageRelocation::default()
        });

    let imports = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect("two normalized imports");

    assert_eq!(imports.dylibs.len(), 2);
    assert_eq!(imports.dylibs[1].path.as_ref(), install_name);
    assert_eq!(
        imports
            .thunks
            .iter()
            .map(|thunk| thunk.dylib_ordinal)
            .collect::<Vec<_>>(),
        vec![2, 2]
    );
}

#[test]
fn wrong_normalized_locator_case_rejects_without_image_mutation() {
    let mut image = image_with_referenced_import();
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::PeByName {
            library: b"KERNEL32.dll".to_vec(),
            export: b"ExitProcess".to_vec(),
        },
        TargetProfile::WindowsX64,
    )
    .expect("valid PE locator");
    let import_handle = image.symbol_table.imports.iter().next().unwrap().0;
    image.symbol_table.imports.get_mut(import_handle).import =
        FinalImageImportPlan::Normalized((locator).into());
    let before = image.clone();

    let diagnostic = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect_err("non-Mach-O normalized locator must reject");

    assert!(diagnostic.message.contains("non-Mach-O"));
    assert_eq!(image, before);
}

#[test]
fn duplicate_import_row_rejects_without_image_mutation() {
    let mut image = image_with_referenced_import();
    let duplicate = image.symbol_table.imports.iter().next().unwrap().1.clone();
    image.symbol_table.imports.insert(duplicate);
    let before = image.clone();

    let diagnostic = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect_err("duplicate import row must reject");

    assert!(diagnostic.message.contains("duplicate import rows"));
    assert_eq!(image, before);
}

#[test]
fn repeated_normalized_identity_rejects_without_image_mutation() {
    let mut image =
        image_with_normalized_import(b"/tmp/libomega.dylib".to_vec(), b"_same".to_vec(), "first");
    let locator = image
        .symbol_table
        .imports
        .iter()
        .next()
        .and_then(|(_, import)| match &import.import {
            FinalImageImportPlan::Normalized(locator) => Some(locator.clone()),
            _ => None,
        })
        .unwrap();
    let second_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "second".into(),
        kind: SymbolKind::Import,
        ..FinalImageSymbol::default()
    });
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: second_symbol,
        import: FinalImageImportPlan::Normalized(locator),
    });
    image::test_support::install_imports(&mut image);
    let before = image.clone();

    let diagnostic = install_import_thunks(&mut image, MachoIsa::Aarch64, MachoPlatform::Macos)
        .expect_err("one normalized identity cannot name two import symbols");

    assert!(diagnostic.message.contains("same exact locator"));
    assert_eq!(image, before);
}

#[test]
fn more_than_fifteen_dylibs_emit_canonical_uleb_bind_ordinals_on_arm64_and_x86_64() {
    for (target, profile, relocation_kind, isa) in [
        (
            NativeTarget::macos_arm64(),
            TargetProfile::MacosArm64,
            native_object::RelocationKind::Aarch64Branch26,
            MachoIsa::Aarch64,
        ),
        (
            NativeTarget::macos_x64(),
            TargetProfile::MacosX64,
            native_object::RelocationKind::X86_64Relative32,
            MachoIsa::X86_64,
        ),
    ] {
        let mut text = Vec::new();
        for _ in 0..16 {
            match relocation_kind {
                native_object::RelocationKind::Aarch64Branch26 => {
                    text.extend_from_slice(&0x9400_0000u32.to_le_bytes());
                }
                native_object::RelocationKind::X86_64Relative32 => {
                    text.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
                }
                native_object::RelocationKind::Aarch64Page21
                | native_object::RelocationKind::Aarch64PageOffset12
                | native_object::RelocationKind::Absolute64 => unreachable!(),
            }
        }
        match relocation_kind {
            native_object::RelocationKind::Aarch64Branch26 => {
                text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
            }
            native_object::RelocationKind::X86_64Relative32 => {
                text.push(0xc3);
            }
            native_object::RelocationKind::Aarch64Page21
            | native_object::RelocationKind::Aarch64PageOffset12
            | native_object::RelocationKind::Absolute64 => unreachable!(),
        }
        let text_size = text.len();
        let mut image = crate::test_support::image(
            target,
            image::FinalImageMemory {
                text,
                ..Default::default()
            },
        );
        image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "entry".into(),
            section: FinalImageSection::Text,
            size: text_size,
            kind: SymbolKind::Function,
            ..FinalImageSymbol::default()
        });
        for index in 0..16u32 {
            let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: format!("diagnostic-{index}").into(),
                kind: SymbolKind::Import,
                ..FinalImageSymbol::default()
            });
            let locator = normalize_foreign_locator(
                ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: format!("/tmp/libomega-{index}.dylib").into_bytes(),
                    symbol: format!("_entry_{index}").into_bytes(),
                },
                profile,
            )
            .expect("valid distinct locator");
            image.symbol_table.imports.insert(FinalImageImport {
                symbol_handle: symbol,
                import: FinalImageImportPlan::Normalized(locator.into()),
            });
            image::test_support::install_imports(&mut image);
            let reloc_offset = match relocation_kind {
                native_object::RelocationKind::Aarch64Branch26 => (index as usize) * 4,
                native_object::RelocationKind::X86_64Relative32 => (index as usize) * 5 + 1,
                native_object::RelocationKind::Aarch64Page21
                | native_object::RelocationKind::Aarch64PageOffset12
                | native_object::RelocationKind::Absolute64 => unreachable!(),
            };
            image
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Text,
                    offset: reloc_offset,
                    byte_width: 4,
                    symbol_handle: symbol,
                    kind: relocation_kind,
                    addend: 0,
                });
        }

        let mut thunk_probe = image.clone();
        let installed = install_import_thunks(&mut thunk_probe, isa, MachoPlatform::Macos)
            .expect("17 dylib ordinals must install cleanly");
        assert_eq!(installed.dylibs.len(), 17);
        assert_eq!(installed.thunks.len(), 16);
        assert_eq!(installed.thunks[13].dylib_ordinal, 15);
        assert_eq!(installed.thunks[14].dylib_ordinal, 16);
        assert_eq!(installed.thunks[15].dylib_ordinal, 17);

        let mut encoded_bind = Vec::new();
        write_macho_bind_info_for_segment(&mut encoded_bind, &installed.thunks, 2)
            .expect("17-dylib bind stream must encode");
        assert_eq!(
            encoded_bind.len(),
            super::bind_info_size(&installed.thunks),
            "bind_info_size must match exact unpadded written byte length"
        );
        for ordinal in 2u8..=15 {
            assert!(
                encoded_bind.contains(&(0x10 | ordinal)),
                "ordinal {ordinal} must use BIND_OPCODE_SET_DYLIB_ORDINAL_IMM"
            );
        }
        assert!(
            encoded_bind.windows(2).any(|window| window == [0x20, 0x10]),
            "ordinal 16 must encode canonically as [0x20, 0x10]"
        );
        assert!(
            encoded_bind.windows(2).any(|window| window == [0x20, 0x11]),
            "ordinal 17 must encode canonically as [0x20, 0x11]"
        );

        let output = crate::emit_macho_executable(image)
            .expect("17-dylib Mach-O executable must emit and self-validate");
        image::verify_macho64_image(&output.bytes)
            .expect("emitted 17-dylib Mach-O executable must pass verify_macho64_image");
        super::validate_macho_import_binding_pairing(
            &output.final_text_bytes,
            &output.executable_regions,
            &output.data_regions,
            target,
        )
        .expect("emitted 17-dylib thunks and slots must pair cleanly");
    }
}

#[test]
fn bind_info_rejects_invalid_ordinal_and_empty_or_nul_symbol() {
    let valid_thunk = super::MachoImportThunk {
        symbol: "_write".into(),
        bind_symbol: b"_write".to_vec(),
        text_offset: 0,
        data_offset: 8,
        library: b"/usr/lib/libSystem.B.dylib".to_vec(),
        dylib_ordinal: 1,
    };
    let mut imm_bytes = Vec::new();
    write_macho_bind_info_for_segment(&mut imm_bytes, std::slice::from_ref(&valid_thunk), 2)
        .expect("ordinal 1 encodes via IMM");
    assert_eq!(
        imm_bytes.len(),
        super::bind_info_size(std::slice::from_ref(&valid_thunk))
    );
    assert_eq!(imm_bytes[0], 0x11);

    let mut ordinal_16 = valid_thunk.clone();
    ordinal_16.dylib_ordinal = 16;
    let mut uleb16_bytes = Vec::new();
    write_macho_bind_info_for_segment(&mut uleb16_bytes, std::slice::from_ref(&ordinal_16), 2)
        .expect("ordinal 16 encodes via ULEB");
    assert_eq!(
        uleb16_bytes.len(),
        super::bind_info_size(std::slice::from_ref(&ordinal_16))
    );
    assert_eq!(&uleb16_bytes[..2], &[0x20, 0x10]);

    let mut ordinal_300 = valid_thunk.clone();
    ordinal_300.dylib_ordinal = 300;
    let mut uleb300_bytes = Vec::new();
    write_macho_bind_info_for_segment(&mut uleb300_bytes, std::slice::from_ref(&ordinal_300), 2)
        .expect("ordinal 300 encodes via multi-byte ULEB");
    assert_eq!(
        uleb300_bytes.len(),
        super::bind_info_size(std::slice::from_ref(&ordinal_300))
    );
    assert_eq!(&uleb300_bytes[..3], &[0x20, 0xac, 0x02]);

    let mut zero_ordinal = valid_thunk.clone();
    zero_ordinal.dylib_ordinal = 0;
    let error = write_macho_bind_info_for_segment(&mut Vec::new(), &[zero_ordinal], 2).unwrap_err();
    assert!(error.message.contains("dylib ordinal 0"));

    let mut empty_sym = valid_thunk.clone();
    empty_sym.bind_symbol.clear();
    let error = write_macho_bind_info_for_segment(&mut Vec::new(), &[empty_sym], 2).unwrap_err();
    assert!(error.message.contains("bind symbol"));

    let mut nul_sym = valid_thunk;
    nul_sym.bind_symbol = b"_wr\0ite".to_vec();
    let error = write_macho_bind_info_for_segment(&mut Vec::new(), &[nul_sym], 2).unwrap_err();
    assert!(error.message.contains("bind symbol"));
}

#[test]
fn import_pairing_rejects_empty_symbol_and_x86_64_thunk_address_overflow() {
    // x86-64 JMP qword ptr [rip + 0]: ff 25 00 00 00 00
    let text = [0xffu8, 0x25, 0x00, 0x00, 0x00, 0x00];
    let data = [0u8; 8];
    let mut exec_overflow = image::place_executable_extent(
        &text,
        vec![image::FinalExecutableRegion {
            origin: FinalExecutableRegionOrigin::ImportThunk,
            section_offset: 0,
            byte_count: 6,
            symbol: "_write".into(),
            entry_effects: None,
            footprint: None,
        }],
        0x1000,
    )
    .expect("place executable extent");
    exec_overflow.regions[0].address = u64::MAX - 2;
    let data_regions = image::place_data_extent(
        &data,
        vec![image::FinalDataRegion {
            origin: image::FinalDataRegionOrigin::ImportBindingSlot,
            section_offset: 0,
            byte_count: 8,
            symbol: "_write".into(),
        }],
        0x2000,
        "initialized-data",
    )
    .expect("place data extent");
    let error = super::validate_macho_import_binding_pairing(
        &text,
        &exec_overflow,
        &data_regions,
        NativeTarget::macos_x64(),
    )
    .unwrap_err();
    assert!(error.message.contains("overflows"));

    let mut exec_empty = image::place_executable_extent(
        &text,
        vec![image::FinalExecutableRegion {
            origin: FinalExecutableRegionOrigin::ImportThunk,
            section_offset: 0,
            byte_count: 6,
            symbol: "_write".into(),
            entry_effects: None,
            footprint: None,
        }],
        0x1000,
    )
    .expect("place executable extent");
    exec_empty.regions[0].symbol = "".into();
    let mut data_empty = image::place_data_extent(
        &data,
        vec![image::FinalDataRegion {
            origin: image::FinalDataRegionOrigin::ImportBindingSlot,
            section_offset: 0,
            byte_count: 8,
            symbol: "_write".into(),
        }],
        0x1006,
        "initialized-data",
    )
    .expect("place data extent");
    data_empty.regions[0].symbol = "".into();
    let error = super::validate_macho_import_binding_pairing(
        &text,
        &exec_empty,
        &data_empty,
        NativeTarget::macos_x64(),
    )
    .unwrap_err();
    assert!(error.message.contains("found 0"));
}
