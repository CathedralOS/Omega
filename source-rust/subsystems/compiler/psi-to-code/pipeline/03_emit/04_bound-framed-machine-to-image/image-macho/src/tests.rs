// End-to-end tests for Mach-O executable emission, BSS/data layout, eager
// imports, ad-hoc code signing, and loader-mapping validation on ARM64 and x86-64.

use image::{
    FinalImage, FinalImageMemory, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
};
use native_object::{RelocationKind, SymbolKind};
use target::{ForeignLocatorCandidate, TargetProfile, normalize_foreign_locator};

fn dylib_import(
    profile: TargetProfile,
    install_name: &[u8],
    symbol: &str,
) -> image::FinalImageImportPlan {
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: install_name.to_vec(),
            symbol: symbol.as_bytes().to_vec(),
        },
        profile,
    )
    .expect("valid Mach-O dylib locator");
    image::FinalImageImportPlan::Normalized(locator.into())
}

fn word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn wide(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

fn segment<'image>(bytes: &'image [u8], name: &[u8; 16]) -> &'image [u8] {
    let mut cursor = 32;
    let mut matching = None;
    for _ in 0..word(bytes, 16) {
        let end = cursor + word(bytes, cursor + 4) as usize;
        if word(bytes, cursor) == 0x19 && bytes.get(cursor + 8..cursor + 24) == Some(name) {
            assert!(matching.replace(&bytes[cursor..end]).is_none());
        }
        cursor = end;
    }
    assert_eq!(cursor, 32 + word(bytes, 20) as usize);
    matching.expect("one exact segment")
}

fn storage_image(data_size: usize, bss_size: usize, bss_alignment: usize) -> FinalImage {
    storage_image_for(
        target::NativeTarget::macos_arm64(),
        0xd65f_03c0u32.to_le_bytes().to_vec(), // ret
        data_size,
        bss_size,
        bss_alignment,
    )
}

fn storage_image_for(
    target: target::NativeTarget,
    text: Vec<u8>,
    data_size: usize,
    bss_size: usize,
    bss_alignment: usize,
) -> FinalImage {
    let text_size = text.len();
    let mut image = crate::test_support::image(
        target,
        FinalImageMemory {
            text,
            data: vec![0; data_size],
            bss_size,
            bss_alignment,
        },
    );
    image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "entry".into(),
        section: FinalImageSection::Text,
        size: text_size,
        kind: SymbolKind::Function,
        ..Default::default()
    });
    if data_size >= 8 && bss_size > 0 {
        let storage = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "storage".into(),
            section: FinalImageSection::Bss,
            size: bss_size,
            ..Default::default()
        });
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                byte_width: 8,
                symbol_handle: storage,
                kind: RelocationKind::Absolute64,
                ..Default::default()
            });
    }
    image
}

#[test]
fn emitted_bss_matches_relocated_storage_and_writable_segment() {
    for (data_size, bss_size, alignment) in [
        (13, 24, 16),
        (13, 0x4000, 0x4000),
        (16, 24, 16),
        (0, 24, 16),
        (0, 0x8000, 0x10000),
    ] {
        let output = super::emit_macho_executable(storage_image(data_size, bss_size, alignment))
            .expect("emit storage image");
        let text = segment(&output.bytes, b"__TEXT\0\0\0\0\0\0\0\0\0\0");
        let text_offset = word(text, 72 + 48) as usize;
        assert_eq!(
            output.final_text_bytes.as_ptr(),
            output.bytes[text_offset..].as_ptr()
        );
        let data = segment(&output.bytes, b"__DATA\0\0\0\0\0\0\0\0\0\0");
        let (sections, remainder) = data[72..].as_chunks::<80>();
        assert!(remainder.is_empty());
        assert_eq!(sections.len(), word(data, 64) as usize);
        let bss = sections
            .iter()
            .find(|section| &section[..16] == b"__bss\0\0\0\0\0\0\0\0\0\0\0")
            .expect("BSS section");
        let bss_address = wide(bss, 32);
        assert_eq!(
            bss_address, output.final_image_layout.bss_address,
            "loader and relocation disagree for data={data_size}, alignment={alignment}"
        );
        assert_eq!(bss_address % alignment as u64, 0);
        assert_eq!(wide(bss, 40), bss_size as u64);
        assert_eq!(word(bss, 48), 0, "zero-fill has no file payload");
        assert_eq!(word(bss, 52), alignment.trailing_zeros());
        assert_eq!(word(bss, 64), 1, "S_ZEROFILL");
        assert_eq!(word(data, 56), 3, "maximum read/write, non-executable");
        assert_eq!(word(data, 60), 3, "initial read/write, non-executable");
        assert_eq!(wide(data, 48), data_size as u64);
        assert!(bss_address >= wide(data, 24) + data_size as u64);
        assert!(bss_address + bss_size as u64 <= wide(data, 24) + wide(data, 32));
        let linkedit = segment(&output.bytes, b"__LINKEDIT\0\0\0\0\0\0");
        assert!(wide(linkedit, 24) >= bss_address + bss_size as u64);
        if data_size >= 8 {
            assert_eq!(wide(&output.final_data_bytes, 0), bss_address);
            let file_offset = wide(data, 40) as usize;
            assert_eq!(
                output.final_data_bytes.as_ptr(),
                output.bytes[file_offset..].as_ptr()
            );
            assert_eq!(wide(&output.bytes, file_offset), bss_address);
        }
    }
}

fn validate_mapping(output: &image::ExecutableImageOutput) -> Result<(), diagnostics::Diagnostic> {
    super::validate_macho_loader_mapping(
        &output.bytes,
        output.final_image_layout,
        &output.final_text_bytes,
        &output.final_data_bytes,
        output.bss_bytes,
        target::NativeTarget::macos_arm64(),
        0,
    )
}

#[test]
fn main_stack_rounds_once_and_validation_requires_the_planned_size() {
    let target = target::NativeTarget::macos_arm64();
    let last = 8 * 1024 * 1024 - target::LOADER_STACK_HEADROOM_BYTES;
    assert_eq!(target.macho_stack_size(last), Some(0));
    assert_eq!(target.macho_stack_size(last + 1), Some(8_454_144));
    assert_eq!(target.macho_stack_size(u64::MAX), None);
    let output = super::emit_macho_program(storage_image(0, 0, 16), None, 8_454_144).unwrap();
    assert!(
        validate_mapping(&output).is_err(),
        "a nondefault reserve must match the plan"
    );
    super::validate_macho_loader_mapping(
        &output.bytes,
        output.final_image_layout,
        &output.final_text_bytes,
        &output.final_data_bytes,
        output.bss_bytes,
        target,
        8_454_144,
    )
    .unwrap();
}

fn x86_64_storage_image(data_size: usize, bss_size: usize, bss_alignment: usize) -> FinalImage {
    storage_image_for(
        target::NativeTarget::macos_x64(),
        vec![0xc3], // ret
        data_size,
        bss_size,
        bss_alignment,
    )
}

fn validate_x86_64_mapping(
    output: &image::ExecutableImageOutput,
) -> Result<(), diagnostics::Diagnostic> {
    super::validate_macho_loader_mapping(
        &output.bytes,
        output.final_image_layout,
        &output.final_text_bytes,
        &output.final_data_bytes,
        output.bss_bytes,
        target::NativeTarget::macos_x64(),
        0,
    )
}

#[test]
fn x86_64_emission_writes_intel_cpu_fields_and_four_kib_pages() {
    let output =
        super::emit_macho_executable(x86_64_storage_image(13, 24, 16)).expect("emit x86-64");
    assert_eq!(output.format.as_ref(), "mach-o-x86_64-executable");
    assert_eq!(word(&output.bytes, 0), 0xfeed_facf);
    assert_eq!(word(&output.bytes, 4), 0x0100_0007, "CPU_TYPE_X86_64");
    assert_eq!(
        word(&output.bytes, 8),
        0x8000_0003,
        "CPU_SUBTYPE_X86_64_ALL|LIB64"
    );
    let data = segment(&output.bytes, b"__DATA\0\0\0\0\0\0\0\0\0\0");
    assert_eq!(wide(data, 40), 0x1000);
    assert_eq!(output.final_image_layout.data_address, 0x1_0000_1000);
    validate_x86_64_mapping(&output).expect("x86-64 loader mapping");
}

#[test]
fn x86_64_loader_mapping_accepts_storage_variations() {
    for (data_size, bss_size, alignment) in [
        (0, 0, 1),
        (13, 0, 8),
        (13, 0, 0x10000),
        (0, 24, 16),
        (13, 24, 16),
        (13, 0x4000, 0x4000),
        (0, 0x8000, 0x10000),
    ] {
        let output =
            super::emit_macho_executable(x86_64_storage_image(data_size, bss_size, alignment))
                .expect("emit x86-64 storage variation");
        validate_x86_64_mapping(&output).expect("exact x86-64 loader mapping");
    }
}

#[test]
fn x86_64_loader_mapping_accepts_eager_import_storage() {
    let mut image = storage_image_for(
        target::NativeTarget::macos_x64(),
        vec![0xc3, 0, 0, 0],
        13,
        24,
        16,
    );
    let imported = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_write".into(),
        kind: SymbolKind::Import,
        ..Default::default()
    });
    image.symbol_table.imports.insert(image::FinalImageImport {
        symbol_handle: imported,
        import: dylib_import(
            TargetProfile::MacosX64,
            b"/usr/lib/libSystem.B.dylib",
            "_write",
        ),
    });
    image::test_support::install_imports(&mut image);
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            byte_width: 4,
            symbol_handle: imported,
            kind: RelocationKind::X86_64Relative32,
            ..Default::default()
        });
    let output = super::emit_macho_executable(image).expect("emit x86-64 eager import");
    validate_x86_64_mapping(&output).expect("x86-64 eager import loader mapping");
    let thunk = output
        .executable_regions
        .regions
        .iter()
        .find(|region| region.origin == image::FinalExecutableRegionOrigin::ImportThunk)
        .expect("x86-64 import thunk region");
    assert_eq!(thunk.byte_count, 6);
    let thunk_bytes = &output.final_text_bytes[thunk.section_offset..thunk.section_offset + 6];
    assert_eq!(&thunk_bytes[..2], &[0xff, 0x25]);
    super::validate_macho_import_binding_pairing(
        &output.final_text_bytes,
        &output.executable_regions,
        &output.data_regions,
        target::NativeTarget::macos_x64(),
    )
    .expect("x86-64 thunk↔slot pairing");
}

#[test]
fn macho_emission_refuses_a_target_off_the_two_supported_diagonals() {
    let elf = storage_image_for(target::NativeTarget::linux_x64(), vec![0xc3], 0, 0, 1);
    assert!(super::emit_macho_executable(elf).is_err());
}

fn segment_offset(bytes: &[u8], name: &[u8; 16]) -> usize {
    segment(bytes, name).as_ptr() as usize - bytes.as_ptr() as usize
}

#[test]
fn loader_mapping_accepts_storage_variations() {
    for (data_size, bss_size, alignment) in [
        (0, 0, 1),
        (13, 0, 8),
        (13, 0, 0x10000),
        (0, 24, 16),
        (13, 24, 16),
        (13, 0x4000, 0x4000),
        (0, 0x8000, 0x10000),
    ] {
        let output = super::emit_macho_executable(storage_image(data_size, bss_size, alignment))
            .expect("emit storage variation");
        validate_mapping(&output).expect("exact loader mapping");
    }
}

#[test]
fn loader_mapping_accepts_eager_import_storage() {
    for (install_name, name) in [
        (&b"/usr/lib/libSystem.B.dylib"[..], "_write"),
        (&b"/usr/lib/libobjc.A.dylib"[..], "_objc_msgSend"),
    ] {
        let mut image = storage_image(13, 24, 16);
        crate::codec_bytes::patch_encoded(&mut image.memory.text, 0, 0x9400_0000u32.to_le_bytes());
        let imported = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: name.into(),
            kind: SymbolKind::Import,
            ..Default::default()
        });
        image.symbol_table.imports.insert(image::FinalImageImport {
            symbol_handle: imported,
            import: dylib_import(TargetProfile::MacosArm64, install_name, name),
        });
        image::test_support::install_imports(&mut image);
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                byte_width: 4,
                symbol_handle: imported,
                kind: RelocationKind::Aarch64Branch26,
                ..Default::default()
            });
        let output = super::emit_macho_executable(image).expect("emit eager import");
        validate_mapping(&output).expect("eager import loader mapping");
    }
}

#[test]
fn loader_mapping_rejects_segment_and_zero_fill_corruption() {
    let original =
        super::emit_macho_executable(storage_image(13, 24, 16)).expect("emit storage image");
    let data_offset = segment_offset(&original.bytes, b"__DATA\0\0\0\0\0\0\0\0\0\0");
    let text_offset = segment_offset(&original.bytes, b"__TEXT\0\0\0\0\0\0\0\0\0\0");
    let linkedit_offset = segment_offset(&original.bytes, b"__LINKEDIT\0\0\0\0\0\0");
    for mutation in 0..10 {
        let mut output = original.clone();
        let mut bytes = output.bytes.to_vec();
        match mutation {
            0 => bytes[data_offset + 68..data_offset + 72].copy_from_slice(&1u32.to_le_bytes()),
            1 => bytes[data_offset + 40..data_offset + 48].copy_from_slice(&0u64.to_le_bytes()),
            2 => {
                bytes[40..56].copy_from_slice(b"__ALIAS\0\0\0\0\0\0\0\0\0");
                bytes[56..64]
                    .copy_from_slice(&output.final_image_layout.data_address.to_le_bytes());
            }
            3 => bytes[data_offset + 60..data_offset + 64].copy_from_slice(&7u32.to_le_bytes()),
            4 => bytes[text_offset + 24..text_offset + 32].copy_from_slice(&0u64.to_le_bytes()),
            5 => bytes[linkedit_offset + 24..linkedit_offset + 32]
                .copy_from_slice(&output.final_image_layout.data_address.to_le_bytes()),
            6 => {
                let bss_file_offset = wide(&bytes, data_offset + 40) as usize
                    + (output.final_image_layout.bss_address
                        - output.final_image_layout.data_address) as usize;
                bytes[bss_file_offset] = 1;
            }
            7 => {
                let file_offset = wide(&bytes, data_offset + 40) as usize;
                bytes[file_offset] ^= 1;
            }
            8 => bytes[data_offset + 32..data_offset + 40].copy_from_slice(&u64::MAX.to_le_bytes()),
            _ => bytes[text_offset + 68..text_offset + 72].copy_from_slice(&1u32.to_le_bytes()),
        }
        output.bytes = bytes.into();
        assert!(validate_mapping(&output).is_err(), "mutation {mutation}");
    }
}

fn code_signature_identifier(bytes: &[u8]) -> String {
    super::code_signature_identifier(bytes).expect("one signed CodeDirectory identifier")
}

#[test]
fn authored_identifier_is_bound_into_the_code_directory() {
    for (target, ret_instruction) in [
        (
            target::NativeTarget::macos_arm64(),
            0xd65f_03c0u32.to_le_bytes().to_vec(),
        ),
        (target::NativeTarget::macos_x64(), vec![0xc3]),
    ] {
        let make_image = || storage_image_for(target, ret_instruction.clone(), 13, 24, 16);
        let fallback =
            super::emit_macho_executable(make_image()).expect("emit leaf-fallback image");
        assert_eq!(code_signature_identifier(&fallback.bytes), "omega-program");
        assert_eq!(fallback.file_name.as_ref(), "omega-program");
        let signed = super::emit_macho_executable_signed(make_image(), "com.omega.window-app")
            .expect("emit authored-identifier image");
        assert_eq!(
            code_signature_identifier(&signed.bytes),
            "com.omega.window-app"
        );
        assert_ne!(
            fallback.bytes, signed.bytes,
            "the signing identity is part of the emitted bytes"
        );
        let repeated = super::emit_macho_executable_signed(make_image(), "com.omega.window-app")
            .expect("re-emit authored-identifier image");
        assert_eq!(
            signed.bytes, repeated.bytes,
            "signed emission is deterministic for one bound identifier"
        );
        assert!(
            super::emit_macho_executable_signed(make_image(), "").is_err(),
            "an empty signing identifier rejects before image emission"
        );
    }
}

#[test]
fn loader_mapping_rejects_malformed_command_envelopes() {
    let original =
        super::emit_macho_executable(storage_image(0, 24, 16)).expect("emit storage image");
    for (offset, value) in [
        (0, 0),
        (12, 1),
        (24, 0),
        (28, 1),
        (16, u32::MAX),
        (16, 1),
        (20, u32::MAX),
        (36, 0),
        (36, 7),
        (36, u32::MAX),
        (32, 0x8000_0034),
    ] {
        let mut output = original.clone();
        let mut bytes = output.bytes.to_vec();
        crate::codec_bytes::patch_encoded(&mut bytes, offset, value.to_le_bytes());
        output.bytes = bytes.into();
        assert!(
            validate_mapping(&output).is_err(),
            "offset {offset}, value {value}"
        );
    }
    for length in [0, 7, 31, 40, original.bytes.len() - 1] {
        let mut output = original.clone();
        output.bytes.truncate(length);
        assert!(
            validate_mapping(&output).is_err(),
            "truncated length {length}"
        );
    }
}

#[test]
fn loader_mapping_rejects_out_of_bounds_dyld_info_and_code_signature() {
    let mut image = storage_image(13, 24, 16);
    crate::codec_bytes::patch_encoded(&mut image.memory.text, 0, 0x9400_0000u32.to_le_bytes());
    let imported = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_write".into(),
        kind: SymbolKind::Import,
        ..Default::default()
    });
    image.symbol_table.imports.insert(image::FinalImageImport {
        symbol_handle: imported,
        import: dylib_import(
            TargetProfile::MacosArm64,
            b"/usr/lib/libSystem.B.dylib",
            "_write",
        ),
    });
    image::test_support::install_imports(&mut image);
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            byte_width: 4,
            symbol_handle: imported,
            kind: RelocationKind::Aarch64Branch26,
            ..Default::default()
        });
    let original = super::emit_macho_executable(image).expect("emit import image");
    validate_mapping(&original).expect("baseline import image passes");

    let read_u32 =
        |bytes: &[u8], off: usize| u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
    let mut cursor = 32usize;
    let mut dyld_at = None;
    let mut sig_at = None;
    for _ in 0..read_u32(&original.bytes, 16) {
        let command = read_u32(&original.bytes, cursor);
        let size = read_u32(&original.bytes, cursor + 4) as usize;
        if command == 0x8000_0022 {
            dyld_at = Some(cursor);
        } else if command == 0x1d {
            sig_at = Some(cursor);
        }
        cursor += size;
    }
    let dyld = dyld_at.expect("LC_DYLD_INFO_ONLY command");
    let signature = sig_at.expect("LC_CODE_SIGNATURE command");
    let past_eof = (original.bytes.len() as u32) + 8;

    for (label, offset, value) in [
        ("rebase past EOF", dyld + 8, past_eof),
        ("bind past EOF", dyld + 16, past_eof),
        ("zero code signature size", signature + 12, 0u32),
        ("code signature past EOF", signature + 8, past_eof),
    ] {
        let mut output = original.clone();
        let mut bytes = output.bytes.to_vec();
        crate::codec_bytes::patch_encoded(&mut bytes, offset, value.to_le_bytes());
        output.bytes = bytes.into();
        assert!(
            validate_mapping(&output).is_err(),
            "loader mapping should reject {label}"
        );
    }
}

#[test]
fn emit_macho_rejects_nul_code_signature_identifier_and_invalid_bss_alignment() {
    let ok = super::emit_macho_executable_signed(storage_image(13, 24, 16), "com.omega.ok")
        .expect("valid identifier and power-of-two BSS alignment succeed");
    assert_eq!(code_signature_identifier(&ok.bytes), "com.omega.ok");

    let nul_err =
        super::emit_macho_executable_signed(storage_image(13, 24, 16), "com.omega.ok\0trailing")
            .expect_err("interior NUL byte in code signature identifier must be refused");
    assert!(
        nul_err.message.contains("NUL"),
        "unexpected diagnostic: {}",
        nul_err.message
    );

    for bad_alignment in [0usize, 3] {
        let bss_err = super::emit_macho_executable(storage_image(13, 24, bad_alignment))
            .expect_err("non-power-of-two Mach-O BSS alignment must be refused");
        assert!(
            bss_err.message.contains("power of two"),
            "unexpected diagnostic for alignment {bad_alignment}: {}",
            bss_err.message
        );
    }
}

#[test]
fn emit_macho_rejects_malformed_symtab_symbols_and_oob_entry_offset() {
    // 1. Embedded NUL in a symtab symbol name must be refused.
    let mut nul_symbol = storage_image(0, 0, 8);
    nul_symbol.symbol_table.symbols.insert(FinalImageSymbol {
        name: "bad\0sym".into(),
        section: FinalImageSection::Text,
        offset: 0,
        size: 4,
        kind: SymbolKind::Function,
    });
    let err = super::emit_macho_executable(nul_symbol)
        .expect_err("embedded NUL in Mach-O symbol name must be refused");
    assert!(err.message.contains("NUL"), "{err:?}");

    // 2. Symbol targeting .data when no __data section is emitted must be refused.
    let mut missing_data = storage_image(0, 0, 8);
    missing_data.symbol_table.symbols.insert(FinalImageSymbol {
        name: "dangling_data".into(),
        section: FinalImageSection::Data,
        offset: 0,
        size: 0,
        kind: SymbolKind::Object,
    });
    let err = super::emit_macho_executable(missing_data)
        .expect_err("symbol targeting absent __data section must be refused");
    assert!(err.message.contains("__data"), "{err:?}");

    // 3. Symbol targeting .bss when no __bss section is emitted must be refused.
    let mut missing_bss = storage_image(8, 0, 8);
    missing_bss.symbol_table.symbols.insert(FinalImageSymbol {
        name: "dangling_bss".into(),
        section: FinalImageSection::Bss,
        offset: 0,
        size: 0,
        kind: SymbolKind::Object,
    });
    let err = super::emit_macho_executable(missing_bss)
        .expect_err("symbol targeting absent __bss section must be refused");
    assert!(err.message.contains("__bss"), "{err:?}");

    // 4. Symbol offset beyond section length must be refused.
    let mut oob_symbol = storage_image(8, 0, 8);
    oob_symbol.symbol_table.symbols.insert(FinalImageSymbol {
        name: "past_data".into(),
        section: FinalImageSection::Data,
        offset: 16,
        size: 0,
        kind: SymbolKind::Object,
    });
    let err = super::emit_macho_executable(oob_symbol)
        .expect_err("symbol offset past .data length must be refused");
    assert!(err.message.contains("exceeds .data length"), "{err:?}");

    // 5. Entry symbol offset past .text length must be refused.
    let mut oob_entry = storage_image(0, 0, 8);
    oob_entry
        .symbol_table
        .symbols
        .get_mut(oob_entry.symbol_table.entry_symbol)
        .offset = 64;
    let err = super::emit_macho_executable(oob_entry)
        .expect_err("entry symbol offset past .text length must be refused");
    assert!(err.message.contains("exceeds .text length"), "{err:?}");
}

#[test]
fn rejects_unaligned_straddling_entry_invalid_stack_size_and_truncated_thunk_region() {
    use super::{
        emit_macho_executable, emit_macho_program, validate_macho_import_binding_pairing,
        validate_macho_loader_mapping,
    };

    // 1. Entry at exact .text end, unaligned ARM64 entry, and straddling ARM64 entry are refused.
    for (text_len, entry_offset) in [(4usize, 4usize), (8, 2), (6, 4)] {
        let mut image = storage_image(0, 0, 8);
        image.memory.text = vec![0x1f; text_len];
        let entry_handle = image.symbol_table.entry_symbol;
        image.symbol_table.symbols.get_mut(entry_handle).offset = entry_offset;
        assert!(
            emit_macho_executable(image).is_err(),
            "text_len={text_len}, entry_offset={entry_offset} must be rejected"
        );
    }
    let mut aligned_arm64 = storage_image(0, 0, 8);
    aligned_arm64.memory.text = vec![0x1f; 8];
    let entry_handle = aligned_arm64.symbol_table.entry_symbol;
    aligned_arm64
        .symbol_table
        .symbols
        .get_mut(entry_handle)
        .offset = 4;
    assert!(emit_macho_executable(aligned_arm64).is_ok());

    // 2. Unaligned or > i64::MAX LC_MAIN stack sizes are rejected unconditionally during emission.
    for bad_stack in [1u64, (i64::MAX as u64) + 1] {
        assert!(
            emit_macho_program(storage_image(0, 0, 8), None, bad_stack).is_err(),
            "stack_size={bad_stack} must be rejected"
        );
    }
    assert!(
        emit_macho_program(
            storage_image(0, 0, 8),
            None,
            target::LOADER_STACK_HEADROOM_BYTES,
        )
        .is_ok()
    );

    // 3. Loader mapping verifier rejects an ARM64 entry that leaves fewer than 4 bytes in __text.
    let mut six_byte_text = storage_image(0, 0, 8);
    six_byte_text.memory.text = vec![0x1f; 6];
    let emitted = emit_macho_executable(six_byte_text).expect("entry at 0 in 6-byte text emits");
    let mut tampered = emitted.bytes.to_vec();
    // Locate LC_MAIN (0x8000_0028) and advance entryoff by 4 so only 2 bytes remain in __text.
    let cmd_count = u32::from_le_bytes(tampered[16..20].try_into().unwrap()) as usize;
    let mut cursor = 32usize;
    let mut patched_main = false;
    for _ in 0..cmd_count {
        let command = u32::from_le_bytes(tampered[cursor..cursor + 4].try_into().unwrap());
        let size =
            u32::from_le_bytes(tampered[cursor + 4..cursor + 8].try_into().unwrap()) as usize;
        if command == 0x8000_0028 {
            let entry = u64::from_le_bytes(tampered[cursor + 8..cursor + 16].try_into().unwrap());
            tampered[cursor + 8..cursor + 16].copy_from_slice(&(entry + 4).to_le_bytes());
            patched_main = true;
            break;
        }
        cursor += size;
    }
    assert!(patched_main);
    assert!(
        validate_macho_loader_mapping(
            &tampered,
            emitted.final_image_layout,
            &emitted.final_text_bytes,
            &emitted.final_data_bytes,
            emitted.bss_bytes,
            target::NativeTarget::macos_arm64(),
            0,
        )
        .is_err()
    );

    // 4. Import binding pairing rejects a thunk region whose byte_count differs from thunk_size.
    let mut import_image = storage_image(0, 0, 8);
    let import_symbol = import_image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_exit".into(),
        section: FinalImageSection::None,
        offset: 0,
        size: 0,
        kind: SymbolKind::Import,
    });
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::MachODylibSymbol {
            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
            symbol: b"_exit".to_vec(),
        },
        target::TargetProfile::MacosArm64,
    )
    .expect("valid libSystem locator");
    import_image
        .symbol_table
        .imports
        .insert(image::FinalImageImport {
            symbol_handle: import_symbol,
            import: image::FinalImageImportPlan::Normalized(locator.into()),
        });
    import_image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            offset: 0,
            byte_width: 4,
            symbol_handle: import_symbol,
            addend: 0,
            kind: RelocationKind::Aarch64Branch26,
        });
    image::test_support::install_imports(&mut import_image);
    let import_output = emit_macho_executable(import_image).expect("emit import image");
    assert!(
        validate_macho_import_binding_pairing(
            &import_output.final_text_bytes,
            &import_output.executable_regions,
            &import_output.data_regions,
            target::NativeTarget::macos_arm64(),
        )
        .is_ok()
    );
    let mut shortened_regions = import_output.executable_regions.clone();
    let thunk_region = shortened_regions
        .regions
        .iter_mut()
        .find(|region| region.origin == image::FinalExecutableRegionOrigin::ImportThunk)
        .expect("import thunk region");
    thunk_region.byte_count -= 4;
    assert!(
        validate_macho_import_binding_pairing(
            &import_output.final_text_bytes,
            &shortened_regions,
            &import_output.data_regions,
            target::NativeTarget::macos_arm64(),
        )
        .is_err()
    );
}

#[test]
fn emit_macho_program_for_ios_and_simulator_writes_exact_build_version_platform() {
    for (platform, expected_platform_id) in [
        (target::MachoPlatform::Macos, 1u32),
        (target::MachoPlatform::Ios, 2u32),
        (target::MachoPlatform::IosSimulator, 7u32),
    ] {
        let output = super::emit_macho_program_for_platform(
            storage_image(0, 0, 8),
            Some("org.omega.ios-smoke"),
            0,
            platform,
        )
        .expect("Mach-O emission for platform should succeed");
        let bytes = output.bytes.as_slice();
        let cmd_count = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
        let mut cursor = 32usize;
        let mut found_platform = None;
        for _ in 0..cmd_count {
            let command = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            let size =
                u32::from_le_bytes(bytes[cursor + 4..cursor + 8].try_into().unwrap()) as usize;
            if command == 0x32 {
                found_platform = Some(u32::from_le_bytes(
                    bytes[cursor + 8..cursor + 12].try_into().unwrap(),
                ));
                break;
            }
            cursor += size;
        }
        assert_eq!(found_platform, Some(expected_platform_id));
    }
}

#[test]
fn emit_macho_uuid_is_deterministic_and_unique_per_platform() {
    fn extract_uuid(bytes: &[u8]) -> [u8; 16] {
        let cmd_count = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
        let mut cursor = 32usize;
        for _ in 0..cmd_count {
            let cmd = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            let size =
                u32::from_le_bytes(bytes[cursor + 4..cursor + 8].try_into().unwrap()) as usize;
            if cmd == 0x1b {
                return bytes[cursor + 8..cursor + 24].try_into().unwrap();
            }
            cursor += size;
        }
        panic!("LC_UUID command not found");
    }

    let ios_first = super::emit_macho_program_for_platform(
        storage_image(16, 32, 8),
        Some("org.omega.ios-uuid"),
        0,
        target::MachoPlatform::Ios,
    )
    .expect("first iOS emission should succeed");
    let ios_second = super::emit_macho_program_for_platform(
        storage_image(16, 32, 8),
        Some("org.omega.ios-uuid"),
        0,
        target::MachoPlatform::Ios,
    )
    .expect("second iOS emission should succeed");
    let sim_output = super::emit_macho_program_for_platform(
        storage_image(16, 32, 8),
        Some("org.omega.ios-uuid"),
        0,
        target::MachoPlatform::IosSimulator,
    )
    .expect("iOS simulator emission should succeed");

    let ios_uuid_first = extract_uuid(ios_first.bytes.as_slice());
    let ios_uuid_second = extract_uuid(ios_second.bytes.as_slice());
    let sim_uuid = extract_uuid(sim_output.bytes.as_slice());

    assert_eq!(
        ios_uuid_first, ios_uuid_second,
        "UUID must be deterministic"
    );
    assert_ne!(
        ios_uuid_first, sim_uuid,
        "distinct platforms must emit distinct UUIDs"
    );
    assert_eq!(ios_uuid_first[6] & 0xf0, 0x50, "RFC 4122 version 5");
    assert_eq!(ios_uuid_first[8] & 0xc0, 0x80, "RFC 4122 variant 1");
    assert_eq!(sim_uuid[6] & 0xf0, 0x50, "RFC 4122 version 5");
    assert_eq!(sim_uuid[8] & 0xc0, 0x80, "RFC 4122 variant 1");
}
