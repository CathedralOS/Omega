// Unit tests for canonical ULEB128 decoding in the Mach-O loader-fixup verifier.

use super::Stream;

#[test]
fn fixup_offsets_are_bounded_and_canonical() {
    for (encoded, expected) in [(&[0][..], 0), (&[0x7f][..], 127), (&[0x80, 1][..], 128)] {
        let mut stream = Stream { remaining: encoded };
        assert_eq!(stream.unsigned().unwrap(), expected);
        assert!(stream.remaining.is_empty());
    }
    for encoded in [
        &[0x80][..],
        &[0x80, 0][..],
        &[0xff, 0][..],
        &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2][..],
        &[0x80; 11][..],
    ] {
        assert!(Stream { remaining: encoded }.unsigned().is_err());
    }
}

#[test]
fn bind_stream_rejects_noncanonical_malformed_and_oob_uleb_ordinals() {
    use super::{MachoImportPointer, validate_macho_loader_fixups_for_segment};
    use image::{
        FinalImageImport, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation,
        FinalImageSection, FinalImageSymbol,
    };
    use native_object::SymbolKind;
    use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile, normalize_foreign_locator};

    let mut image = crate::test_support::image(
        NativeTarget::macos_arm64(),
        FinalImageMemory {
            text: 0xd65f_03c0u32.to_le_bytes().to_vec(),
            ..Default::default()
        },
    );
    image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "entry".into(),
        section: FinalImageSection::Text,
        size: 4,
        kind: SymbolKind::Function,
        ..Default::default()
    });
    let mut owned_locators = Vec::new();
    for index in 0..16usize {
        let install_name = format!("/tmp/libomega-fixup-{index}.dylib").into_bytes();
        let bind_symbol = format!("_fixup_entry_{index}").into_bytes();
        let symbol_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: format!("fixup-{index}").into(),
            kind: SymbolKind::Import,
            ..Default::default()
        });
        let locator = normalize_foreign_locator(
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: install_name.clone(),
                symbol: bind_symbol.clone(),
            },
            TargetProfile::MacosArm64,
        )
        .expect("valid Mach-O locator");
        image.symbol_table.imports.insert(FinalImageImport {
            symbol_handle,
            import: FinalImageImportPlan::Normalized(locator.into()),
        });
        image::test_support::install_imports(&mut image);
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                symbol_handle,
                ..Default::default()
            });
        owned_locators.push((index * 8, install_name, bind_symbol));
    }

    let output =
        crate::emit_macho_program_for_platform(image, None, 0, target::MachoPlatform::Macos)
            .expect("17-dylib Mach-O image emits");
    let pointers: Vec<MachoImportPointer<'_>> = owned_locators
        .iter()
        .map(|(data_offset, install_name, symbol)| MachoImportPointer {
            data_offset: *data_offset,
            install_name: install_name.as_slice(),
            symbol: symbol.as_slice(),
        })
        .collect();
    validate_macho_loader_fixups_for_segment(
        &output.bytes,
        &output.final_data_bytes,
        &[],
        &pointers,
        2,
    )
    .expect("emitted 17-dylib bind stream passes loader fixup validation");

    let read_u32 = |bytes: &[u8], offset: usize| -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    };
    let command_count = read_u32(&output.bytes, 16);
    let mut cursor = 32usize;
    let mut bind_offset = None;
    for _ in 0..command_count {
        let command = read_u32(&output.bytes, cursor);
        let cmdsize = read_u32(&output.bytes, cursor + 4) as usize;
        if command == 0x8000_0022 {
            bind_offset = Some(read_u32(&output.bytes, cursor + 16) as usize);
        }
        cursor += cmdsize;
    }
    let bind_start = bind_offset.expect("LC_DYLD_INFO_ONLY present");
    let bind_end = bind_start + {
        let mut end_cursor = 32usize;
        let mut size = 0usize;
        for _ in 0..command_count {
            let command = read_u32(&output.bytes, end_cursor);
            let cmdsize = read_u32(&output.bytes, end_cursor + 4) as usize;
            if command == 0x8000_0022 {
                size = read_u32(&output.bytes, end_cursor + 20) as usize;
            }
            end_cursor += cmdsize;
        }
        size
    };
    let uleb_pos = output.bytes[bind_start..bind_end]
        .windows(2)
        .position(|window| window == [0x20, 0x10])
        .map(|relative| bind_start + relative)
        .expect("canonical ULEB ordinal 16 opcode present");

    // 1. Non-canonical ULEB ordinal (15 must use 0x1f, not 0x20 0x0f).
    let mut noncanonical = output.bytes.to_vec();
    noncanonical[uleb_pos + 1] = 0x0f;
    assert!(
        validate_macho_loader_fixups_for_segment(
            &noncanonical,
            &output.final_data_bytes,
            &[],
            &pointers,
            2,
        )
        .is_err(),
        "non-canonical ULEB ordinal 15 must be rejected"
    );

    // 2. Non-zero immediate nibble on BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB (0x21 0x10).
    let mut bad_nibble = output.bytes.to_vec();
    bad_nibble[uleb_pos] = 0x21;
    assert!(
        validate_macho_loader_fixups_for_segment(
            &bad_nibble,
            &output.final_data_bytes,
            &[],
            &pointers,
            2,
        )
        .is_err(),
        "non-zero immediate nibble on 0x20 opcode must be rejected"
    );

    // 3. Out-of-bounds ULEB ordinal exceeding the 17 loaded LC_LOAD_DYLIB commands.
    let mut out_of_bounds = output.bytes.to_vec();
    out_of_bounds[uleb_pos + 1] = 0x12;
    assert!(
        validate_macho_loader_fixups_for_segment(
            &out_of_bounds,
            &output.final_data_bytes,
            &[],
            &pointers,
            2,
        )
        .is_err(),
        "out-of-bounds ULEB ordinal 18 must be rejected"
    );
}
