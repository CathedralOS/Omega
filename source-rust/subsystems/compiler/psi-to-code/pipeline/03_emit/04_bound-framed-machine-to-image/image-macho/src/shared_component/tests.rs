// Unit and round-trip tests for Mach-O `MH_DYLIB` shared components, foreign
// shared libraries, and export-trie validation.

use super::{
    MachoComponentExport, emit_macho_foreign_shared_library_for_platform,
    emit_macho_shared_component_for_platform,
};
use crate::test_support::{
    add_relocation, add_symbol, commands, find_command_offset, segment, segment_offset, word,
};
use image::{FinalImage, FinalImageMemory, FinalImageSection, SharedLibraryExport};
use native_object::{RelocationKind, SymbolKind};

fn image(target: target::NativeTarget) -> (FinalImage, Vec<MachoComponentExport>) {
    let text = if target.architecture == target::Architecture::Aarch64 {
        0xd65f_03c0u32.to_le_bytes().to_vec()
    } else {
        vec![0xc3, 0, 0, 0]
    };
    let mut image = crate::test_support::image(
        target,
        FinalImageMemory {
            text,
            data: vec![0; 13],
            bss_size: 24,
            bss_alignment: 16,
        },
    );
    let entry = add_symbol(
        &mut image,
        "selected component entry",
        FinalImageSection::Text,
        0,
        4,
        SymbolKind::Function,
    );
    image.symbol_table.entry_symbol = entry;
    let storage = add_symbol(
        &mut image,
        "owned storage",
        FinalImageSection::Bss,
        0,
        24,
        SymbolKind::Object,
    );
    add_relocation(
        &mut image,
        FinalImageSection::Data,
        0,
        8,
        storage,
        RelocationKind::Absolute64,
    );
    (
        image,
        vec![MachoComponentExport {
            symbol: entry,
            name: b"__exact_selected_slot".to_vec(),
            slot_commitment: [7; 32],
        }],
    )
}

fn as_shared_exports(exports: &[MachoComponentExport]) -> Vec<SharedLibraryExport> {
    exports
        .iter()
        .map(|export| SharedLibraryExport {
            symbol: export.symbol,
            name: export.name.clone(),
            ordinal: None,
        })
        .collect()
}

#[test]
fn dylib_preserves_original_exports_and_rebases_under_its_own_segment_order() {
    for target in [
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::macos_x64(),
    ] {
        let (original, exports) = image(target);
        let text = original.memory.text.clone();
        let data = original.memory.data.clone();
        let emitted = emit_macho_shared_component_for_platform(
            original,
            exports.clone(),
            target::MachoPlatform::Macos,
        )
        .expect("emit actual dylib");
        assert_eq!(emitted.image().memory.text, text);
        assert_eq!(emitted.image().memory.data, data);
        assert_eq!(emitted.exports(), exports);
        let bytes = emitted.contents();
        assert_eq!(word(bytes, 12), 6); // MH_DYLIB, never a renamed MH_EXECUTE.
        assert_eq!(word(bytes, 24), 0x85); // Two-level dyld, no executable PIE flag.
        let load_commands = commands(bytes);
        assert!(
            !load_commands
                .iter()
                .any(|command| matches!(word(command, 0), 0xe | 0x8000_0028))
        );
        assert!(!load_commands.iter().any(
            |command| word(command, 0) == 0x19 && &command[8..24] == b"__PAGEZERO\0\0\0\0\0\0"
        ));
        let dyld_offset = find_command_offset(bytes, 0x8000_0022).unwrap();
        let rebase = word(bytes, dyld_offset + 8) as usize;
        assert_eq!(bytes[rebase], 0x11);
        assert_eq!(bytes[rebase + 1], 0x21); // Actual DATA segment index one.
        let text_offset = word(segment(bytes, b"__TEXT\0\0\0\0\0\0\0\0\0\0"), 72 + 48) as usize;
        super::validate_export_trie(
            bytes,
            emitted.image(),
            &as_shared_exports(emitted.exports()),
            text_offset,
            0,
        )
        .expect("independent actual-tree replay");
        let signature_offset = find_command_offset(bytes, 0x1d).unwrap();
        let signature_start = word(bytes, signature_offset + 8) as usize;
        let directory = u32::from_be_bytes(
            bytes[signature_start + 16..signature_start + 20]
                .try_into()
                .unwrap(),
        ) as usize
            + signature_start;
        assert_eq!(
            u64::from_be_bytes(bytes[directory + 80..directory + 88].try_into().unwrap()),
            0
        );
        assert!(
            crate::code_signature_identifier(bytes)
                .unwrap()
                .starts_with("omega-component-")
        );
    }
}

#[test]
fn export_reader_rejects_identity_offset_cycle_truncation_and_unreachable_bytes() {
    let expected: &[(&[u8], u64)] = &[(b"slot", 256)];
    let bytes = super::exports::encode(expected).unwrap();
    super::exports::validate(&bytes, expected).unwrap();
    let last = bytes.len() - 1;
    for (index, xor_or_set, is_xor) in [
        (last - 2, 1u8, true), // Actual exported address, retaining the exact name.
        (4, 0, false),         // Root's child points back into root.
        (last - 3, 4, false),  // Nonregular export flags.
    ] {
        let mut wrong = bytes.clone();
        if is_xor {
            wrong[index] ^= xor_or_set;
        } else {
            wrong[index] = xor_or_set;
        }
        assert!(super::exports::validate(&wrong, expected).is_err());
    }
    for length in 0..bytes.len() {
        assert!(super::exports::validate(&bytes[..length], expected).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(super::exports::validate(&trailing, expected).is_err());
    assert!(super::exports::validate(&bytes, &[(b"other", 256)]).is_err());
    let joined: &[(&[u8], u64)] = &[(b"shared", 8), (b"sharing", 12)];
    super::exports::validate(&super::exports::encode(joined).unwrap(), joined).unwrap();
}

#[test]
fn rejected_exports_return_the_complete_original_image_and_roster() {
    let (original, mut exports) = image(target::NativeTarget::macos_arm64());
    let text = original.memory.text.clone();
    let data = original.memory.data.clone();
    exports.push(exports[0].clone());
    let expected = exports.clone();
    let (returned, exports, diagnostic) =
        emit_macho_shared_component_for_platform(original, exports, target::MachoPlatform::Macos)
            .unwrap_err()
            .into_parts();
    assert_eq!(returned.memory.text, text);
    assert_eq!(returned.memory.data, data);
    assert_eq!(exports, expected);
    assert!(diagnostic.message.contains("duplicate"));
}

#[test]
fn dyld_segment_immediates_refuse_out_of_range_indices() {
    let (image, _) = image(target::NativeTarget::macos_arm64());
    assert!(
        crate::dyld_linking::imports::write_macho_bind_info_for_segment(&mut Vec::new(), &[], 16)
            .is_err()
    );
    assert!(crate::dyld_linking::rebases::macho_rebase_info_for_segment(&image, 16).is_err());
}

#[test]
fn foreign_shared_library_exports_text_and_relocated_data_tables() {
    for target in [
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::macos_x64(),
    ] {
        let (text, callback_size, get_factory_offset, get_factory_size) = match target.architecture
        {
            target::Architecture::X86_64 => (
                vec![0xb8, 77, 0, 0, 0, 0xc3, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3],
                6usize,
                6usize,
                8usize,
            ),
            target::Architecture::Aarch64 => (
                vec![
                    0xa0, 0x09, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6, 0x00, 0x00, 0x00, 0x90, 0x00,
                    0x00, 0x00, 0x91, 0xc0, 0x03, 0x5f, 0xd6,
                ],
                8usize,
                8usize,
                12usize,
            ),
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("Mach-O shared-component tests only run on macOS AArch64 and x86-64")
            }
        };
        let mut data = vec![0u8; 32];
        data[8..16].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());

        let mut img = crate::test_support::image(
            target,
            FinalImageMemory {
                text,
                data,
                ..Default::default()
            },
        );
        let callback_sym = add_symbol(
            &mut img,
            "callback_fn",
            FinalImageSection::Text,
            0,
            callback_size,
            SymbolKind::Function,
        );
        let get_factory_sym = add_symbol(
            &mut img,
            "get_factory",
            FinalImageSection::Text,
            get_factory_offset,
            get_factory_size,
            SymbolKind::Function,
        );
        let vtable_sym = add_symbol(
            &mut img,
            "vtable",
            FinalImageSection::Data,
            0,
            16,
            SymbolKind::Object,
        );
        let factory_sym = add_symbol(
            &mut img,
            "factory_table",
            FinalImageSection::Data,
            16,
            16,
            SymbolKind::Object,
        );
        img.symbol_table.entry_symbol = get_factory_sym;

        for (offset, symbol) in [(0, callback_sym), (16, vtable_sym), (24, callback_sym)] {
            add_relocation(
                &mut img,
                FinalImageSection::Data,
                offset,
                8,
                symbol,
                RelocationKind::Absolute64,
            );
        }
        match target.architecture {
            target::Architecture::X86_64 => add_relocation(
                &mut img,
                FinalImageSection::Text,
                9,
                4,
                factory_sym,
                RelocationKind::X86_64Relative32,
            ),
            target::Architecture::Aarch64 => {
                add_relocation(
                    &mut img,
                    FinalImageSection::Text,
                    8,
                    4,
                    factory_sym,
                    RelocationKind::Aarch64Page21,
                );
                add_relocation(
                    &mut img,
                    FinalImageSection::Text,
                    12,
                    4,
                    factory_sym,
                    RelocationKind::Aarch64PageOffset12,
                );
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("Mach-O shared-component tests only run on macOS AArch64 and x86-64")
            }
        }

        let emitted = emit_macho_foreign_shared_library_for_platform(
            img,
            b"@rpath/libplugin.dylib".to_vec(),
            vec![
                SharedLibraryExport {
                    symbol: get_factory_sym,
                    name: b"_get_factory".to_vec(),
                    ordinal: None,
                },
                SharedLibraryExport {
                    symbol: factory_sym,
                    name: b"_factory_table".to_vec(),
                    ordinal: None,
                },
            ],
            target::MachoPlatform::Macos,
        )
        .expect("foreign Mach-O dylib emits and passes export-trie + rebase validation");
        assert!(!emitted.contents().is_empty());
    }
}

#[test]
fn foreign_shared_library_rejects_bss_and_ordinal_exports() {
    let mut img = crate::test_support::image(
        target::NativeTarget::macos_arm64(),
        FinalImageMemory {
            text: vec![0xc0, 0x03, 0x5f, 0xd6],
            bss_size: 16,
            bss_alignment: 8,
            ..Default::default()
        },
    );
    let fn_sym = add_symbol(
        &mut img,
        "f",
        FinalImageSection::Text,
        0,
        4,
        SymbolKind::Function,
    );
    let bss_sym = add_symbol(
        &mut img,
        "g",
        FinalImageSection::Bss,
        0,
        16,
        SymbolKind::Object,
    );

    for rejected_export in [
        SharedLibraryExport {
            symbol: bss_sym,
            name: b"_g".to_vec(),
            ordinal: None,
        },
        SharedLibraryExport {
            symbol: fn_sym,
            name: b"_f".to_vec(),
            ordinal: Some(1),
        },
    ] {
        assert!(
            emit_macho_foreign_shared_library_for_platform(
                img.clone(),
                b"@rpath/libbad.dylib".to_vec(),
                vec![rejected_export],
                target::MachoPlatform::Macos
            )
            .is_err()
        );
    }
}

#[test]
fn validate_export_trie_checks_header_dyld_info_linkedit_and_signature() {
    let (img, exports) = image(target::NativeTarget::macos_arm64());
    let emitted =
        emit_macho_shared_component_for_platform(img, exports, target::MachoPlatform::Macos)
            .expect("shared component emits");
    let base = emitted.contents().to_vec();
    let shared_exports = as_shared_exports(emitted.exports());
    let text_offset = word(segment(&base, b"__TEXT\0\0\0\0\0\0\0\0\0\0"), 72 + 48) as usize;
    let dyld_at = find_command_offset(&base, 0x8000_0022).expect("dyld info command");
    let linkedit_at = segment_offset(&base, b"__LINKEDIT\0\0\0\0\0\0");
    let sig_at = find_command_offset(&base, 0x1d).expect("code signature command");

    // Positive twin: baseline image and rebase-only LC_DYLD_INFO_ONLY with bind_off = 0.
    super::validate_export_trie(&base, emitted.image(), &shared_exports, text_offset, 0)
        .expect("baseline dylib passes");
    let mut rebase_only = base.clone();
    assert_eq!(word(&rebase_only, dyld_at + 20), 0, "fixture has no binds");
    rebase_only[dyld_at + 16..dyld_at + 20].copy_from_slice(&0u32.to_le_bytes());
    super::validate_export_trie(
        &rebase_only,
        emitted.image(),
        &shared_exports,
        text_offset,
        0,
    )
    .expect("rebase-only dylib with bind_off = 0 passes");

    // Negative twins: wrong magic, MH_EXECUTE filetype, empty code signature size, shrunk __LINKEDIT.
    for (patch_offset, patch_bytes) in [
        (0usize, 0xfeed_faceu32.to_le_bytes().as_slice()),
        (12, 2u32.to_le_bytes().as_slice()),
        (sig_at + 12, 0u32.to_le_bytes().as_slice()),
        (linkedit_at + 48, 8u64.to_le_bytes().as_slice()),
    ] {
        let mut bad = base.clone();
        bad[patch_offset..patch_offset + patch_bytes.len()].copy_from_slice(patch_bytes);
        assert!(
            super::validate_export_trie(&bad, emitted.image(), &shared_exports, text_offset, 0)
                .is_err()
        );
    }
}
