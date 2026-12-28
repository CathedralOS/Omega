// Unit and round-trip tests for Mach-O `MH_DYLIB` shared components, foreign
// shared libraries, and export-trie validation.

use super::{MachoComponentExport, emit_macho_shared_component};
use image::{
    FinalImage, FinalImageMemory, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
};
use native_object::{RelocationKind, SymbolKind};

fn word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}
fn commands(bytes: &[u8]) -> Vec<&[u8]> {
    let mut result = Vec::new();
    let mut cursor = 32;
    for _ in 0..word(bytes, 16) {
        let size = word(bytes, cursor + 4) as usize;
        result.push(&bytes[cursor..cursor + size]);
        cursor += size;
    }
    assert_eq!(cursor, 32 + word(bytes, 20) as usize);
    result
}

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
    let entry = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "selected component entry".into(),
        section: FinalImageSection::Text,
        size: 4,
        kind: SymbolKind::Function,
        ..Default::default()
    });
    image.symbol_table.entry_symbol = entry;
    let storage = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "owned storage".into(),
        section: FinalImageSection::Bss,
        size: 24,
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
    (
        image,
        vec![MachoComponentExport {
            symbol: entry,
            name: b"__exact_selected_slot".to_vec(),
            slot_commitment: [7; 32],
        }],
    )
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
        let emitted =
            emit_macho_shared_component(original, exports.clone()).expect("emit actual dylib");
        assert_eq!(emitted.image().memory.text, text);
        assert_eq!(emitted.image().memory.data, data);
        assert_eq!(emitted.exports(), exports);
        let bytes = emitted.contents();
        assert_eq!(word(bytes, 12), 6); // MH_DYLIB, never a renamed MH_EXECUTE.
        assert_eq!(word(bytes, 24), 0x85); // Two-level dyld, no executable PIE flag.
        let commands = commands(bytes);
        assert!(
            !commands
                .iter()
                .any(|command| matches!(word(command, 0), 0xe | 0x8000_0028))
        );
        assert!(!commands.iter().any(
            |command| word(command, 0) == 0x19 && &command[8..24] == b"__PAGEZERO\0\0\0\0\0\0"
        ));
        let dyld = commands
            .iter()
            .find(|command| word(command, 0) == 0x8000_0022)
            .unwrap();
        let rebase = word(dyld, 8) as usize;
        assert_eq!(bytes[rebase], 0x11);
        assert_eq!(bytes[rebase + 1], 0x21); // Actual DATA segment index one.
        let text_segment = commands
            .iter()
            .find(|command| {
                word(command, 0) == 0x19 && &command[8..24] == b"__TEXT\0\0\0\0\0\0\0\0\0\0"
            })
            .unwrap();
        let text_offset = word(text_segment, 72 + 48) as usize;
        let shared_exports: Vec<image::SharedLibraryExport> = emitted
            .exports()
            .iter()
            .map(|export| image::SharedLibraryExport {
                symbol: export.symbol,
                name: export.name.clone(),
                ordinal: None,
            })
            .collect();
        super::validate_export_trie(bytes, emitted.image(), &shared_exports, text_offset, 0)
            .expect("independent actual-tree replay");
        let signature = commands
            .iter()
            .find(|command| word(command, 0) == 0x1d)
            .unwrap();
        let signature_start = word(signature, 8) as usize;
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
    let mut wrong = bytes.clone();
    let last = wrong.len() - 1;
    wrong[last - 2] ^= 1; // Actual exported address, retaining the exact name.
    assert!(super::exports::validate(&wrong, expected).is_err());
    wrong = bytes.clone();
    wrong[4] = 0; // Root's child points back into root.
    assert!(super::exports::validate(&wrong, expected).is_err());
    wrong = bytes.clone();
    wrong[last - 3] = 4; // Nonregular export flags.
    assert!(super::exports::validate(&wrong, expected).is_err());
    for length in 0..bytes.len() {
        assert!(super::exports::validate(&bytes[..length], expected).is_err());
    }
    wrong = bytes.clone();
    wrong.push(0);
    assert!(super::exports::validate(&wrong, expected).is_err());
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
    let (returned, exports, diagnostic) = emit_macho_shared_component(original, exports)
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
    use super::emit_macho_foreign_shared_library;
    use arena::Handle;
    use image::{
        FinalImage, FinalImageMemory, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
        SharedLibraryExport,
    };
    use native_object::{RelocationKind, SymbolKind};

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

        let mut img = FinalImage::with_capacity(
            target,
            FinalImageMemory {
                text,
                data,
                ..Default::default()
            },
            Handle::invalid(),
            4,
            0,
            5,
        );
        let callback_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
            name: "callback_fn".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: callback_size,
            kind: SymbolKind::Function,
        });
        let get_factory_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
            name: "get_factory".into(),
            section: FinalImageSection::Text,
            offset: get_factory_offset,
            size: get_factory_size,
            kind: SymbolKind::Function,
        });
        let vtable_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
            name: "vtable".into(),
            section: FinalImageSection::Data,
            offset: 0,
            size: 16,
            kind: SymbolKind::Object,
        });
        let factory_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
            name: "factory_table".into(),
            section: FinalImageSection::Data,
            offset: 16,
            size: 16,
            kind: SymbolKind::Object,
        });
        img.symbol_table.entry_symbol = get_factory_sym;

        img.relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0,
                symbol_handle: callback_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        img.relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 16,
                symbol_handle: vtable_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        img.relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 24,
                symbol_handle: callback_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        match target.architecture {
            target::Architecture::X86_64 => {
                img.relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 9,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::X86_64Relative32,
                        addend: 0,
                        byte_width: 4,
                    });
            }
            target::Architecture::Aarch64 => {
                img.relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 8,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::Aarch64Page21,
                        addend: 0,
                        byte_width: 4,
                    });
                img.relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 12,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::Aarch64PageOffset12,
                        addend: 0,
                        byte_width: 4,
                    });
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("Mach-O shared-component tests only run on macOS AArch64 and x86-64")
            }
        }

        let emitted = emit_macho_foreign_shared_library(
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
        )
        .expect("foreign Mach-O dylib emits and passes export-trie + rebase validation");
        assert!(!emitted.contents().is_empty());
    }
}

#[test]
fn foreign_shared_library_rejects_bss_and_ordinal_exports() {
    use super::emit_macho_foreign_shared_library;
    use arena::Handle;
    use image::{
        FinalImage, FinalImageMemory, FinalImageSection, FinalImageSymbol, SharedLibraryExport,
    };
    use native_object::SymbolKind;

    let mut img = FinalImage::with_capacity(
        target::NativeTarget::macos_arm64(),
        FinalImageMemory {
            text: vec![0xc0, 0x03, 0x5f, 0xd6],
            bss_size: 16,
            bss_alignment: 8,
            ..Default::default()
        },
        Handle::invalid(),
        2,
        0,
        0,
    );
    let fn_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
        name: "f".into(),
        section: FinalImageSection::Text,
        offset: 0,
        size: 4,
        kind: SymbolKind::Function,
    });
    let bss_sym = img.symbol_table.symbols.insert(FinalImageSymbol {
        name: "g".into(),
        section: FinalImageSection::Bss,
        offset: 0,
        size: 16,
        kind: SymbolKind::Object,
    });

    assert!(
        emit_macho_foreign_shared_library(
            img.clone(),
            b"@rpath/libbad.dylib".to_vec(),
            vec![SharedLibraryExport {
                symbol: bss_sym,
                name: b"_g".to_vec(),
                ordinal: None,
            }],
        )
        .is_err()
    );
    assert!(
        emit_macho_foreign_shared_library(
            img,
            b"@rpath/libbad.dylib".to_vec(),
            vec![SharedLibraryExport {
                symbol: fn_sym,
                name: b"_f".to_vec(),
                ordinal: Some(1),
            }],
        )
        .is_err()
    );
}

#[test]
fn validate_export_trie_checks_header_dyld_info_linkedit_and_signature() {
    let (img, exports) = image(target::NativeTarget::macos_arm64());
    let emitted = emit_macho_shared_component(img, exports).expect("shared component emits");
    let base = emitted.contents().to_vec();
    let shared_exports: Vec<image::SharedLibraryExport> = emitted
        .exports()
        .iter()
        .map(|export| image::SharedLibraryExport {
            symbol: export.symbol,
            name: export.name.clone(),
            ordinal: None,
        })
        .collect();
    let mut text_offset = 0usize;
    let mut dyld_offset = None;
    let mut linkedit_offset = None;
    let mut signature_offset = None;
    let cmd_count = word(&base, 16) as usize;
    let mut cursor = 32usize;
    for _ in 0..cmd_count {
        let command = word(&base, cursor);
        let size = word(&base, cursor + 4) as usize;
        if command == 0x19 && &base[cursor + 8..cursor + 24] == b"__TEXT\0\0\0\0\0\0\0\0\0\0" {
            text_offset = word(&base, cursor + 72 + 48) as usize;
        } else if command == 0x19 && &base[cursor + 8..cursor + 24] == b"__LINKEDIT\0\0\0\0\0\0" {
            linkedit_offset = Some(cursor);
        } else if command == 0x8000_0022 {
            dyld_offset = Some(cursor);
        } else if command == 0x1d {
            signature_offset = Some(cursor);
        }
        cursor += size;
    }
    let dyld_at = dyld_offset.expect("dyld info command");
    let linkedit_at = linkedit_offset.expect("linkedit segment");
    let sig_at = signature_offset.expect("code signature command");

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

    // Negative twin: wrong magic or filetype (MH_EXECUTE instead of MH_DYLIB).
    let mut bad = base.clone();
    bad[0..4].copy_from_slice(&0xfeed_faceu32.to_le_bytes());
    assert!(
        super::validate_export_trie(&bad, emitted.image(), &shared_exports, text_offset, 0)
            .is_err()
    );
    let mut bad = base.clone();
    bad[12..16].copy_from_slice(&2u32.to_le_bytes());
    assert!(
        super::validate_export_trie(&bad, emitted.image(), &shared_exports, text_offset, 0)
            .is_err()
    );

    // Negative twin: empty code signature size (sig_size = 0).
    let mut bad = base.clone();
    bad[sig_at + 12..sig_at + 16].copy_from_slice(&0u32.to_le_bytes());
    assert!(
        super::validate_export_trie(&bad, emitted.image(), &shared_exports, text_offset, 0)
            .is_err()
    );

    // Negative twin: __LINKEDIT filesize shrunk so code signature falls outside __LINKEDIT.
    let mut bad = base.clone();
    bad[linkedit_at + 48..linkedit_at + 56].copy_from_slice(&8u64.to_le_bytes());
    assert!(
        super::validate_export_trie(&bad, emitted.image(), &shared_exports, text_offset, 0)
            .is_err()
    );
}
