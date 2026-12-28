// We emit separately loadable `ET_DYN` ELF64 shared objects for two callers:
// Omega shared components (`emit_elf_shared_component`, keyed by 32-byte slot
// commitments) and foreign shared libraries (`emit_elf_foreign_shared_library`,
// carrying an explicit `DT_SONAME` and optional data exports). Both entry points
// preserve custody of the original `FinalImage` and export roster on success and
// rejection alike, delegating layout, PIC procedure stubs, and `R_*_RELATIVE`
// data relocation encoding to `contents`.

// Scope boundary: this module owns only `ET_DYN` container wrapping and custody
// carriers; executable `ET_EXEC` linking lives in `static_executable` and
// `dynamic_executable`, and dynamic import table construction is shared via
// `dynamic_tables`.

mod contents;

use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageSymbolHandle, SharedLibraryExport};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfComponentExport {
    pub symbol: FinalImageSymbolHandle, // Must resolve to a complete non-empty `Text` function in `FinalImage`.
    pub name: Vec<u8>, // Non-empty, NUL-free `.dynsym` export name; must be unique across exports.
    pub slot_commitment: [u8; 32], // Must be non-zero and unique across exports.
}

#[derive(Debug)]
pub struct ElfSharedComponentImage {
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
    contents: image::ImageBytes,
    text: std::ops::Range<usize>,
}

impl ElfSharedComponentImage {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn exports(&self) -> &[ElfComponentExport] {
        &self.exports
    }
    pub fn final_text_bytes(&self) -> &[u8] {
        &self.contents[self.text.clone()]
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

#[derive(Debug)]
pub struct ElfSharedComponentEmissionError {
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    ElfSharedComponentEmissionError;
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
);

pub fn emit_elf_shared_component(
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
) -> Result<ElfSharedComponentImage, Box<ElfSharedComponentEmissionError>> {
    match contents::emit(&image, &exports) {
        Ok((contents, text)) => Ok(ElfSharedComponentImage {
            image,
            exports,
            contents,
            text,
        }),
        Err(diagnostic) => Err(Box::new(ElfSharedComponentEmissionError {
            image,
            exports,
            diagnostic,
        })),
    }
}

#[derive(Debug)]
pub struct ElfForeignSharedLibraryImage {
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    contents: image::ImageBytes,
    text: std::ops::Range<usize>,
}

impl ElfForeignSharedLibraryImage {
    pub fn into_output(self) -> image::SharedLibraryOutput {
        let bytes = self.contents;
        image::SharedLibraryOutput {
            image: self.image,
            final_text_bytes: bytes.slice(self.text),
            bytes,
        }
    }

    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn library_name(&self) -> &[u8] {
        &self.library_name
    }
    pub fn exports(&self) -> &[SharedLibraryExport] {
        &self.exports
    }
    pub fn final_text_bytes(&self) -> &[u8] {
        &self.contents[self.text.clone()]
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

#[derive(Debug)]
pub struct ElfForeignSharedLibraryEmissionError {
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    ElfForeignSharedLibraryEmissionError;
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
);

pub fn emit_elf_foreign_shared_library(
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
) -> Result<ElfForeignSharedLibraryImage, Box<ElfForeignSharedLibraryEmissionError>> {
    match contents::emit_foreign(&image, &library_name, &exports) {
        Ok((contents, text)) => Ok(ElfForeignSharedLibraryImage {
            image,
            library_name,
            exports,
            contents,
            text,
        }),
        Err(diagnostic) => Err(Box::new(ElfForeignSharedLibraryEmissionError {
            image,
            library_name,
            exports,
            diagnostic,
        })),
    }
}

#[cfg(test)]
mod tests {
    use super::emit_elf_foreign_shared_library;
    use arena::Handle;
    use image::{
        FinalImage, FinalImageMemory, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
        SharedLibraryExport,
    };
    use native_object::{RelocationKind, SymbolKind};

    fn plugin_descriptor_image(
        target: target::NativeTarget,
    ) -> (
        FinalImage,
        image::FinalImageSymbolHandle,
        image::FinalImageSymbolHandle,
        image::FinalImageSymbolHandle,
    ) {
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
                unreachable!("ELF tests cover only x86-64 and AArch64")
            }
        };
        let mut data = vec![0u8; 32];
        data[8..16].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());

        let mut image = FinalImage::with_capacity(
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
        let callback_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "callback_fn".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: callback_size,
            kind: SymbolKind::Function,
        });
        let get_factory_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "get_factory".into(),
            section: FinalImageSection::Text,
            offset: get_factory_offset,
            size: get_factory_size,
            kind: SymbolKind::Function,
        });
        let vtable_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "vtable".into(),
            section: FinalImageSection::Data,
            offset: 0,
            size: 16,
            kind: SymbolKind::Object,
        });
        let factory_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "factory_table".into(),
            section: FinalImageSection::Data,
            offset: 16,
            size: 16,
            kind: SymbolKind::Object,
        });
        image.symbol_table.entry_symbol = get_factory_sym;

        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0,
                symbol_handle: callback_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 16,
                symbol_handle: vtable_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        image
            .relocation_table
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
                image
                    .relocation_table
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
                image
                    .relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 8,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::Aarch64Page21,
                        addend: 0,
                        byte_width: 4,
                    });
                image
                    .relocation_table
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
                unreachable!("ELF tests cover only x86-64 and AArch64")
            }
        }
        (image, callback_sym, get_factory_sym, factory_sym)
    }

    #[test]
    fn foreign_shared_library_emits_data_exports_and_relative_relocations() {
        for (target, expected_rel_type) in [
            (target::NativeTarget::linux_x64(), 8u64),
            (target::NativeTarget::linux_arm64(), 1027u64),
        ] {
            let (image, _cb, get_factory_sym, factory_sym) = plugin_descriptor_image(target);
            let emitted = emit_elf_foreign_shared_library(
                image,
                b"libplugin.so".to_vec(),
                vec![
                    SharedLibraryExport {
                        symbol: get_factory_sym,
                        name: b"get_factory".to_vec(),
                        ordinal: None,
                    },
                    SharedLibraryExport {
                        symbol: factory_sym,
                        name: b"factory_table".to_vec(),
                        ordinal: None,
                    },
                ],
            )
            .expect("foreign ELF shared library emits");
            let bytes = emitted.contents();
            assert_eq!(&bytes[0..4], b"\x7fELF");
            let expected_page = crate::image_elf::constants::elf_page_size(target.architecture);
            for index in 0..3 {
                let ph = 64 + index * 56;
                let p_type = u32::from_le_bytes(bytes[ph..ph + 4].try_into().unwrap());
                let p_align = u64::from_le_bytes(bytes[ph + 48..ph + 56].try_into().unwrap());
                assert_eq!(p_type, 1);
                assert_eq!(p_align, expected_page);
            }
            assert!(
                bytes
                    .windows(b"libplugin.so\0".len())
                    .any(|byte_window| byte_window == b"libplugin.so\0")
            );
            assert!(
                bytes
                    .windows(b"factory_table\0".len())
                    .any(|byte_window| byte_window == b"factory_table\0")
            );
            assert!(
                bytes
                    .windows(b"get_factory\0".len())
                    .any(|byte_window| byte_window == b"get_factory\0")
            );
            assert!(
                bytes
                    .windows(b".rela.dyn\0".len())
                    .any(|byte_window| byte_window == b".rela.dyn\0")
            );

            // Read .rela.dyn section header (index 12) and verify all 3 R_*_RELATIVE entries.
            let shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
            let rela_dyn_sh = shoff + 12 * 64;
            let rela_off = u64::from_le_bytes(
                bytes[rela_dyn_sh + 24..rela_dyn_sh + 32]
                    .try_into()
                    .unwrap(),
            ) as usize;
            let rela_size = u64::from_le_bytes(
                bytes[rela_dyn_sh + 32..rela_dyn_sh + 40]
                    .try_into()
                    .unwrap(),
            ) as usize;
            assert_eq!(rela_size, 3 * 24);
            for relocation_index in 0..3 {
                let entry = rela_off + relocation_index * 24;
                let r_info = u64::from_le_bytes(bytes[entry + 8..entry + 16].try_into().unwrap());
                assert_eq!(r_info, expected_rel_type);
            }
        }
    }

    #[test]
    fn foreign_shared_library_rejects_text_absolute64_and_bss_exports() {
        let mut image = FinalImage::with_capacity(
            target::NativeTarget::linux_x64(),
            FinalImageMemory {
                text: vec![0x90; 8],
                bss_size: 16,
                bss_alignment: 8,
                ..Default::default()
            },
            Handle::invalid(),
            2,
            0,
            1,
        );
        let fn_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "f".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 8,
            kind: SymbolKind::Function,
        });
        let bss_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "g".into(),
            section: FinalImageSection::Bss,
            offset: 0,
            size: 16,
            kind: SymbolKind::Object,
        });
        assert!(
            emit_elf_foreign_shared_library(
                image.clone(),
                b"libbad.so".to_vec(),
                vec![SharedLibraryExport {
                    symbol: bss_sym,
                    name: b"g".to_vec(),
                    ordinal: None,
                }],
            )
            .is_err()
        );
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: 0,
                symbol_handle: fn_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        assert!(
            emit_elf_foreign_shared_library(
                image,
                b"libbad.so".to_vec(),
                vec![SharedLibraryExport {
                    symbol: fn_sym,
                    name: b"f".to_vec(),
                    ordinal: None,
                }],
            )
            .is_err()
        );
    }

    #[test]
    fn foreign_shared_library_rejects_unaligned_and_duplicate_data_relatives() {
        let target = target::NativeTarget::linux_x64();
        let make_base = || {
            let mut image = FinalImage::with_capacity(
                target,
                FinalImageMemory {
                    text: vec![0xc3; 8],
                    data: vec![0; 16],
                    ..Default::default()
                },
                Handle::invalid(),
                1,
                0,
                2,
            );
            let fn_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: "f".into(),
                section: FinalImageSection::Text,
                offset: 0,
                size: 8,
                kind: SymbolKind::Function,
            });
            image.symbol_table.entry_symbol = fn_sym;
            (image, fn_sym)
        };

        // Positive twin: aligned non-overlapping slots at 8 and 0 (out of order) emit cleanly.
        let (mut valid, fn_sym) = make_base();
        for offset in [8usize, 0usize] {
            valid
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Data,
                    offset,
                    symbol_handle: fn_sym,
                    kind: RelocationKind::Absolute64,
                    addend: 0,
                    byte_width: 8,
                });
        }
        assert!(
            emit_elf_foreign_shared_library(
                valid,
                b"libgood.so".to_vec(),
                vec![SharedLibraryExport {
                    symbol: fn_sym,
                    name: b"f".to_vec(),
                    ordinal: None,
                }],
            )
            .is_ok()
        );

        // Negative 1: unaligned data offset 4 must be rejected.
        let (mut unaligned, fn_sym) = make_base();
        unaligned
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 4,
                symbol_handle: fn_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        assert!(
            emit_elf_foreign_shared_library(
                unaligned,
                b"libbad.so".to_vec(),
                vec![SharedLibraryExport {
                    symbol: fn_sym,
                    name: b"f".to_vec(),
                    ordinal: None,
                }],
            )
            .is_err()
        );

        // Negative 2: duplicate data offset 0 must be rejected.
        let (mut dup, fn_sym) = make_base();
        for _ in 0..2 {
            dup.relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Data,
                    offset: 0,
                    symbol_handle: fn_sym,
                    kind: RelocationKind::Absolute64,
                    addend: 0,
                    byte_width: 8,
                });
        }
        assert!(
            emit_elf_foreign_shared_library(
                dup,
                b"libbad.so".to_vec(),
                vec![SharedLibraryExport {
                    symbol: fn_sym,
                    name: b"f".to_vec(),
                    ordinal: None,
                }],
            )
            .is_err()
        );
    }
}
