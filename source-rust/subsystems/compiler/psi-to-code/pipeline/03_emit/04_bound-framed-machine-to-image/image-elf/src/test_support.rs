// Shared ELF64 test fixtures, versioned-import image builders, and interpreter plans used across `image-elf` unit tests.

use crate::image_elf::imports::{ElfImportRequest, canonical_referenced_imports};
use image::FinalImage;
use target::{NormalizedElfInterpreterPlan, TargetProfile, normalize_elf_interpreter_plan};

pub(crate) fn interpreter(target: TargetProfile) -> NormalizedElfInterpreterPlan {
    let interpreter_path = match target {
        TargetProfile::LinuxX64 => b"/lib64/ld-linux-x86-64.so.2".as_slice(),
        TargetProfile::LinuxArm64 => b"/lib/ld-linux-aarch64.so.1".as_slice(),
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
    };
    normalize_elf_interpreter_plan(interpreter_path.to_vec(), target).unwrap()
}

pub(crate) fn import_image(
    target: TargetProfile,
    bss_alignment: usize,
    symbol_capacity: usize,
) -> FinalImage {
    FinalImage::with_capacity(
        target.native_target(),
        image::FinalImageMemory {
            text: vec![0; 32],
            data: vec![0x5a; 13],
            bss_size: 23,
            bss_alignment,
        },
        arena::Handle::invalid(),
        symbol_capacity,
        1,
        1,
    )
}

pub(crate) fn text_entry(image: &mut FinalImage, offset: usize) {
    use image::{FinalImageSection, FinalImageSymbol};
    use native_object::SymbolKind;

    let entry = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_start".to_owned(),
        section: FinalImageSection::Text,
        offset,
        size: 4,
        kind: SymbolKind::Function,
    });
    image.symbol_table.entry_symbol = entry;
}

pub(crate) fn relocation_image(target: target::NativeTarget, text_size: usize) -> FinalImage {
    FinalImage::with_capacity(
        target,
        image::FinalImageMemory {
            text: vec![0; text_size],
            ..image::FinalImageMemory::default()
        },
        arena::Handle::invalid(),
        1,
        1,
        2,
    )
}

pub(crate) fn import_with_text_relocations(
    image: &mut FinalImage,
    name: &str,
    import: image::FinalImageImportPlan,
    offsets: &[usize],
) -> image::FinalImageSymbolHandle {
    use image::{FinalImageImport, FinalImageRelocation, FinalImageSection, FinalImageSymbol};
    use native_object::{RelocationKind, SymbolKind};

    let imported = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: name.into(),
        section: FinalImageSection::None,
        offset: 0,
        size: 0,
        kind: SymbolKind::Import,
    });
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: imported,
        import,
    });
    image::test_support::install_imports(image);
    for &offset in offsets {
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset,
                byte_width: 4,
                symbol_handle: imported,
                addend: 0,
                kind: RelocationKind::X86_64Relative32,
            });
    }
    imported
}

#[derive(Clone, Copy)]
pub(crate) struct ImportFixture {
    pub(crate) object: &'static [u8],
    pub(crate) symbol: &'static [u8],
    pub(crate) version: &'static [u8],
    pub(crate) instruction_offsets: &'static [usize],
}

pub(crate) const IMPORTS: [ImportFixture; 3] = [
    ImportFixture {
        object: b"liba\xff.so",
        symbol: b"alpha\xfe",
        version: b"V1\xfd",
        instruction_offsets: &[0, 44],
    },
    ImportFixture {
        object: b"liba\xff.so",
        symbol: b"beta",
        version: b"V2",
        instruction_offsets: &[16],
    },
    ImportFixture {
        object: b"libb.so",
        symbol: b"gamma",
        version: b"V1\xfd",
        instruction_offsets: &[28],
    },
];

pub(crate) const UTF8_IMPORTS: [ImportFixture; 3] = [
    ImportFixture {
        object: b"liba.so.1",
        symbol: b"alpha",
        version: b"V1",
        instruction_offsets: &[0, 44],
    },
    ImportFixture {
        object: b"liba.so.1",
        symbol: b"beta",
        version: b"V2",
        instruction_offsets: &[16],
    },
    ImportFixture {
        object: b"libb.so.2",
        symbol: b"gamma",
        version: b"V1",
        instruction_offsets: &[28],
    },
];

pub(crate) fn dynamic_import_inputs(
    target: TargetProfile,
    imports: &[ImportFixture],
    symbol_prefix: &'static str,
    locator_expect: &'static str,
    interpreter_expect: &'static str,
) -> (
    FinalImage,
    NormalizedElfInterpreterPlan,
    Vec<ElfImportRequest>,
) {
    use arena::Handle;
    use image::FinalImageMemory;

    let relocation_count = imports
        .iter()
        .map(|fixture| fixture.instruction_offsets.len())
        .sum();
    let mut image = FinalImage::with_capacity(
        target.native_target(),
        FinalImageMemory {
            text: vec![0; 64],
            ..FinalImageMemory::default()
        },
        Handle::invalid(),
        imports.len(),
        imports.len(),
        relocation_count,
    );
    for (index, fixture) in imports.iter().enumerate() {
        let symbol_handle = versioned_import(
            &mut image,
            &format!("{symbol_prefix}{index}"),
            fixture.object,
            fixture.symbol,
            fixture.version,
            target,
            locator_expect,
        );
        insert_text_call_relocations(
            &mut image,
            target,
            fixture
                .instruction_offsets
                .iter()
                .map(|offset| (*offset, symbol_handle)),
        );
    }
    let interpreter =
        normalize_elf_interpreter_plan(import_fixture_interpreter_path(target).to_vec(), target)
            .expect(interpreter_expect);
    let requests = canonical_referenced_imports(&image).expect("valid dynamic-link inputs");
    (image, interpreter, requests)
}

pub(crate) fn insert_text_call_relocations(
    image: &mut image::FinalImage,
    target: TargetProfile,
    sites: impl IntoIterator<Item = (usize, image::FinalImageSymbolHandle)>,
) {
    use image::{FinalImageRelocation, FinalImageSection};
    use native_object::RelocationKind;
    for (instruction_offset, symbol_handle) in sites {
        let (relocation_offset, kind) = match target {
            TargetProfile::LinuxX64 => {
                image.memory.text[instruction_offset] = 0xe8;
                (instruction_offset + 1, RelocationKind::X86_64Relative32)
            }
            TargetProfile::LinuxArm64 => {
                image.memory.text[instruction_offset..instruction_offset + 4]
                    .copy_from_slice(&[0, 0, 0, 0x94]);
                (instruction_offset, RelocationKind::Aarch64Branch26)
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
        };
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: relocation_offset,
                byte_width: 4,
                symbol_handle,
                addend: 0,
                kind,
            });
    }
}

pub(crate) fn versioned_import(
    image: &mut FinalImage,
    name: &str,
    object: &[u8],
    symbol: &[u8],
    version: &[u8],
    target: TargetProfile,
    locator_expect: &str,
) -> image::FinalImageSymbolHandle {
    use image::{FinalImageImport, FinalImageImportPlan, FinalImageSection, FinalImageSymbol};
    use native_object::SymbolKind;
    use target::{ForeignLocatorCandidate, normalize_foreign_locator};
    let imported = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: name.into(),
        section: FinalImageSection::None,
        offset: 0,
        size: 0,
        kind: SymbolKind::Import,
    });
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: imported,
        import: FinalImageImportPlan::Normalized(
            normalize_foreign_locator(
                ForeignLocatorCandidate::ElfVersioned {
                    object: object.to_vec(),
                    symbol: symbol.to_vec(),
                    version: version.to_vec(),
                },
                target,
            )
            .expect(locator_expect)
            .into(),
        ),
    });
    image::test_support::install_imports(image);
    imported
}

pub(crate) fn import_fixture_interpreter_path(target: TargetProfile) -> &'static [u8] {
    match target {
        TargetProfile::LinuxX64 => b"/lib64/ld-linux-\xfc-x86-64.so.2",
        TargetProfile::LinuxArm64 => b"/lib/ld-linux-\xfb-aarch64.so.1",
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
        | TargetProfile::LinuxRiscv64 => unreachable!("import fixture uses a Linux target"),
    }
}
