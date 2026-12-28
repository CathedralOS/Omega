// Shared test helpers for Mach-O binary inspection and `FinalImage` fixtures in `image-macho`.

use arena::Handle;
use image::{
    FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageMemory, FinalImageRelocation,
    FinalImageSection, FinalImageSymbol, FinalImageSymbolHandle,
};
use native_object::{RelocationKind, SymbolKind};
use target::{ForeignLocatorCandidate, TargetProfile, normalize_foreign_locator};

pub(crate) fn image(target: target::NativeTarget, memory: FinalImageMemory) -> FinalImage {
    FinalImage::with_capacity(target, memory, Handle::invalid(), 0, 0, 0)
}

pub(crate) fn relocation_mut(
    image: &mut FinalImage,
    handle: Handle<FinalImageRelocation>,
) -> &mut FinalImageRelocation {
    image.relocation_table.relocations.get_mut(handle)
}

pub(crate) fn word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

pub(crate) fn wide(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

pub(crate) fn commands(bytes: &[u8]) -> Vec<&[u8]> {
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

pub(crate) fn find_command_offset(bytes: &[u8], command_id: u32) -> Option<usize> {
    let mut cursor = 32usize;
    for _ in 0..word(bytes, 16) {
        let size = word(bytes, cursor + 4) as usize;
        if word(bytes, cursor) == command_id {
            return Some(cursor);
        }
        cursor += size;
    }
    None
}

pub(crate) fn segment<'image>(bytes: &'image [u8], name: &[u8; 16]) -> &'image [u8] {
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

pub(crate) fn segment_offset(bytes: &[u8], name: &[u8; 16]) -> usize {
    segment(bytes, name).as_ptr() as usize - bytes.as_ptr() as usize
}

pub(crate) fn dylib_import(
    profile: TargetProfile,
    install_name: &[u8],
    symbol: &[u8],
) -> FinalImageImportPlan {
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: install_name.to_vec(),
            symbol: symbol.to_vec(),
        },
        profile,
    )
    .expect("valid Mach-O dylib locator");
    FinalImageImportPlan::Normalized(locator.into())
}

pub(crate) fn add_symbol(
    image: &mut FinalImage,
    name: &str,
    section: FinalImageSection,
    offset: usize,
    size: usize,
    kind: SymbolKind,
) -> FinalImageSymbolHandle {
    image.symbol_table.symbols.insert(FinalImageSymbol {
        name: name.into(),
        section,
        offset,
        size,
        kind,
    })
}

pub(crate) fn add_relocation(
    image: &mut FinalImage,
    section: FinalImageSection,
    offset: usize,
    byte_width: usize,
    symbol_handle: FinalImageSymbolHandle,
    kind: RelocationKind,
) {
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section,
            offset,
            byte_width,
            symbol_handle,
            addend: 0,
            kind,
        });
}

pub(crate) fn add_dylib_import(
    image: &mut FinalImage,
    profile: TargetProfile,
    diagnostic_name: &str,
    install_name: &[u8],
    bind_symbol: &[u8],
) -> FinalImageSymbolHandle {
    let symbol = add_symbol(
        image,
        diagnostic_name,
        FinalImageSection::None,
        0,
        0,
        SymbolKind::Import,
    );
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: symbol,
        import: dylib_import(profile, install_name, bind_symbol),
    });
    image::test_support::install_imports(image);
    symbol
}
