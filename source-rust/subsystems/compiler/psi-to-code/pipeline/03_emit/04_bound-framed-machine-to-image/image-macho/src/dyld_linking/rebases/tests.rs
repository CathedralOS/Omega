// Unit tests for Mach-O PIE rebase stream encoding and preferred-pointer verification.

use super::macho_rebase_info_for_segment;
const EXECUTABLE_DATA_SEGMENT: u8 = 2;
use arena::Handle;
use image::{
    FinalImage, FinalImageLayout, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
};

use crate::test_support::relocation_mut;
use native_object::{RelocationKind, SymbolKind};

fn private_function(
    image: &mut FinalImage,
    offset: usize,
    size: usize,
) -> Handle<FinalImageSymbol> {
    image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "private-realization".to_owned(),
        section: FinalImageSection::Text,
        offset,
        size,
        kind: SymbolKind::Function,
    })
}

fn data_pointer_relocation(
    image: &mut FinalImage,
    offset: usize,
    addend: i64,
    symbol: Handle<FinalImageSymbol>,
) -> Handle<FinalImageRelocation> {
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset,
            byte_width: 8,
            symbol_handle: symbol,
            addend,
            kind: RelocationKind::Absolute64,
        })
}

#[test]
fn data_absolute_relocations_become_exact_dyld_pointer_sites() {
    let mut image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            data: vec![0; 0x98],
            ..Default::default()
        },
    );
    let function = private_function(&mut image, 4, 4);
    for offset in [0x90, 0x08] {
        data_pointer_relocation(&mut image, offset, 0, function);
    }

    let mut bytes = Vec::new();
    macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT)
        .expect("valid rebase sites")
        .write_to(&mut bytes);
    assert_eq!(
        bytes,
        vec![0x11, 0x22, 0x08, 0x51, 0x22, 0x90, 0x01, 0x51, 0x00]
    );
}

#[test]
fn rejects_non_data_or_malformed_absolute_relocations() {
    let mut image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 8],
            data: vec![0; 8],
            ..Default::default()
        },
    );
    let function = private_function(&mut image, 0, 8);
    let relocation = image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            offset: 0,
            byte_width: 8,
            symbol_handle: function,
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    assert!(macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT).is_err());

    relocation_mut(&mut image, relocation).section = FinalImageSection::Data;
    relocation_mut(&mut image, relocation).byte_width = 4;
    assert!(macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT).is_err());

    relocation_mut(&mut image, relocation).byte_width = 8;
    relocation_mut(&mut image, relocation).offset = 1;
    assert!(macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT).is_err());
}

#[test]
fn preferred_pointer_replay_rejects_mutated_patched_bytes() {
    let mut image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 8],
            data: vec![0; 8],
            ..Default::default()
        },
    );
    let function = private_function(&mut image, 4, 4);
    data_pointer_relocation(&mut image, 0, 3, function);
    let info = macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT)
        .expect("valid internal pointer");
    let layout = FinalImageLayout {
        text_address: 0x1_0000_1000,
        data_address: 0x1_0000_4000,
        bss_address: 0x1_0000_5000,
    };
    image::apply_relocations(&mut image, &layout, "test Mach-O").expect("preferred pointer patch");
    info.validate_patched_preferred_pointers(&image, &layout)
        .expect("exact patched pointer");

    image.memory.data[0] ^= 1;
    assert!(
        info.validate_patched_preferred_pointers(&image, &layout)
            .is_err()
    );
}

#[test]
fn rejects_unknown_targets_and_duplicate_pointer_sites() {
    let mut image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            data: vec![0; 8],
            ..Default::default()
        },
    );
    let function = private_function(&mut image, 0, 4);
    let first = data_pointer_relocation(&mut image, 0, 0, Handle::invalid());
    assert!(macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT).is_err());

    relocation_mut(&mut image, first).symbol_handle = function;
    data_pointer_relocation(&mut image, 0, 0, function);
    assert!(macho_rebase_info_for_segment(&image, EXECUTABLE_DATA_SEGMENT).is_err());
}
