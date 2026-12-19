// Unit tests for PE `.reloc` base-relocation page block encoding.

use super::build_base_relocations;
use arena::Handle;
use image::{FinalImage, FinalImageMemory, FinalImageRelocation, FinalImageSection};
use native_object::RelocationKind;

fn image_with_data(target: target::NativeTarget, data_len: usize) -> FinalImage {
    FinalImage::with_capacity(
        target,
        FinalImageMemory {
            data: vec![0; data_len],
            ..Default::default()
        },
        Handle::invalid(),
        0,
        0,
        2,
    )
}

#[test]
fn data_absolute_relocation_uses_data_rva() {
    for target in [
        target::NativeTarget::windows_x64(),
        target::NativeTarget::windows_arm64(),
    ] {
        let mut image = image_with_data(target, 0x30);
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0x28,
                byte_width: 8,
                symbol_handle: Handle::invalid(),
                addend: 0,
                kind: RelocationKind::Absolute64,
            });

        let relocations =
            build_base_relocations(&image, 0x1000, 0x3000).expect("valid base relocation");

        assert_eq!(&relocations.bytes[0..4], &0x3000_u32.to_le_bytes());
        assert_eq!(
            &relocations.bytes[8..10],
            &(0xa000_u16 | 0x28).to_le_bytes()
        );
    }
}

#[test]
fn rejects_duplicate_and_overlapping_base_relocations() {
    for (first, second) in [(0x10usize, 0x10usize), (0x10usize, 0x14usize)] {
        let mut image = image_with_data(target::NativeTarget::windows_x64(), 0x40);
        for offset in [first, second] {
            image
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Data,
                    offset,
                    byte_width: 8,
                    symbol_handle: Handle::invalid(),
                    addend: 0,
                    kind: RelocationKind::Absolute64,
                });
        }
        let diagnostic = build_base_relocations(&image, 0x1000, 0x3000)
            .expect_err("duplicate or overlapping base relocations must reject");
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Native(
                diagnostics::NativeRefusalKind::PeImageEmissionFailed
            ))
        );
        assert!(diagnostic.message.contains("duplicate or overlapping"));
    }
}

#[test]
fn rejects_out_of_bounds_rva_overflow_and_invalid_section_base_relocations() {
    let mut out_of_bounds = image_with_data(target::NativeTarget::windows_x64(), 0x10);
    out_of_bounds
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset: 0x0c,
            byte_width: 8,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    assert!(
        build_base_relocations(&out_of_bounds, 0x1000, 0x3000)
            .expect_err("out-of-bounds base relocation must reject")
            .message
            .contains("exceeds section length")
    );

    let mut overflow = image_with_data(target::NativeTarget::windows_x64(), 0x20);
    overflow
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset: 0x10,
            byte_width: 8,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    assert!(
        build_base_relocations(&overflow, 0x1000, u32::MAX - 0x14)
            .expect_err("32-bit RVA overflow must reject")
            .message
            .contains("32-bit PE address space")
    );

    let mut bss_reloc = image_with_data(target::NativeTarget::windows_x64(), 0x20);
    bss_reloc
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Bss,
            offset: 0,
            byte_width: 8,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    assert!(
        build_base_relocations(&bss_reloc, 0x1000, 0x3000)
            .expect_err("BSS base relocation must reject")
            .message
            .contains("unsupported section")
    );

    let mut bad_width = image_with_data(target::NativeTarget::windows_x64(), 0x20);
    bad_width
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset: 0,
            byte_width: 4,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
    assert!(
        build_base_relocations(&bad_width, 0x1000, 0x3000)
            .expect_err("non-8-byte Absolute64 relocation must reject")
            .message
            .contains("expected 8")
    );
}
