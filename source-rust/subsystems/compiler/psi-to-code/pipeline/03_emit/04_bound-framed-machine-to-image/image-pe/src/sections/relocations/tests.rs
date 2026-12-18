// Unit tests for PE `.reloc` base-relocation page block encoding.

use super::build_base_relocations;
use arena::Handle;
use image::{FinalImage, FinalImageRelocation, FinalImageSection};
use native_object::RelocationKind;

#[test]
fn data_absolute_relocation_uses_data_rva() {
    for target in [
        target::NativeTarget::windows_x64(),
        target::NativeTarget::windows_arm64(),
    ] {
        let mut image =
            FinalImage::with_capacity(target, Default::default(), Handle::invalid(), 0, 0, 1);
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

        let relocations = build_base_relocations(&image, 0x1000, 0x3000);

        assert_eq!(&relocations.bytes[0..4], &0x3000_u32.to_le_bytes());
        assert_eq!(
            &relocations.bytes[8..10],
            &(0xa000_u16 | 0x28).to_le_bytes()
        );
    }
}
