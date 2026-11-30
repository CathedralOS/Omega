use super::apply_relocations;
use crate::{
    FinalImage, FinalImageLayout, FinalImageMemory, FinalImageRelocation, FinalImageSection,
    FinalImageSymbol,
};
use arena::Handle;
use native_object::{RelocationKind, SymbolKind};
use target::NativeTarget;

#[test]
fn absolute_relocation_applies_signed_addend_per_target() {
    for (native_target, symbol_offset, addend, expected) in [
        (NativeTarget::linux_arm64(), 8, -4, 0x1004u64),
        (NativeTarget::linux_x64(), 4, 7, 0x100b),
    ] {
        let mut image = FinalImage::with_capacity(
            native_target,
            FinalImageMemory {
                text: vec![0; 8],
                data: vec![0; 8],
                ..Default::default()
            },
            Handle::invalid(),
            1,
            0,
            1,
        );
        let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "entry".into(),
            section: FinalImageSection::Text,
            offset: symbol_offset,
            size: 1,
            kind: SymbolKind::Function,
        });
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0,
                byte_width: 8,
                symbol_handle: symbol,
                addend,
                kind: RelocationKind::Absolute64,
            });

        apply_relocations(
            &mut image,
            &FinalImageLayout {
                text_address: 0x1000,
                data_address: 0x2000,
                bss_address: 0x3000,
            },
            "test image",
        )
        .expect("data relocation should apply");

        assert_eq!(
            u64::from_le_bytes(image.memory.data.try_into().unwrap()),
            expected
        );
    }
}
