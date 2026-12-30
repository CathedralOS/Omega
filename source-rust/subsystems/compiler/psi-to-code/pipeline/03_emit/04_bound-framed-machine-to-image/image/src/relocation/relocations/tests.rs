// Unit tests for `apply_relocations`, signed addends, AArch64 alignment/wraparound, and u64 overflow.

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
            u64::from_le_bytes(image.memory.data.as_slice().try_into().unwrap()),
            expected
        );
    }
}

#[test]
fn aarch64_relocations_reject_misaligned_and_high_bit_wrapping_targets() {
    let mut text = vec![0u8; 16];
    // Misaligned offsets/addresses must fail closed for all AArch64 instruction relocations.
    assert!(
        super::patch_aarch64_adrp(&mut text, 2, 2, 0x1002, 0x2000, "AArch64").is_err(),
        "misaligned ADRP must be rejected"
    );
    assert!(
        super::patch_aarch64_add_page_offset(&mut text, 2, 2, 0x2004, "AArch64").is_err(),
        "misaligned ADD page-offset must be rejected"
    );
    assert!(
        super::patch_aarch64_branch26(&mut text, 1, 1, 0x1001, 0x1005, "AArch64").is_err(),
        "misaligned Branch26 must be rejected even when target-instruction delta is divisible by 4"
    );
    assert!(
        super::validate_relative_relocation_target(
            RelocationKind::Aarch64Branch26,
            &text,
            2,
            0x1000,
            0x1002
        )
        .is_err(),
        "validate_relative_relocation_target must reject misaligned AArch64 branch offset"
    );

    // High-bit addresses whose i64 subtraction would wrap into range must be rejected.
    assert!(
        super::patch_aarch64_adrp(&mut text, 0, 0, 0x0, 0xffff_ffff_ffff_f000, "AArch64").is_err(),
        "ADRP delta exceeding 2^63 must not wrap into range"
    );
    assert!(
        super::patch_aarch64_branch26(&mut text, 0, 0, 0x0, 0xffff_ffff_ffff_fffc, "AArch64")
            .is_err(),
        "Branch26 delta exceeding 2^63 must not wrap into range"
    );

    // Sliding window must still reject misaligned AArch64 sites after reloading at site.offset.
    let mut backing = vec![0u8; 32];
    let mut window = [0u8; 16];
    let misaligned_pageoff = [crate::RelocationPatchSite {
        kind: RelocationKind::Aarch64PageOffset12,
        offset: 1,
        target_address: 0x404123,
    }];
    assert!(
        crate::patch_relocations_sliding_window_slice(
            &mut backing,
            &mut window,
            0x40_1000,
            target::Architecture::Aarch64,
            &misaligned_pageoff,
        )
        .is_err(),
        "sliding window must check true section offset for Aarch64PageOffset12"
    );
}

#[test]
fn apply_relocations_and_symbol_address_reject_u64_overflow() {
    let mut image = FinalImage::with_capacity(
        NativeTarget::linux_x64(),
        FinalImageMemory {
            text: vec![0; 16],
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
        offset: 8,
        size: 1,
        kind: SymbolKind::Function,
    });
    let overflow_layout = FinalImageLayout {
        text_address: u64::MAX - 4,
        data_address: 0x2000,
        bss_address: 0x3000,
    };
    assert_eq!(
        crate::final_image_symbol_address(&image, symbol, &overflow_layout),
        None,
        "symbol address addition overflow must return None"
    );

    // Relative32 origin overflow with a valid target in data section.
    let data_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "target".into(),
        section: FinalImageSection::Data,
        offset: 0,
        size: 1,
        kind: SymbolKind::Function,
    });
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            offset: 4,
            byte_width: 4,
            symbol_handle: data_sym,
            addend: 0,
            kind: RelocationKind::X86_64Relative32,
        });
    assert!(
        apply_relocations(&mut image, &overflow_layout, "overflow image").is_err(),
        "x86_64 relative32 origin overflow must fail closed"
    );
}
