// Unit tests for `final_image_validation`'s x86-64 `rel32` and AArch64
// `ADRP`+`ADD` target address decoders.

use super::{decode_aarch64_page_target, decode_x86_relative_target};
use image::{
    EmittedImageOutput, FinalExecutableTextDigest, FinalImageLayout, PlacedDataRegionInventory,
    PlacedExecutableRegionInventory, PlacedExecutableRegionInventoryDigest,
};

fn emitted_output(final_text_bytes: Vec<u8>, text_address: u64) -> EmittedImageOutput {
    EmittedImageOutput {
        bytes: Default::default(),
        final_image_layout: FinalImageLayout {
            text_address,
            data_address: 0,
            bss_address: 0,
        },
        final_text_bytes: final_text_bytes.into(),
        final_data_bytes: Default::default(),
        final_import_data_bytes: Vec::new(),
        callback_placement_identity_report_fingerprint: 0,
        file_name: String::new(),
        format: String::new(),
        text_bytes: 0,
        data_bytes: 0,
        bss_bytes: 0,
        symbols: 0,
        relocations: 0,
        final_image_symbols: 0,
        final_image_imports: 0,
        final_image_relocations: 0,
        executable_regions: PlacedExecutableRegionInventory {
            text_address,
            text_byte_count: 0,
            text_digest: FinalExecutableTextDigest::from_digest([0x11; 32]),
            text_report_fingerprint: 0,
            inventory_digest: PlacedExecutableRegionInventoryDigest::from_digest([0x22; 32]),
            inventory_report_fingerprint: 0,
            regions: Vec::new(),
            unclassified_gaps: Vec::new(),
        },
        data_regions: PlacedDataRegionInventory::empty(),
        import_data_regions: PlacedDataRegionInventory::empty(),
    }
}

#[test]
fn x86_relative_target_resolves_forward_displacement() {
    let mut text = vec![0u8; 16];
    text[4..4 + 4].copy_from_slice(&0x40i32.to_le_bytes());
    let output = emitted_output(text, 0x1000);

    assert_eq!(decode_x86_relative_target(&output, 4).unwrap(), 0x1048);
}

#[test]
fn x86_relative_target_resolves_backward_displacement() {
    let mut text = vec![0u8; 16];
    text[4..8].copy_from_slice(&(-8i32).to_le_bytes());
    let output = emitted_output(text, 0x1000);

    assert_eq!(decode_x86_relative_target(&output, 4).unwrap(), 0x1000);
}

#[test]
fn x86_relative_target_rejects_truncated_fields() {
    let output = emitted_output(vec![0u8; 6], 0x1000);

    assert!(decode_x86_relative_target(&output, 4).is_err());
    assert!(decode_x86_relative_target(&output, 16).is_err());
}

#[test]
fn x86_relative_target_rejects_address_overflow() {
    let mut text = vec![0u8; 8];
    text[0..4].copy_from_slice(&i32::MAX.to_le_bytes());
    let output = emitted_output(text, u64::MAX - 3);

    assert!(decode_x86_relative_target(&output, 0).is_err());
}

fn adrp_word(page_delta: i64) -> u32 {
    let value = page_delta as u32 & 0x1f_ffff;
    ((value >> 2) << 5) | ((value & 0b11) << 29)
}

fn add_imm_word(page_offset: u32) -> u32 {
    page_offset << 10
}

#[test]
fn aarch64_page_target_resolves_forward_page_and_offset() {
    let mut text = vec![0u8; 0x20];
    text[0x10..0x10 + 4].copy_from_slice(&adrp_word(3).to_le_bytes());
    text[0x14..0x14 + 4].copy_from_slice(&add_imm_word(0x234).to_le_bytes());
    let output = emitted_output(text, 0x4000);

    assert_eq!(
        decode_aarch64_page_target(&output, 0x10, 0x14).unwrap(),
        0x7234
    );
}

#[test]
fn aarch64_page_target_sign_extends_negative_page_delta() {
    let mut text = vec![0u8; 0x20];
    text[0x10..0x14].copy_from_slice(&adrp_word(-2).to_le_bytes());
    text[0x14..0x14 + 4].copy_from_slice(&add_imm_word(0x10).to_le_bytes());
    let output = emitted_output(text, 0x4000);

    assert_eq!(
        decode_aarch64_page_target(&output, 0x10, 0x14).unwrap(),
        0x2010
    );
}

#[test]
fn aarch64_page_target_uses_the_instruction_page_base() {
    let mut text = vec![0u8; 0x20];
    text[0x14..0x14 + 4].copy_from_slice(&adrp_word(0).to_le_bytes());
    text[0x18..0x18 + 4].copy_from_slice(&add_imm_word(0x8).to_le_bytes());
    let output = emitted_output(text, 0x4000);

    assert_eq!(
        decode_aarch64_page_target(&output, 0x14, 0x18).unwrap(),
        0x4008
    );
}

#[test]
fn aarch64_page_target_rejects_truncated_fields() {
    let output = emitted_output(vec![0u8; 0x14], 0x4000);

    assert!(decode_aarch64_page_target(&output, 0x10, 0x14).is_err());
    assert!(decode_aarch64_page_target(&output, 0x10, 0x20).is_err());
}
