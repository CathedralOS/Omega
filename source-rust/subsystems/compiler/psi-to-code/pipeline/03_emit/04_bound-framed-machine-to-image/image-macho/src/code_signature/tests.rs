// Unit tests for `code_signature`: verifies precomputed SHA-256 constants,
// emitted blob lengths, malformed Mach-O/SuperBlob rejection, and page hashes.

use super::{
    EMPTY_REQUIREMENTS_SHA256, ZERO_4K_PAGE_SHA256, ZERO_16K_PAGE_SHA256,
    code_signature_identifier, code_signature_size, macho_ad_hoc_code_signature_for_container,
    requirements_blob, sha256_macho_page,
};
use crate::isa::MachoIsa;
use wire::crypto::sha256::Sha256;

#[test]
fn empty_requirements_sha256_matches_live_digest() {
    assert_eq!(
        EMPTY_REQUIREMENTS_SHA256,
        Sha256::digest(requirements_blob())
    );
}

#[test]
fn zero_page_sha256_fast_path_matches_live_digest() {
    let zero_4k = vec![0u8; 4096];
    let zero_16k = vec![0u8; 16384];
    assert_eq!(ZERO_4K_PAGE_SHA256, Sha256::digest(&zero_4k));
    assert_eq!(ZERO_16K_PAGE_SHA256, Sha256::digest(&zero_16k));
    assert_eq!(sha256_macho_page(&zero_4k), ZERO_4K_PAGE_SHA256);
    assert_eq!(sha256_macho_page(&zero_16k), ZERO_16K_PAGE_SHA256);

    // Non-zero bytes at start, middle, and tail must bypass the zero-page constant.
    for size in [4096usize, 16384] {
        for index in [0, size / 2, size - 1] {
            let mut page = vec![0u8; size];
            page[index] = 1;
            assert_eq!(sha256_macho_page(&page), Sha256::digest(&page));
            assert_ne!(
                sha256_macho_page(&page),
                if size == 4096 {
                    ZERO_4K_PAGE_SHA256
                } else {
                    ZERO_16K_PAGE_SHA256
                }
            );
        }
    }

    // Partial trailing all-zero pages hash their exact byte length.
    let partial_zero = vec![0u8; 123];
    assert_eq!(
        sha256_macho_page(&partial_zero),
        Sha256::digest(&partial_zero)
    );
}

#[test]
fn recorded_signature_extent_is_the_emitted_blob_length() {
    for isa in [MachoIsa::Aarch64, MachoIsa::X86_64] {
        let page = usize::try_from(isa.page_size()).expect("Mach-O page size");
        for code_limit in [page, page + 1, 3 * page + 7] {
            for identifier in ["omega-program", "com.omega.window-app"] {
                let code = vec![0u8; code_limit];
                let blob = macho_ad_hoc_code_signature_for_container(
                    &code, code_limit, identifier, isa, true,
                )
                .expect("valid code signature");
                assert_eq!(
                    blob.len(),
                    code_signature_size(code_limit, identifier, isa)
                        .expect("valid code signature size"),
                    "{identifier} over {code_limit} bytes on {}",
                    isa.format_name(),
                );
            }
        }
    }
}

#[test]
fn code_signature_identifier_rejects_malformed_headers_commands_and_superblob() {
    let payload = [0u8; 64];
    let blob = macho_ad_hoc_code_signature_for_container(
        &payload,
        payload.len(),
        "com.omega.parity",
        MachoIsa::X86_64,
        true,
    )
    .expect("valid code signature");
    let signature_offset = 48usize;
    let mut valid = vec![0u8; signature_offset + blob.len()];
    valid[0..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes());
    valid[16..20].copy_from_slice(&1u32.to_le_bytes());
    valid[20..24].copy_from_slice(&16u32.to_le_bytes());
    valid[32..36].copy_from_slice(&0x1du32.to_le_bytes());
    valid[36..40].copy_from_slice(&16u32.to_le_bytes());
    valid[40..44].copy_from_slice(&(signature_offset as u32).to_le_bytes());
    valid[44..48].copy_from_slice(&(blob.len() as u32).to_le_bytes());
    valid[signature_offset..].copy_from_slice(&blob);
    assert_eq!(
        code_signature_identifier(&valid).as_deref(),
        Some("com.omega.parity")
    );

    // 1. Non-Mach-O-64 magic is rejected.
    let mut bad_magic = valid.clone();
    bad_magic[0..4].copy_from_slice(&0xfeed_faceu32.to_le_bytes());
    assert_eq!(code_signature_identifier(&bad_magic), None);

    // 2. Zero-sized load command with a huge command count fails immediately.
    let mut zero_cmd = valid.clone();
    zero_cmd[16..20].copy_from_slice(&u32::MAX.to_le_bytes());
    zero_cmd[32..36].copy_from_slice(&0x1bu32.to_le_bytes());
    zero_cmd[36..40].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(code_signature_identifier(&zero_cmd), None);

    // 3. Truncated LC_CODE_SIGNATURE (size 8 < 16) is rejected instead of reading past its end.
    let mut short_sig_cmd = valid.clone();
    short_sig_cmd[36..40].copy_from_slice(&8u32.to_le_bytes());
    assert_eq!(code_signature_identifier(&short_sig_cmd), None);

    // 4. SuperBlob with zero slot count or non-CodeDirectory slot 0 type is rejected.
    let mut zero_slots = valid.clone();
    zero_slots[signature_offset + 8..signature_offset + 12].copy_from_slice(&0u32.to_be_bytes());
    assert_eq!(code_signature_identifier(&zero_slots), None);

    let mut wrong_slot_type = valid.clone();
    wrong_slot_type[signature_offset + 12..signature_offset + 16]
        .copy_from_slice(&2u32.to_be_bytes());
    assert_eq!(code_signature_identifier(&wrong_slot_type), None);

    // 5. sizeofcmds must match the walked load commands and stay within bytes.
    let mut short_sizeofcmds = valid.clone();
    short_sizeofcmds[20..24].copy_from_slice(&8u32.to_le_bytes());
    assert_eq!(code_signature_identifier(&short_sizeofcmds), None);

    let mut trailing_sizeofcmds = valid.clone();
    trailing_sizeofcmds[20..24].copy_from_slice(&24u32.to_le_bytes());
    assert_eq!(code_signature_identifier(&trailing_sizeofcmds), None);

    // 6. Load command size must be 8-byte aligned on 64-bit Mach-O.
    let mut misaligned_cmd = valid.clone();
    misaligned_cmd[20..24].copy_from_slice(&20u32.to_le_bytes());
    misaligned_cmd[36..40].copy_from_slice(&20u32.to_le_bytes());
    assert_eq!(code_signature_identifier(&misaligned_cmd), None);

    // 7. SuperBlob length exceeding LC_CODE_SIGNATURE size is rejected.
    let mut oversize_superblob = valid.clone();
    let bad_sb_len = (blob.len() as u32) + 4;
    oversize_superblob[signature_offset + 4..signature_offset + 8]
        .copy_from_slice(&bad_sb_len.to_be_bytes());
    assert_eq!(code_signature_identifier(&oversize_superblob), None);

    // 8. CodeDirectory length must enclose the NUL-terminated identifier (no bleed past cd_len).
    let cd_rel = u32::from_be_bytes(blob[16..20].try_into().unwrap()) as usize;
    let id_rel = u32::from_be_bytes(blob[cd_rel + 20..cd_rel + 24].try_into().unwrap()) as usize;
    let mut truncated_cd = valid.clone();
    let short_cd_len = (id_rel + 3) as u32;
    truncated_cd[signature_offset + cd_rel + 4..signature_offset + cd_rel + 8]
        .copy_from_slice(&short_cd_len.to_be_bytes());
    assert_eq!(code_signature_identifier(&truncated_cd), None);
}

#[test]
fn signed_page_slots_match_live_sha256_across_padding_and_partial_pages() {
    for isa in [MachoIsa::X86_64, MachoIsa::Aarch64] {
        let page_size = isa.page_size() as usize;
        let mut code = vec![0; 4 * page_size + 123];
        code[0] = 1;
        code[4 * page_size - 1] = 1;
        let blob =
            macho_ad_hoc_code_signature_for_container(&code, page_size, "omega-padding", isa, true)
                .expect("valid code signature");

        // Read the emitted CodeDirectory instead of assuming the writer's layout.
        let word = |offset: usize| {
            u32::from_be_bytes(blob[offset..offset + 4].try_into().unwrap()) as usize
        };
        let directory = word(16);
        let hashes = directory + word(directory + 16);
        let end = directory + word(directory + 4);
        let expected: Vec<u8> = code.chunks(page_size).flat_map(Sha256::digest).collect();
        assert_eq!(word(directory + 28), 5);
        assert_eq!(&blob[hashes..end], expected);
    }
}

#[test]
fn code_signature_size_rejects_u32_and_usize_overflow() {
    for isa in [MachoIsa::X86_64, MachoIsa::Aarch64] {
        let huge_limit = (u32::MAX as usize).saturating_add(1);
        let err = code_signature_size(huge_limit, "omega-program", isa)
            .expect_err("code limit above u32::MAX must return Diagnostic");
        assert!(err.message.contains("code limit"), "{err:?}");

        let max_err = code_signature_size(usize::MAX, "omega-program", isa)
            .expect_err("usize::MAX code limit must return Diagnostic");
        assert!(max_err.message.contains("overflows"), "{max_err:?}");
    }
}

#[test]
fn page_slots_match_serial_signing_with_partial_tail() {
    for isa in [MachoIsa::X86_64, MachoIsa::Aarch64] {
        let page_size = 1usize << isa.code_signature_page_power();
        let mut code = vec![0; 34 * page_size + 127];
        for (index, page) in code.chunks_mut(page_size).enumerate() {
            page[0] = index as u8;
        }
        let sign = |workers| {
            image::worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    macho_ad_hoc_code_signature_for_container(&code, code.len(), "omega", isa, true)
                        .unwrap()
                })
        };
        assert_eq!(sign(1), sign(16));
    }
}
