use super::{
    EMPTY_REQUIREMENTS_SHA256, ZERO_4K_PAGE_SHA256, ZERO_16K_PAGE_SHA256, code_signature_size,
    macho_ad_hoc_code_signature_for_container, requirements_blob, sha256_macho_page,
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
                );
                assert_eq!(
                    blob.len(),
                    code_signature_size(code_limit, identifier, isa),
                    "{identifier} over {code_limit} bytes on {}",
                    isa.format_name(),
                );
            }
        }
    }
}
