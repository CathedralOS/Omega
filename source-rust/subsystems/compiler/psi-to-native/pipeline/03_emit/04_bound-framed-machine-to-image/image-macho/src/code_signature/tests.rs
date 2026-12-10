use super::{
    EMPTY_REQUIREMENTS_SHA256, code_signature_size, macho_ad_hoc_code_signature_for_container,
    requirements_blob,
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
