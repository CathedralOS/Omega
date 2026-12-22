// Unit tests pinning `ProductTarget` persisted wire codes and canonical names.

use super::ProductTarget;

#[test]
fn saved_product_target_codes_keep_their_published_meanings() {
    for (code, name) in [
        (0, "linux_arm64"),
        (1, "linux_x86_64"),
        (2, "macos_arm64"),
        (3, "macos_x86_64"),
        (4, "windows_x86_64"),
        (5, "uefi_x86_64"),
        (6, "cross_platform_cli"),
        (7, "local_unchecked"),
        (8, "alpha_bootstrap"),
        (9, "windows_arm64"),
        (10, "interpreter"),
        (11, "wasm32_wasi"),
        (12, "wasm32_freestanding"),
        (13, "wasm32_wasi_p2"),
        (14, "wasm64_wasi"),
        (15, "wasm64_freestanding"),
        (16, "linux_riscv64"),
        (17, "ios_arm64"),
        (18, "ios_arm64_simulator"),
    ] {
        let target = ProductTarget::from_code(code).unwrap();
        assert_eq!(target.canonical_name(), name);
        assert_eq!(ProductTarget::from_canonical_name(name), Some(target));
        assert_eq!(target.code(), code);
    }
    assert_eq!(ProductTarget::from_code(u64::MAX), None);
}
