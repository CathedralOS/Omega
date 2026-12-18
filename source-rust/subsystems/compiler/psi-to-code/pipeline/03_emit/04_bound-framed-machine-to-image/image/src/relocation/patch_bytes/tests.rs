// Unit tests pinning the out-of-bounds diagnostic produced by `patch_bytes`.

use super::write_u64;

#[test]
fn reports_out_of_bounds_relocation_patches() {
    let mut bytes = [0u8; 4];
    let diagnostic =
        write_u64(&mut bytes, 1, 0x1234, "test").expect_err("patch exceeds section length");

    assert_eq!(
        diagnostic.message,
        "test relocation spans bytes 1..9 in a section of 4 bytes"
    );
}
