// Unit tests for `fragment_call`: checks exact relative call destination decoding on x86-64 and AArch64.

use super::{Architecture, validate_destination};

#[test]
fn resolved_call_destination_is_exact_on_both_targets() {
    assert!(validate_destination(Architecture::X86_64, 8, &[0xe8, 3, 0, 0, 0], 16).is_ok());
    assert!(validate_destination(Architecture::X86_64, 8, &[0xe8, 3, 0, 0, 0], 17).is_err());
    assert!(
        validate_destination(Architecture::Aarch64, 8, &0x9400_0002_u32.to_le_bytes(), 16).is_ok()
    );
    assert!(
        validate_destination(Architecture::Aarch64, 8, &0x9400_0002_u32.to_le_bytes(), 20).is_err()
    );
    assert!(
        validate_destination(Architecture::Aarch64, 16, &0x97ff_fffe_u32.to_le_bytes(), 8).is_ok()
    );
    assert!(
        validate_destination(Architecture::Aarch64, 8, &0x1400_0002_u32.to_le_bytes(), 16).is_err()
    );
}
