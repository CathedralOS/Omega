use super::{
    DARWIN_READ_BYTE_LEAF_BYTES, decode_darwin_read_byte, encode_darwin_read_byte_to_stack,
    hosted_exit_syscall_number, hosted_kernel,
};
use target::NativeTarget;

#[test]
fn hosted_kernels_are_exactly_linux_and_intel_macos() {
    assert_eq!(
        hosted_exit_syscall_number(NativeTarget::linux_x64()),
        Some(231)
    );
    assert_eq!(
        hosted_exit_syscall_number(NativeTarget::macos_x64()),
        Some(0x0200_0001)
    );
    assert_eq!(
        hosted_kernel(NativeTarget::macos_x64()).unwrap().write,
        0x0200_0004
    );
    assert!(
        hosted_kernel(NativeTarget::macos_x64())
            .unwrap()
            .carry_reports_failure
    );
    assert!(
        !hosted_kernel(NativeTarget::linux_x64())
            .unwrap()
            .carry_reports_failure
    );
    for other in [
        NativeTarget::windows_x64(),
        NativeTarget::uefi_x64(),
        NativeTarget::macos_arm64(),
        NativeTarget::linux_arm64(),
    ] {
        assert_eq!(hosted_kernel(other), None, "{other:?}");
    }
}

#[test]
fn darwin_read_traps_on_carry_before_comparing_the_count() {
    for home in [0_u32, 32, 2147483640] {
        let bytes = encode_darwin_read_byte_to_stack(home, home + 4).unwrap();
        assert_eq!(bytes.len(), DARWIN_READ_BYTE_LEAF_BYTES);
        assert_eq!(decode_darwin_read_byte(&bytes), Some(home));
        assert_eq!(&bytes[31..40], &[0xb8, 3, 0, 0, 2, 0x0f, 0x05, 0x72, 25]);
        assert_eq!(&bytes[40 + 25..40 + 27], &[0x0f, 0x0b]);
        for bit in 0..bytes.len() * 8 {
            let mut changed = bytes.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert_eq!(decode_darwin_read_byte(&changed), None, "bit {bit}");
        }
        let linux = crate::encode_linux_read_byte_to_stack(home, home + 4).unwrap();
        assert_eq!(decode_darwin_read_byte(&linux), None);
    }
}
