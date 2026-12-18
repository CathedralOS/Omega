// Unit tests verifying hosted x86-64 kernel syscall tables cover Linux and
// Intel macOS exclusively.

use super::{hosted_exit_syscall_number, hosted_kernel};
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
