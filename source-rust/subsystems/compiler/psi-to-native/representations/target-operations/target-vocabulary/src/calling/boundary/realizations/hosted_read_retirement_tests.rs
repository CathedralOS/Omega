use super::HostedReadByteRealization;
use target::NativeTarget;

#[test]
fn obsolete_two_case_read_cannot_enter_any_native_provider() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_x64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_x64(),
    ] {
        assert!(
            !HostedReadByteRealization::supports_target(target),
            "{target:?}"
        );
    }
}
