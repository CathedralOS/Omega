// Defines raw Linux and Darwin x86-64 syscall numbers and carry-flag error conventions for hosted write/exit forms.

use target::NativeTarget;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostedKernel {
    pub write: u32,                  // Raw `eax` syscall number for `write`.
    pub exit: u32, // Raw `eax` syscall number for process exit (`exit_group` on Linux, `exit` on Darwin).
    pub carry_reports_failure: bool, // Darwin signals syscall error via CF=1; Linux returns negative `-errno` in `rax`.
}

// macOS BSD/Unix syscall class tag OR'd into the raw syscall number in `eax`.
pub const DARWIN_UNIX_CLASS: u32 = 0x0200_0000;

const LINUX: HostedKernel = HostedKernel {
    write: 1,
    exit: 231,
    carry_reports_failure: false,
};

const DARWIN: HostedKernel = HostedKernel {
    write: DARWIN_UNIX_CLASS | 4,
    exit: DARWIN_UNIX_CLASS | 1,
    carry_reports_failure: true,
};

pub fn hosted_kernel(target: NativeTarget) -> Option<HostedKernel> {
    if target == NativeTarget::linux_x64() {
        Some(LINUX)
    } else if target == NativeTarget::macos_x64() {
        Some(DARWIN)
    } else {
        None
    }
}

pub fn hosted_syscall_target(target: NativeTarget) -> bool {
    hosted_kernel(target).is_some()
}

pub fn hosted_exit_syscall_number(target: NativeTarget) -> Option<u32> {
    hosted_kernel(target).map(|kernel| kernel.exit)
}
