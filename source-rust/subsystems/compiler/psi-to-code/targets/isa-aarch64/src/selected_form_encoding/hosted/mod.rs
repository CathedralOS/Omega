// Hosted AArch64 direct-syscall selected-form encoders for process termination
// (`hosted_exit_process`) and single-byte stdout writes (`hosted_write_byte`).
//
// Both encoders emit fixed-layout `svc #0` (Linux) or `svc #0x80` (macOS)
// sequences followed by a `brk #0` trap on syscall failure or unexpected
// return, and pair their byte emission with validation helpers that check exact
// byte equality.
//
// Scope boundary: only `linux_arm64` and `macos_arm64` direct-syscall forms
// live here; Windows ARM64 uses ordinary hosted imports instead of raw syscalls.

pub(crate) mod hosted_exit_process;
pub(crate) mod hosted_write_byte;
