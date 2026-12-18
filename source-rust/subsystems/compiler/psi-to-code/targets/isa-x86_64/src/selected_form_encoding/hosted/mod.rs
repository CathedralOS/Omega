//! Hosted process exit and write-byte encodings.

// Hosted OS-syscall primitives for x86-64 POSIX-like targets.
//
// `hosted_exit_process` and `hosted_write_byte` emit minimal direct `syscall`
// sequences using target-specific syscall numbers from `hosted_kernel` and
// validate existing bytes by decoding through `target_x86_64::inspection`.

pub(crate) mod hosted_exit_process;
pub(crate) mod hosted_write_byte;
