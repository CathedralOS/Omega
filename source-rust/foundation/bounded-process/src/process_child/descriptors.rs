// Ambient Unix descriptor closure (`CLOEXEC` on fds >= 3) and explicit
// descriptor retention for bounded children.

use std::io;
use std::os::unix::process::CommandExt;
use std::process::Command;

pub fn mark_ambient_close_on_exec(command: &mut Command) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    // SAFETY: `SYS_close_range` with `CLOSE_RANGE_CLOEXEC` is async-signal-safe
    // and only mutates descriptor flags >= 3 in the forked child before exec.
    unsafe {
        command.pre_exec(|| {
            let result = libc::syscall(
                libc::SYS_close_range,
                3_u32,
                u32::MAX,
                libc::CLOSE_RANGE_CLOEXEC,
            );
            if result == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }

    #[cfg(not(target_os = "linux"))]
    {
        let ambient_descriptors = ambient_descriptors()?;
        // SAFETY: the pre_exec closure performs only async-signal-safe `fcntl`
        // calls over the pre-allocated `ambient_descriptors` slice.
        unsafe {
            command.pre_exec(move || {
                for descriptor in &ambient_descriptors {
                    let flags = libc::fcntl(*descriptor, libc::F_GETFD);
                    if flags == -1 {
                        let error = io::Error::last_os_error();
                        // Ignore `EBADF` because the `/dev/fd` directory handle
                        // itself (and any transient parent fds) closed before `pre_exec`.
                        if error.raw_os_error() == Some(libc::EBADF) {
                            continue;
                        }
                        return Err(error);
                    }
                    if (flags & libc::FD_CLOEXEC) != 0 {
                        continue;
                    }
                    if libc::fcntl(*descriptor, libc::F_SETFD, flags | libc::FD_CLOEXEC) == -1 {
                        return Err(io::Error::last_os_error());
                    }
                }
                Ok(())
            });
        }
    }
    Ok(())
}

// Must be registered after `mark_ambient_close_on_exec` so this `pre_exec`
// hook runs second and clears `FD_CLOEXEC` on retained descriptors without
// renumbering them.
#[cfg(all(unix, not(target_os = "linux")))]
pub(crate) fn retain_descriptors(
    command: &mut Command,
    retained: Vec<std::os::fd::RawFd>,
) -> io::Result<()> {
    if retained.is_empty() {
        return Ok(());
    }
    // SAFETY: the pre_exec closure performs only async-signal-safe `fcntl`
    // calls over the pre-allocated `retained` slice.
    unsafe {
        command.pre_exec(move || {
            for descriptor in &retained {
                if libc::fcntl(*descriptor, libc::F_SETFD, 0) == -1 {
                    return Err(io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    Ok(())
}

#[cfg(any(not(target_os = "linux"), test))]
fn parse_private_descriptor_name(name_bytes: &[u8]) -> Option<i32> {
    if name_bytes.is_empty() {
        return None;
    }
    let mut descriptor: i32 = 0;
    for &byte in name_bytes {
        if !byte.is_ascii_digit() {
            return None;
        }
        descriptor = descriptor
            .checked_mul(10)?
            .checked_add(i32::from(byte - b'0'))?;
    }
    (descriptor >= 3).then_some(descriptor)
}

#[cfg(not(target_os = "linux"))]
fn ambient_descriptors() -> io::Result<Vec<i32>> {
    let mut descriptors = Vec::new();
    for entry in std::fs::read_dir("/dev/fd")? {
        let entry = entry?;
        if let Some(descriptor) =
            parse_private_descriptor_name(entry.file_name().as_encoded_bytes())
        {
            descriptors.push(descriptor);
        }
    }
    if descriptors.len() > 1 {
        descriptors.sort_unstable();
        descriptors.dedup();
    }
    Ok(descriptors)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_descriptor_parser_accepts_decimal_fds_above_stderr() {
        assert_eq!(parse_private_descriptor_name(b""), None);
        assert_eq!(parse_private_descriptor_name(b"0"), None);
        assert_eq!(parse_private_descriptor_name(b"2"), None);
        assert_eq!(parse_private_descriptor_name(b"3"), Some(3));
        assert_eq!(parse_private_descriptor_name(b"128"), Some(128));
        assert_eq!(parse_private_descriptor_name(b"-4"), None);
        assert_eq!(parse_private_descriptor_name(b"4a"), None);
        assert_eq!(parse_private_descriptor_name(b"999999999999"), None);
    }
}
