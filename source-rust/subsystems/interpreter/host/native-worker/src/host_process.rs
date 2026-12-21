// Host process-identity and topology bridges (`getpid`, `getpgid`, and Windows
// `GetLogicalProcessorInformation`) for `native-provider-runtime`.

use std::io;

/// Linux sysconf reports online processors independently of the process CPU quota.
#[cfg(target_os = "linux")]
pub fn linux_online_processors() -> libc::c_long {
    // SAFETY: sysconf takes a fixed selector and no pointers.
    unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }
}

pub fn linux_getpid() -> io::Result<i32> {
    #[cfg(target_os = "linux")]
    {
        let status = unsafe { libc::syscall(libc::SYS_getpid) };
        let raw_errno = (status == -1)
            .then(|| io::Error::last_os_error().raw_os_error())
            .flatten();
        translate_linux_process_status(status, raw_errno, "Linux getpid status exceeds i32")
    }
    #[cfg(not(target_os = "linux"))]
    {
        Err(unsupported())
    }
}

pub fn linux_getpgid(pid: i32) -> io::Result<i32> {
    #[cfg(target_os = "linux")]
    {
        let status = unsafe { libc::syscall(libc::SYS_getpgid, libc::c_long::from(pid)) };
        let raw_errno = (status == -1)
            .then(|| io::Error::last_os_error().raw_os_error())
            .flatten();
        translate_linux_process_status(status, raw_errno, "Linux getpgid status exceeds i32")
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        Err(unsupported())
    }
}

#[cfg(any(target_os = "linux", test))]
fn translate_linux_process_status<S>(
    status: S,
    raw_errno: Option<i32>,
    overflow_message: &'static str,
) -> io::Result<i32>
where
    i64: TryFrom<S>,
{
    let status = i64::try_from(status).map_err(|_| io::Error::other(overflow_message))?;
    let linux_status = if status != -1 {
        status
    } else {
        match raw_errno {
            // Linux reserves `-1..=-4095` (`MAX_ERRNO`) for negated syscall error codes.
            Some(errno @ 1..=4095) => -i64::from(errno),
            Some(_) | None => {
                return Err(io::Error::other(
                    "Linux process identity syscall returned no errno",
                ));
            }
        }
    };
    i32::try_from(linux_status).map_err(|_| io::Error::other(overflow_message))
}

#[cfg(not(target_os = "linux"))]
fn unsupported() -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        "Linux process identity syscall requires a Linux host",
    )
}

#[cfg(any(windows, test))]
const MAXIMUM_WINDOWS_TOPOLOGY_BYTES: usize = 16 << 20;

#[cfg(any(windows, test))]
fn validate_windows_topology_capacity(capacity: usize) -> Option<u32> {
    if capacity == 0 || capacity > MAXIMUM_WINDOWS_TOPOLOGY_BYTES {
        return None;
    }
    u32::try_from(capacity).ok()
}

/// Query raw `SYSTEM_LOGICAL_PROCESSOR_INFORMATION` records from `kernel32.dll`
/// on Windows, returning `None` on non-Windows hosts or when the caller's
/// buffer is too small.
pub fn windows_logical_processor_information(capacity: usize) -> Option<Vec<u8>> {
    #[cfg(windows)]
    {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetLogicalProcessorInformation(buffer: *mut u8, returned_length: *mut u32) -> i32;
        }
        let mut length = validate_windows_topology_capacity(capacity)?;
        let words = capacity.div_ceil(size_of::<u64>());
        let mut aligned = Vec::new();
        aligned.try_reserve_exact(words).ok()?;
        aligned.resize(words, 0u64);
        // SAFETY: `aligned` is an 8-byte-aligned writable allocation of at least
        // `capacity` bytes and `length` is a valid aligned `u32` in-out parameter.
        let ok = unsafe {
            GetLogicalProcessorInformation(aligned.as_mut_ptr().cast::<u8>(), &mut length)
        };
        if ok == 0 {
            return None;
        }
        let returned_length = usize::try_from(length).ok()?;
        if returned_length > capacity {
            return None;
        }
        // SAFETY: `aligned` is initialized to zero and holds at least `returned_length` bytes.
        let raw_bytes =
            unsafe { std::slice::from_raw_parts(aligned.as_ptr().cast::<u8>(), returned_length) };
        Some(raw_bytes.to_vec())
    }
    #[cfg(not(windows))]
    {
        let _ = capacity;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn process_status_translation_handles_errno_and_i32_bounds() {
        assert_eq!(
            translate_linux_process_status(1234, None, "overflow").unwrap(),
            1234
        );
        assert_eq!(
            translate_linux_process_status(-1, Some(3), "overflow").unwrap(),
            -3
        );
        assert!(translate_linux_process_status(-1, None, "overflow").is_err());
        assert!(translate_linux_process_status(-1, Some(0), "overflow").is_err());
        assert!(translate_linux_process_status(-1, Some(4096), "overflow").is_err());
        assert!(translate_linux_process_status(i64::from(i32::MAX) + 1, None, "overflow").is_err());
    }

    #[test]
    fn windows_topology_capacity_rejects_zero_and_oversized_requests() {
        assert_eq!(validate_windows_topology_capacity(0), None);
        assert_eq!(validate_windows_topology_capacity(4096), Some(4096));
        assert_eq!(
            validate_windows_topology_capacity(MAXIMUM_WINDOWS_TOPOLOGY_BYTES),
            Some(MAXIMUM_WINDOWS_TOPOLOGY_BYTES as u32)
        );
        assert_eq!(
            validate_windows_topology_capacity(MAXIMUM_WINDOWS_TOPOLOGY_BYTES + 1),
            None
        );
    }
}
