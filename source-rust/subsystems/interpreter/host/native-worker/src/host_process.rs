/*
We execute Linux process-identity syscalls (`getpid`, `getpgid`) on a Linux
host and translate thread-local `errno` back into Linux's negative-status
convention.

The receiving runtime admits the target profile, syscall number, and ABI plan
before calling here. Non-Linux hosts return `ErrorKind::Unsupported` instead of
substituting another OS's process query.
*/

use std::io;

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
            Some(errno @ 1..=4095) => -i64::from(errno),
            _ => {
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
}
