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
        let status = kernel_status(unsafe { libc::syscall(libc::SYS_getpid) })?;
        i32::try_from(status).map_err(|_| io::Error::other("Linux getpid status exceeds i32"))
    }
    #[cfg(not(target_os = "linux"))]
    {
        Err(unsupported())
    }
}

pub fn linux_getpgid(pid: i32) -> io::Result<i32> {
    #[cfg(target_os = "linux")]
    {
        let status =
            kernel_status(unsafe { libc::syscall(libc::SYS_getpgid, libc::c_long::from(pid)) })?;
        i32::try_from(status).map_err(|_| io::Error::other("Linux getpgid status exceeds i32"))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        Err(unsupported())
    }
}

#[cfg(target_os = "linux")]
fn kernel_status(status: libc::c_long) -> io::Result<i64> {
    if status != -1 {
        return Ok(status);
    }
    match io::Error::last_os_error().raw_os_error() {
        Some(errno @ 1..=4095) => Ok(-i64::from(errno)),
        _ => Err(io::Error::other(
            "Linux process identity syscall returned no errno",
        )),
    }
}

#[cfg(not(target_os = "linux"))]
fn unsupported() -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        "Linux process identity syscall requires a Linux host",
    )
}
