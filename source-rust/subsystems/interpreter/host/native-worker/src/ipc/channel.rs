// Authenticated private duplex control channel between the host interpreter and
// its isolated native provider worker, independent of C standard streams.

// Closed standard streams can cause `socketpair` to allocate fd 0, 1, or 2,
// which child stdio setup would overwrite; duplicate both ends to >= 3.
#[cfg(any(unix, test))]
const MINIMUM_PRIVATE_FD: i32 = 3;

#[cfg(any(unix, test))]
fn validate_private_descriptor(raw_fd: i32) -> std::io::Result<()> {
    if raw_fd < MINIMUM_PRIVATE_FD {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "worker channel is not a private descriptor",
        ));
    }
    Ok(())
}

// Clamp below `u32::MAX` because `WaitForSingleObject` treats `u32::MAX` as `INFINITE`.
#[cfg(any(windows, test))]
fn clamp_pipe_timeout_millis(timeout: std::time::Duration) -> u32 {
    timeout.as_millis().clamp(1, u128::from(u32::MAX - 1)) as u32
}

#[cfg(any(windows, test))]
fn encode_wide_pipe_name(text: &str) -> std::io::Result<Vec<u16>> {
    if text.contains('\0') {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "native worker pipe name contains NUL",
        ));
    }
    Ok(text.encode_utf16().chain([0]).collect())
}

#[cfg(unix)]
mod unix {
    use super::{MINIMUM_PRIVATE_FD, validate_private_descriptor};
    use std::io::{self, Read};
    use std::os::fd::{FromRawFd, OwnedFd, RawFd};
    use std::os::unix::net::UnixStream;
    use std::time::Duration;

    pub struct PreparedChannel {
        pub parent: UnixStream,
        pub child: OwnedFd,
    }

    pub fn prepare(timeout: Duration) -> io::Result<PreparedChannel> {
        let (original_parent, original_child) = UnixStream::pair()?;
        fn private_copy(stream: &UnixStream) -> io::Result<UnixStream> {
            use std::os::fd::AsRawFd;
            let raw = unsafe {
                libc::fcntl(
                    stream.as_raw_fd(),
                    libc::F_DUPFD_CLOEXEC,
                    MINIMUM_PRIVATE_FD,
                )
            };
            if raw == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(unsafe { UnixStream::from_raw_fd(raw) })
        }
        let parent = private_copy(&original_parent)?;
        let child = private_copy(&original_child)?;
        drop((original_parent, original_child));
        parent.set_read_timeout(Some(timeout))?;
        parent.set_write_timeout(Some(timeout))?;
        Ok(PreparedChannel {
            parent,
            child: child.into(),
        })
    }

    pub(crate) fn first_request_byte(
        stream: &mut UnixStream,
        timeout: Duration,
    ) -> io::Result<[u8; 1]> {
        stream.set_read_timeout(None)?;
        let mut first = [0];
        stream.read_exact(&mut first)?;
        stream.set_read_timeout(Some(timeout))?;
        Ok(first)
    }

    pub(crate) fn receive(raw: RawFd, timeout: Duration) -> io::Result<UnixStream> {
        validate_private_descriptor(raw)?;
        let duplicate = unsafe { libc::fcntl(raw, libc::F_DUPFD_CLOEXEC, MINIMUM_PRIVATE_FD) };
        if duplicate == -1 {
            return Err(io::Error::last_os_error());
        }
        let stream = unsafe { UnixStream::from_raw_fd(duplicate) };
        let mut kind = 0;
        let mut size = std::mem::size_of_val(&kind) as libc::socklen_t;
        if unsafe {
            libc::getsockopt(
                duplicate,
                libc::SOL_SOCKET,
                libc::SO_TYPE,
                (&mut kind as *mut i32).cast(),
                &mut size,
            )
        } == -1
        {
            return Err(io::Error::last_os_error());
        }
        if kind != libc::SOCK_STREAM {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "worker endpoint is not a stream socket",
            ));
        }
        if unsafe { libc::fcntl(raw, libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
            return Err(io::Error::last_os_error());
        }
        stream.set_read_timeout(Some(timeout))?;
        stream.set_write_timeout(Some(timeout))?;
        Ok(stream)
    }
}

#[cfg(windows)]
mod windows {
    use std::{
        io::{self, Read, Write},
        os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle},
        time::Duration,
    };
    use windows_sys::Win32::{
        Foundation::{
            ERROR_BROKEN_PIPE, ERROR_IO_PENDING, ERROR_PIPE_CONNECTED, GENERIC_READ, GENERIC_WRITE,
            INVALID_HANDLE_VALUE, WAIT_OBJECT_0, WAIT_TIMEOUT,
        },
        Storage::FileSystem::{
            CreateFileW, FILE_FLAG_FIRST_PIPE_INSTANCE, FILE_FLAG_OVERLAPPED, OPEN_EXISTING,
            PIPE_ACCESS_DUPLEX, ReadFile, WriteFile,
        },
        System::{
            IO::{CancelIoEx, GetOverlappedResult, OVERLAPPED},
            Pipes::{
                ConnectNamedPipe, CreateNamedPipeW, GetNamedPipeClientProcessId,
                GetNamedPipeServerProcessId, PIPE_REJECT_REMOTE_CLIENTS,
            },
            Threading::{CreateEventW, INFINITE, WaitForSingleObject},
        },
    };

    pub struct PreparedChannel {
        pub name: std::sync::Arc<str>, // Unique local pipe name passed to the child; PID check supplies auth.
        pipe: Channel,
    }
    pub struct Channel {
        handle: OwnedHandle, // Overlapped named-pipe handle; never inherited across `spawn`.
        timeout: Duration,
    }

    fn wide(text: &str) -> io::Result<Vec<u16>> {
        super::encode_wide_pipe_name(text)
    }
    fn milliseconds(timeout: Duration) -> u32 {
        super::clamp_pipe_timeout_millis(timeout)
    }
    fn owned(raw: windows_sys::Win32::Foundation::HANDLE) -> io::Result<OwnedHandle> {
        if raw.is_null() || raw == INVALID_HANDLE_VALUE {
            Err(io::Error::last_os_error())
        } else {
            Ok(unsafe { OwnedHandle::from_raw_handle(raw) })
        }
    }
    fn event() -> io::Result<OwnedHandle> {
        owned(unsafe { CreateEventW(std::ptr::null(), 1, 0, std::ptr::null()) })
    }

    pub fn prepare(timeout: Duration) -> io::Result<PreparedChannel> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let ordinal = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            })
            .map_err(|_| io::Error::other("native worker channel identities exhausted"))?;
        let instant = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(io::Error::other)?
            .as_nanos();
        let name = format!(
            r"\\.\pipe\omega-native-provider-{}-{instant}-{ordinal}",
            std::process::id()
        );
        let wide_name = wide(&name)?;
        let handle = owned(unsafe {
            CreateNamedPipeW(
                wide_name.as_ptr(),
                PIPE_ACCESS_DUPLEX | FILE_FLAG_OVERLAPPED | FILE_FLAG_FIRST_PIPE_INSTANCE,
                PIPE_REJECT_REMOTE_CLIENTS,
                1,
                65536,
                65536,
                milliseconds(timeout),
                std::ptr::null(),
            )
        })?;
        Ok(PreparedChannel {
            name: std::sync::Arc::from(name),
            pipe: Channel { handle, timeout },
        })
    }

    impl PreparedChannel {
        pub fn accept(self, child_process: u32) -> io::Result<Channel> {
            let event = event()?;
            let mut operation = OVERLAPPED {
                hEvent: event.as_raw_handle(),
                ..Default::default()
            };
            let operation = &raw mut operation;
            let started = unsafe { ConnectNamedPipe(self.pipe.handle.as_raw_handle(), operation) };
            let error = io::Error::last_os_error();
            if started == 0 && error.raw_os_error() != Some(ERROR_PIPE_CONNECTED as i32) {
                unsafe {
                    self.pipe.complete(
                        operation,
                        event.as_raw_handle(),
                        started,
                        error,
                        milliseconds(self.pipe.timeout),
                    )?;
                }
            }
            let mut actual = 0;
            if unsafe { GetNamedPipeClientProcessId(self.pipe.handle.as_raw_handle(), &mut actual) }
                == 0
            {
                return Err(io::Error::last_os_error());
            }
            if actual != child_process {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "native worker pipe connected by another process",
                ));
            }
            Ok(self.pipe)
        }
    }

    pub(crate) fn receive(
        name: &str,
        parent_process: u32,
        timeout: Duration,
    ) -> io::Result<Channel> {
        let wide_name = wide(name)?;
        let handle = owned(unsafe {
            CreateFileW(
                wide_name.as_ptr(),
                GENERIC_READ | GENERIC_WRITE,
                0,
                std::ptr::null(),
                OPEN_EXISTING,
                FILE_FLAG_OVERLAPPED,
                std::ptr::null_mut(),
            )
        })?;
        let mut actual = 0;
        if unsafe { GetNamedPipeServerProcessId(handle.as_raw_handle(), &mut actual) } == 0 {
            return Err(io::Error::last_os_error());
        }
        if actual != parent_process {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "native worker pipe served by another process",
            ));
        }
        Ok(Channel { handle, timeout })
    }

    impl Channel {
        // SAFETY: `operation`, its `event`, and the caller's I/O buffer remain
        // alive and at fixed addresses until this function observes completion.
        // Windows may mutate `operation` while pending; no Rust reference to it
        // may be formed until `GetOverlappedResult` completes after `CancelIoEx`.
        unsafe fn complete(
            &self,
            operation: *mut OVERLAPPED,
            event: windows_sys::Win32::Foundation::HANDLE,
            started: i32,
            error: io::Error,
            wait: u32,
        ) -> io::Result<u32> {
            if started == 0 && error.raw_os_error() != Some(ERROR_IO_PENDING as i32) {
                return Err(error);
            }
            if started == 0 {
                let waited = unsafe { WaitForSingleObject(event, wait) };
                if waited != WAIT_OBJECT_0 {
                    let reason = if waited == WAIT_TIMEOUT {
                        io::Error::new(io::ErrorKind::TimedOut, "native worker channel timed out")
                    } else {
                        io::Error::last_os_error()
                    };
                    unsafe {
                        CancelIoEx(self.handle.as_raw_handle(), operation);
                        let mut ignored = 0;
                        GetOverlappedResult(
                            self.handle.as_raw_handle(),
                            operation,
                            &mut ignored,
                            1,
                        );
                    }
                    return Err(reason);
                }
            }
            let mut count = 0;
            if unsafe { GetOverlappedResult(self.handle.as_raw_handle(), operation, &mut count, 0) }
                == 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(count)
        }

        fn read_with_wait(&mut self, output: &mut [u8], wait: u32) -> io::Result<usize> {
            if output.is_empty() {
                return Ok(0);
            }
            let event = event()?;
            let mut operation = OVERLAPPED {
                hEvent: event.as_raw_handle(),
                ..Default::default()
            };
            let operation = &raw mut operation;
            let started = unsafe {
                ReadFile(
                    self.handle.as_raw_handle(),
                    output.as_mut_ptr(),
                    output.len().min(u32::MAX as usize) as u32,
                    std::ptr::null_mut(),
                    operation,
                )
            };
            let error = io::Error::last_os_error();
            match unsafe { self.complete(operation, event.as_raw_handle(), started, error, wait) } {
                Err(error) if error.raw_os_error() == Some(ERROR_BROKEN_PIPE as i32) => Ok(0),
                result => result.map(|count| count as usize),
            }
        }
    }
    impl Read for Channel {
        fn read(&mut self, output: &mut [u8]) -> io::Result<usize> {
            self.read_with_wait(output, milliseconds(self.timeout))
        }
    }

    pub(crate) fn first_request_byte(
        stream: &mut Channel,
        _timeout: Duration,
    ) -> io::Result<[u8; 1]> {
        let mut first = [0];
        if stream.read_with_wait(&mut first, INFINITE)? == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        Ok(first)
    }

    impl Write for Channel {
        fn write(&mut self, input: &[u8]) -> io::Result<usize> {
            if input.is_empty() {
                return Ok(0);
            }
            let event = event()?;
            let mut operation = OVERLAPPED {
                hEvent: event.as_raw_handle(),
                ..Default::default()
            };
            let operation = &raw mut operation;
            let started = unsafe {
                WriteFile(
                    self.handle.as_raw_handle(),
                    input.as_ptr(),
                    input.len().min(u32::MAX as usize) as u32,
                    std::ptr::null_mut(),
                    operation,
                )
            };
            let error = io::Error::last_os_error();
            unsafe {
                self.complete(
                    operation,
                    event.as_raw_handle(),
                    started,
                    error,
                    milliseconds(self.timeout),
                )
            }
            .map(|count| count as usize)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
}

#[cfg(unix)]
pub type SponsorChannel = std::os::unix::net::UnixStream;
#[cfg(unix)]
pub use unix::*;
#[cfg(windows)]
pub type SponsorChannel = windows::Channel;
#[cfg(windows)]
pub use windows::*;

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn channel_descriptor_and_timeout_clamping_policies() {
        assert!(validate_private_descriptor(-1).is_err());
        assert!(validate_private_descriptor(0).is_err());
        assert!(validate_private_descriptor(2).is_err());
        assert!(validate_private_descriptor(3).is_ok());

        assert_eq!(clamp_pipe_timeout_millis(Duration::ZERO), 1);
        assert_eq!(clamp_pipe_timeout_millis(Duration::from_millis(250)), 250);
        assert_eq!(
            clamp_pipe_timeout_millis(Duration::from_secs(u64::from(u32::MAX))),
            u32::MAX - 1
        );

        assert_eq!(
            encode_wide_pipe_name(r"\\.\pipe\omega-test").unwrap(),
            "\\\\.\\pipe\\omega-test\0"
                .encode_utf16()
                .collect::<Vec<_>>()
        );
        assert_eq!(
            encode_wide_pipe_name("\\\\.\\pipe\\omega\0tail")
                .unwrap_err()
                .kind(),
            std::io::ErrorKind::InvalidInput
        );
    }
}
