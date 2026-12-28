// Standalone Linux spawn trampoline compiled by `build.rs` and embedded into
// `bounded-process` via `include_bytes!`.
//
// `process_child::linux_spawn` launches this binary via `posix_spawn` from a
// sealed `memfd` with the target child's stdio on fds `0..=2` and a Unix
// control socket on fd `3` (`CTRL_FD`). We read the binary launch request and
// `SCM_RIGHTS` descriptors from `CTRL_FD`, pre-allocate every buffer before
// calling `fork()`, and in the forked child call `setpgid(0, 0)`, relocate and
// restore retained descriptors while marking everything else `CLOEXEC`, apply
// `umask`, `setrlimit`, `chdir`, and optional `private_root` setup, and then
// `execve` (or `execveat`) the target. The trampoline parent immediately
// redirects its own `0..=2` to `/dev/null` so pipe EOF belongs solely to the
// target process group, reports startup errors or the target PID over
// `CTRL_FD`, and waits on both a `SIGCHLD` self-pipe and `CTRL_FD` hangup via
// `poll`. When the target exits, we reap it with `wait4` and send its raw exit
// status and 144-byte `rusage` back; if the parent drops `CTRL_FD` or dies
// first, we `killpg(target_pid, SIGKILL)` and reap the group ourselves.

// Why route Linux spawns through a separate trampoline binary instead of
// calling `fork()`+`execve()` or `posix_spawn` directly from the parent?
// On Linux, both `fork()`+`execve()` and `posix_spawn` (`CLONE_VM |
// CLONE_VFORK` -> `execve`) copy the parent's `mm->hiwater_rss` into
// `signal->maxrss` during `exec_mmap`. When a large parent (such as `omega` at
// 650+ MiB RSS) spawns a bounded child, `wait4` `ru_maxrss` reports the
// parent's high-water mark instead of the child's. Because this helper has its
// own ~2 MiB address space before it forks the target, the child's `ru_maxrss`
// reflects the child rather than the parent.

// Provenance: built by `build.rs` with `opt-level=z`, `strip=symbols`,
// `panic=abort`, and `debuginfo=0`; wire protocol peer is
// `src/process_child/linux_spawn.rs` and `rusage` decoder is
// `src/process_child/resource_usage.rs`.

#![deny(unsafe_op_in_unsafe_fn)]

use std::ffi::{CString, c_char, c_int, c_long, c_uint, c_ulong, c_void};
use std::io::{self, Read};
use std::sync::atomic::{AtomicI32, Ordering};

// @Volatile: wire protocol constants (`MAGIC`, `CTRL_FD`, `FLAG_*`,
// `PURPOSE_*`) and the 144-byte `rusage` completion frame must stay in sync
// with `src/process_child/linux_spawn.rs` and `src/process_child/resource_usage.rs`.
const MAGIC: u32 = 0x4F4D_4250; // "OMBP"
const CTRL_FD: c_int = 3;

const FLAG_CREATE_PRIVATE_FILES: u32 = 1 << 0;
const FLAG_HAS_CURRENT_DIR: u32 = 1 << 1;
const FLAG_HAS_PRIVATE_ROOT: u32 = 1 << 2;

const PURPOSE_NATIVE_TEST: u8 = 0;
const PURPOSE_PROGRAM_ADMISSION_PROBE: u8 = 2;

const O_WRONLY: c_int = 1;
const O_RDWR: c_int = 2;
const O_CREAT: c_int = 0o100;
const O_EXCL: c_int = 0o200;
const O_NONBLOCK: c_int = 0o4000;
const O_CLOEXEC: c_int = 0o2000000;

const F_DUPFD_CLOEXEC: c_int = 1030;
const SOL_SOCKET: c_int = 1;
const SCM_RIGHTS: c_int = 1;
const MSG_CTRUNC: c_int = 0x0008;
const MSG_NOSIGNAL: c_int = 0x4000;
const MSG_CMSG_CLOEXEC: c_int = 0x4000_0000;

const POLLIN: i16 = 0x0001;
const POLLERR: i16 = 0x0008;
const POLLHUP: i16 = 0x0010;
const POLLNVAL: i16 = 0x0020;

const SIGKILL: c_int = 9;
const SIGCHLD: c_int = 17;
const SIG_DFL: usize = 0;
const WNOHANG: c_int = 1;

const CLOSE_RANGE_CLOEXEC: c_uint = 1 << 2;
const AT_EMPTY_PATH: c_int = 0x1000;

const CLONE_NEWNS: c_int = 0x0002_0000;
const CLONE_NEWUSER: c_int = 0x1000_0000;

const MS_RDONLY: c_ulong = 1;
const MS_NOSUID: c_ulong = 2;
const MS_NODEV: c_ulong = 4;
const MS_NOEXEC: c_ulong = 8;
const MS_REMOUNT: c_ulong = 32;
const MS_BIND: c_ulong = 4096;
const MS_REC: c_ulong = 16384;
const MS_PRIVATE: c_ulong = 1 << 18;

const PR_CAPBSET_DROP: c_int = 24;
const PR_SET_SECCOMP: c_int = 22;
const PR_SET_SECUREBITS: c_int = 28;
const PR_SET_NO_NEW_PRIVS: c_int = 38;
const SECCOMP_MODE_FILTER: c_int = 2;

const SYS_CLOSE_RANGE: c_long = 436;
#[cfg(target_arch = "x86_64")]
const SYS_CAPSET: c_long = 126;
#[cfg(target_arch = "aarch64")]
const SYS_CAPSET: c_long = 91;
#[cfg(target_arch = "x86_64")]
const SYS_EXECVEAT: c_long = 322;
#[cfg(target_arch = "aarch64")]
const SYS_EXECVEAT: c_long = 281;

#[repr(C)]
#[derive(Clone, Copy)]
struct Rlimit {
    rlim_cur: u64,
    rlim_max: u64,
}

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: i16,
    revents: i16,
}

#[repr(C)]
struct IoVec {
    iov_base: *mut c_void,
    iov_len: usize,
}

#[repr(C)]
struct MsgHdr {
    msg_name: *mut c_void,
    msg_namelen: u32,
    msg_iov: *mut IoVec,
    msg_iovlen: usize,
    msg_control: *mut c_void,
    msg_controllen: usize,
    msg_flags: c_int,
}

#[repr(C)]
struct CmsgHdr {
    cmsg_len: usize,
    cmsg_level: c_int,
    cmsg_type: c_int,
}

#[repr(C)]
struct SockFprog {
    len: u16,
    filter: *const u8,
}

#[repr(C)]
struct CapHeader {
    version: u32,
    pid: i32,
}

#[repr(C)]
struct CapData {
    effective: u32,
    permitted: u32,
    inheritable: u32,
}

unsafe extern "C" {
    fn __errno_location() -> *mut c_int;
    fn syscall(number: c_long, ...) -> c_long;
    fn fork() -> c_int;
    fn _exit(status: c_int) -> !;
    fn execve(
        pathname: *const c_char,
        argv: *const *const c_char,
        envp: *const *const c_char,
    ) -> c_int;
    fn setpgid(pid: c_int, pgid: c_int) -> c_int;
    fn setrlimit(resource: c_int, rlim: *const Rlimit) -> c_int;
    fn umask(mask: u32) -> u32;
    fn chdir(path: *const c_char) -> c_int;
    fn chroot(path: *const c_char) -> c_int;
    fn open(path: *const c_char, oflag: c_int, ...) -> c_int;
    fn read(fd: c_int, buffer: *mut c_void, count: usize) -> isize;
    fn write(fd: c_int, buffer: *const c_void, count: usize) -> isize;
    fn close(fd: c_int) -> c_int;
    fn dup2(oldfd: c_int, newfd: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn pipe2(pipefd: *mut c_int, flags: c_int) -> c_int;
    fn mkdir(pathname: *const c_char, mode: u32) -> c_int;
    fn unshare(flags: c_int) -> c_int;
    fn mount(
        source: *const c_char,
        target: *const c_char,
        filesystemtype: *const c_char,
        mountflags: c_ulong,
        data: *const c_void,
    ) -> c_int;
    fn prctl(option: c_int, ...) -> c_int;
    fn recvmsg(sockfd: c_int, msg: *mut MsgHdr, flags: c_int) -> isize;
    fn sendmsg(sockfd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
    fn send(sockfd: c_int, buffer: *const c_void, len: usize, flags: c_int) -> isize;
    fn poll(fds: *mut PollFd, nfds: c_ulong, timeout: c_int) -> c_int;
    fn wait4(pid: c_int, wstatus: *mut c_int, options: c_int, rusage: *mut [u8; 144]) -> c_int;
    fn waitpid(pid: c_int, wstatus: *mut c_int, options: c_int) -> c_int;
    fn killpg(pgrp: c_int, sig: c_int) -> c_int;
    fn signal(signum: c_int, handler: usize) -> usize;
}

static SIGCHLD_WRITE_FD: AtomicI32 = AtomicI32::new(-1);

extern "C" fn on_sigchld(_signal: c_int) {
    // SAFETY: `__errno_location` returns the thread-local errno pointer, and
    // saving/restoring errno prevents a non-blocking `write` (e.g. `EAGAIN`)
    // from clobbering `EINTR` observed by `poll` or `wait4`.
    let saved_errno = unsafe { *__errno_location() };
    let file_descriptor = SIGCHLD_WRITE_FD.load(Ordering::Relaxed);
    if file_descriptor >= 0 {
        let byte = 1_u8;
        // SAFETY: `write` on a non-blocking pipe fd is async-signal-safe.
        unsafe {
            let _ = write(file_descriptor, (&raw const byte).cast(), 1);
        }
    }
    // SAFETY: restoring the thread-local errno saved on handler entry.
    unsafe {
        *__errno_location() = saved_errno;
    }
}

fn last_errno() -> c_int {
    // SAFETY: `__errno_location` returns the thread-local errno pointer.
    unsafe { *__errno_location() }
}

struct LaunchControlStream;

impl Read for LaunchControlStream {
    fn read(&mut self, destination_bytes: &mut [u8]) -> io::Result<usize> {
        loop {
            // SAFETY: `CTRL_FD` is open and `destination_bytes` is valid for `destination_bytes.len()` bytes.
            let read_result = unsafe {
                read(
                    CTRL_FD,
                    destination_bytes.as_mut_ptr().cast(),
                    destination_bytes.len(),
                )
            };
            if read_result < 0 {
                let read_errno = last_errno();
                if read_errno == 4 {
                    continue;
                }
                return Err(io::Error::from_raw_os_error(read_errno));
            }
            return Ok(read_result as usize);
        }
    }
}

fn read_u8(control_stream: &mut LaunchControlStream) -> io::Result<u8> {
    let mut encoded_bytes = [0u8; 1];
    control_stream.read_exact(&mut encoded_bytes)?;
    Ok(encoded_bytes[0])
}

fn read_u32(control_stream: &mut LaunchControlStream) -> io::Result<u32> {
    let mut encoded_bytes = [0u8; 4];
    control_stream.read_exact(&mut encoded_bytes)?;
    Ok(u32::from_le_bytes(encoded_bytes))
}

fn read_i32(control_stream: &mut LaunchControlStream) -> io::Result<i32> {
    let mut encoded_bytes = [0u8; 4];
    control_stream.read_exact(&mut encoded_bytes)?;
    Ok(i32::from_le_bytes(encoded_bytes))
}

fn read_u64(control_stream: &mut LaunchControlStream) -> io::Result<u64> {
    let mut encoded_bytes = [0u8; 8];
    control_stream.read_exact(&mut encoded_bytes)?;
    Ok(u64::from_le_bytes(encoded_bytes))
}

fn read_bytes(control_stream: &mut LaunchControlStream) -> io::Result<Vec<u8>> {
    let payload_byte_count = read_u32(control_stream)? as usize;
    let mut payload_bytes = vec![0u8; payload_byte_count];
    control_stream.read_exact(&mut payload_bytes)?;
    Ok(payload_bytes)
}

fn read_u64_words(control_stream: &mut LaunchControlStream) -> io::Result<Vec<u64>> {
    let byte_count = read_u32(control_stream)? as usize;
    if !byte_count.is_multiple_of(8) {
        return Err(io::Error::from_raw_os_error(22));
    }
    let word_count = byte_count / 8;
    let mut words = vec![0u64; word_count];
    if byte_count > 0 {
        // SAFETY: `words` is `word_count * 8 == byte_count` contiguous initialized bytes.
        let bytes =
            unsafe { std::slice::from_raw_parts_mut(words.as_mut_ptr().cast::<u8>(), byte_count) };
        control_stream.read_exact(bytes)?;
    }
    Ok(words)
}

fn read_cstring(control_stream: &mut LaunchControlStream) -> io::Result<CString> {
    let bytes = read_bytes(control_stream)?;
    CString::new(bytes).map_err(|_| io::Error::from_raw_os_error(22))
}

fn read_cstring_vec(control_stream: &mut LaunchControlStream) -> io::Result<Vec<CString>> {
    let string_count = read_u32(control_stream)? as usize;
    let mut strings = Vec::with_capacity(string_count);
    for _ in 0..string_count {
        strings.push(read_cstring(control_stream)?);
    }
    Ok(strings)
}

struct CStringArray {
    _strings: Vec<CString>,
    pointers: Vec<*const c_char>,
}

impl CStringArray {
    fn new(strings: Vec<CString>) -> Self {
        let mut pointers = Vec::with_capacity(strings.len() + 1);
        pointers.extend(strings.iter().map(|entry| entry.as_ptr()));
        pointers.push(std::ptr::null());
        Self {
            _strings: strings,
            pointers,
        }
    }
}

struct PrivateFile {
    path: CString,
    read_only: bool,
    content: Vec<u8>,
}

struct PrivateRootSpec {
    purpose: u8,
    o_tmpfile_flags: c_int,
    o_path_dir_flags: c_int,
    image_fd: c_int, // Pre-opened executable fd passed via `SCM_RIGHTS` for `execveat`.
    sender_fd: c_int, // Unix datagram socket for root-fd handoff, or `-1` if no outputs are declared.
    mount_point: CString,
    uid_map: CString,
    gid_map: CString,
    directories: Vec<CString>,
    files: Vec<PrivateFile>,
    seccomp_filter: Vec<u64>, // Raw 8-byte `sock_filter` instructions; empty for `PURPOSE_NATIVE_TEST`.
}

struct LaunchRequest {
    create_private_files: bool,
    limits: Vec<(c_int, Rlimit)>,
    program_candidates: Vec<CString>,
    argv: CStringArray,
    envp: CStringArray,
    current_dir: Option<CString>,
    retained_fds: Vec<(c_int, c_int)>, // (target_fd, received_fd)
    private_root: Option<PrivateRootSpec>,
}

fn close_received_descriptors(descriptors: &mut Vec<c_int>) {
    for descriptor in descriptors.drain(..) {
        if descriptor >= 0 {
            // SAFETY: each descriptor was received from `SCM_RIGHTS` and is owned here.
            unsafe {
                let _ = close(descriptor);
            }
        }
    }
}

fn receive_descriptor_batch(
    expected_descriptor_count: usize,
    received_descriptors: &mut Vec<c_int>,
) -> io::Result<()> {
    #[repr(C)]
    union AncillaryBuffer {
        bytes: [u8; 512], // > CMSG_SPACE(64 * 4) = 272 bytes
        align: usize,
    }
    while received_descriptors.len() < expected_descriptor_count {
        let mut marker = [0u8; 1];
        let mut marker_vector = IoVec {
            iov_base: marker.as_mut_ptr().cast(),
            iov_len: 1,
        };
        let mut ancillary_buffer = AncillaryBuffer { bytes: [0u8; 512] };
        let mut message_header = MsgHdr {
            msg_name: std::ptr::null_mut(),
            msg_namelen: 0,
            msg_iov: &raw mut marker_vector,
            msg_iovlen: 1,
            // SAFETY: union `bytes` is initialized and sized for ancillary data.
            msg_control: unsafe { ancillary_buffer.bytes.as_mut_ptr().cast() },
            msg_controllen: 512,
            msg_flags: 0,
        };
        // SAFETY: `CTRL_FD` and `message_header` point to valid initialized buffers.
        let received_byte_count =
            unsafe { recvmsg(CTRL_FD, &raw mut message_header, MSG_CMSG_CLOEXEC) };
        if received_byte_count < 0 {
            let receive_errno = last_errno();
            if receive_errno == 4 {
                continue;
            }
            close_received_descriptors(received_descriptors);
            return Err(io::Error::from_raw_os_error(receive_errno));
        }
        let control_byte_count = message_header.msg_controllen;
        if received_byte_count != 1
            || marker[0] != b'F'
            || (message_header.msg_flags & MSG_CTRUNC) != 0
            || control_byte_count > 512
        {
            close_received_descriptors(received_descriptors);
            return Err(io::Error::from_raw_os_error(22));
        }
        let before_count = received_descriptors.len();
        let control_header_size = size_of::<CmsgHdr>();
        let mut control_byte_offset = 0usize;
        // SAFETY: `control_byte_count <= 512` bytes were populated by `recvmsg`.
        while let Some(header_end) = control_byte_offset.checked_add(control_header_size)
            && header_end <= control_byte_count
        {
            let control_header_pointer =
                unsafe { ancillary_buffer.bytes.as_ptr().add(control_byte_offset) }
                    .cast::<CmsgHdr>();
            let control_header = unsafe { std::ptr::read_unaligned(control_header_pointer) };
            let Some(message_end) = control_byte_offset.checked_add(control_header.cmsg_len) else {
                break;
            };
            if control_header.cmsg_len < control_header_size || message_end > control_byte_count {
                break;
            }
            if control_header.cmsg_level == SOL_SOCKET && control_header.cmsg_type == SCM_RIGHTS {
                let descriptor_byte_count = control_header.cmsg_len - control_header_size;
                let descriptor_count = descriptor_byte_count / size_of::<c_int>();
                let descriptor_data_pointer =
                    unsafe { ancillary_buffer.bytes.as_ptr().add(header_end) };
                for descriptor_index in 0..descriptor_count {
                    let received_descriptor = unsafe {
                        std::ptr::read_unaligned(
                            descriptor_data_pointer
                                .add(descriptor_index * size_of::<c_int>())
                                .cast::<c_int>(),
                        )
                    };
                    received_descriptors.push(received_descriptor);
                }
            }
            let Some(padded_length) = control_header.cmsg_len.checked_add(size_of::<usize>() - 1)
            else {
                break;
            };
            let aligned_message_size = padded_length & !(size_of::<usize>() - 1);
            if aligned_message_size == 0 {
                break;
            }
            let Some(next_offset) = control_byte_offset.checked_add(aligned_message_size) else {
                break;
            };
            control_byte_offset = next_offset;
        }
        if received_descriptors.len() == before_count
            || received_descriptors.len() > expected_descriptor_count
        {
            close_received_descriptors(received_descriptors);
            return Err(io::Error::from_raw_os_error(22));
        }
    }
    Ok(())
}

fn read_request() -> io::Result<LaunchRequest> {
    let mut reader = LaunchControlStream;
    let magic = read_u32(&mut reader)?;
    if magic != MAGIC {
        return Err(io::Error::from_raw_os_error(22));
    }
    let flags = read_u32(&mut reader)?;
    let create_private_files = (flags & FLAG_CREATE_PRIVATE_FILES) != 0;
    let has_current_directory = (flags & FLAG_HAS_CURRENT_DIR) != 0;
    let has_private_root = (flags & FLAG_HAS_PRIVATE_ROOT) != 0;

    let limit_count = read_u32(&mut reader)? as usize;
    let mut limits = Vec::with_capacity(limit_count);
    for _ in 0..limit_count {
        let resource = read_i32(&mut reader)?;
        let soft_limit = read_u64(&mut reader)?;
        let hard_limit = read_u64(&mut reader)?;
        limits.push((
            resource,
            Rlimit {
                rlim_cur: soft_limit,
                rlim_max: hard_limit,
            },
        ));
    }

    let program_candidates = read_cstring_vec(&mut reader)?;
    let argv = CStringArray::new(read_cstring_vec(&mut reader)?);
    let envp = CStringArray::new(read_cstring_vec(&mut reader)?);
    let current_directory = if has_current_directory {
        Some(read_cstring(&mut reader)?)
    } else {
        None
    };

    let retained_count = read_u32(&mut reader)? as usize;
    let mut target_descriptors = Vec::with_capacity(retained_count);
    for _ in 0..retained_count {
        let target_descriptor = read_i32(&mut reader)?;
        if target_descriptor < 3
            || target_descriptor >= c_int::MAX - 1
            || target_descriptors.contains(&target_descriptor)
        {
            return Err(io::Error::from_raw_os_error(22));
        }
        target_descriptors.push(target_descriptor);
    }

    let mut private_root_metadata = None;
    let mut extra_descriptors = 0usize;
    if has_private_root {
        let purpose = read_u8(&mut reader)?;
        let has_sender = read_u8(&mut reader)? != 0;
        let o_tmpfile_flags = read_i32(&mut reader)?;
        let path_directory_flags = read_i32(&mut reader)?;
        let mount_point = read_cstring(&mut reader)?;
        let uid_map = read_cstring(&mut reader)?;
        let gid_map = read_cstring(&mut reader)?;
        let directories = read_cstring_vec(&mut reader)?;
        let file_count = read_u32(&mut reader)? as usize;
        let mut files = Vec::with_capacity(file_count);
        for _ in 0..file_count {
            let path = read_cstring(&mut reader)?;
            let read_only = read_u8(&mut reader)? != 0;
            let content_length = read_u32(&mut reader)? as usize;
            let mut content = vec![0u8; content_length];
            reader.read_exact(&mut content)?;
            files.push(PrivateFile {
                path,
                read_only,
                content,
            });
        }
        let seccomp_filter = read_u64_words(&mut reader)?;
        extra_descriptors = if has_sender { 2 } else { 1 };
        private_root_metadata = Some((
            purpose,
            has_sender,
            o_tmpfile_flags,
            path_directory_flags,
            mount_point,
            uid_map,
            gid_map,
            directories,
            files,
            seccomp_filter,
        ));
    }

    let total_descriptors = retained_count
        .checked_add(extra_descriptors)
        .ok_or_else(|| io::Error::from_raw_os_error(22))?;
    let mut received_descriptors = Vec::with_capacity(total_descriptors);
    if total_descriptors > 0 {
        receive_descriptor_batch(total_descriptors, &mut received_descriptors)?;
    }
    if received_descriptors.len() != total_descriptors {
        close_received_descriptors(&mut received_descriptors);
        return Err(io::Error::from_raw_os_error(22));
    }

    let retained_descriptors = target_descriptors
        .into_iter()
        .zip(received_descriptors[..retained_count].iter().copied())
        .collect();

    let private_root = private_root_metadata.map(
        |(
            purpose,
            has_sender,
            o_tmpfile_flags,
            path_directory_flags,
            mount_point,
            uid_map,
            gid_map,
            directories,
            files,
            seccomp_filter,
        )| PrivateRootSpec {
            purpose,
            o_tmpfile_flags,
            o_path_dir_flags: path_directory_flags,
            image_fd: received_descriptors[retained_count],
            sender_fd: if has_sender {
                received_descriptors[retained_count + 1]
            } else {
                -1
            },
            mount_point,
            uid_map,
            gid_map,
            directories,
            files,
            seccomp_filter,
        },
    );

    Ok(LaunchRequest {
        create_private_files,
        limits,
        program_candidates,
        argv,
        envp,
        current_dir: current_directory,
        retained_fds: retained_descriptors,
        private_root,
    })
}

fn send_all_nosignal(bytes: &[u8]) {
    let mut offset = 0usize;
    while offset < bytes.len() {
        // SAFETY: `CTRL_FD` is open and `bytes[offset..]` is readable.
        let sent_count = unsafe {
            send(
                CTRL_FD,
                bytes[offset..].as_ptr().cast(),
                bytes.len() - offset,
                MSG_NOSIGNAL,
            )
        };
        if sent_count < 0 {
            if last_errno() == 4 {
                continue;
            }
            return;
        }
        if sent_count == 0 {
            return;
        }
        offset += sent_count as usize;
    }
}

fn send_spawn_reply(reply_kind: i32, process_id_or_errno: i32) {
    let mut spawn_reply = [0u8; 8];
    spawn_reply[0..4].copy_from_slice(&reply_kind.to_le_bytes());
    spawn_reply[4..8].copy_from_slice(&process_id_or_errno.to_le_bytes());
    send_all_nosignal(&spawn_reply);
}

fn send_completion(raw_status: i32, raw_rusage: &[u8; 144]) {
    let mut msg = [0u8; 152];
    msg[0..4].copy_from_slice(&raw_status.to_le_bytes());
    msg[4..8].copy_from_slice(&0i32.to_le_bytes());
    msg[8..152].copy_from_slice(raw_rusage);
    send_all_nosignal(&msg);
}

/// Write raw `errno` on child failure and terminate without unwinding or flushing stdio.
unsafe fn child_fail(error_descriptor: c_int, errno: c_int) -> ! {
    let bytes = errno.to_le_bytes();
    // SAFETY: `error_descriptor` is a valid pipe write end.
    unsafe {
        let _ = write(error_descriptor, bytes.as_ptr().cast(), 4);
        close(error_descriptor);
        _exit(127);
    }
}

unsafe fn write_proc_file(path: *const c_char, bytes: &[u8]) -> Result<(), c_int> {
    // SAFETY: `path` is NUL-terminated and `bytes` is valid for its length.
    unsafe {
        let file_descriptor = open(path, O_WRONLY | O_CLOEXEC);
        if file_descriptor < 0 {
            return Err(last_errno());
        }
        let mut written = 0usize;
        while written < bytes.len() {
            let written_count = write(
                file_descriptor,
                bytes[written..].as_ptr().cast(),
                bytes.len() - written,
            );
            if written_count < 0 {
                let error_code = last_errno();
                if error_code == 4 {
                    continue;
                }
                close(file_descriptor);
                return Err(error_code);
            }
            if written_count == 0 {
                close(file_descriptor);
                return Err(5);
            }
            written += written_count as usize;
        }
        close(file_descriptor);
    }
    Ok(())
}

unsafe fn send_root_descriptor(sender: c_int, root_descriptor: c_int) -> Result<(), c_int> {
    #[repr(C)]
    union ControlBuf {
        buf: [u8; 32], // >= CMSG_SPACE(4) = 24 bytes
        align: usize,
    }
    let control_header_size = size_of::<CmsgHdr>();
    let control_message_length = control_header_size + size_of::<c_int>();
    let control_buffer_size =
        (control_message_length + size_of::<usize>() - 1) & !(size_of::<usize>() - 1);
    let mut control = ControlBuf { buf: [0u8; 32] };
    let control_header = CmsgHdr {
        cmsg_len: control_message_length,
        cmsg_level: SOL_SOCKET,
        cmsg_type: SCM_RIGHTS,
    };
    let mut byte = b'R';
    let mut io_vector = IoVec {
        iov_base: (&raw mut byte).cast(),
        iov_len: 1,
    };
    // SAFETY: `control.buf` is 32 bytes (`>= cmsg_space`), `usize`-aligned, and
    // `sender` / `root_descriptor` are valid descriptors in the child.
    unsafe {
        std::ptr::write_unaligned(control.buf.as_mut_ptr().cast::<CmsgHdr>(), control_header);
        std::ptr::write_unaligned(
            control
                .buf
                .as_mut_ptr()
                .add(control_header_size)
                .cast::<c_int>(),
            root_descriptor,
        );
        let message_header = MsgHdr {
            msg_name: std::ptr::null_mut(),
            msg_namelen: 0,
            msg_iov: &raw mut io_vector,
            msg_iovlen: 1,
            msg_control: control.buf.as_mut_ptr().cast(),
            msg_controllen: control_buffer_size,
            msg_flags: 0,
        };
        loop {
            let sent = sendmsg(sender, &raw const message_header, MSG_NOSIGNAL);
            if sent < 0 {
                let error_code = last_errno();
                if error_code == 4 {
                    continue;
                }
                return Err(error_code);
            }
            if sent != 1 {
                return Err(5); // EIO
            }
            return Ok(());
        }
    }
}

unsafe fn enter_private_root(
    private_root_specification: &PrivateRootSpec,
    image_descriptor: c_int,
    sender_descriptor: c_int,
    argument_pointers: *const *const c_char,
    environment_pointers: *const *const c_char,
) -> c_int {
    macro_rules! check {
        ($expr:expr) => {
            if ($expr) < 0 {
                return last_errno();
            }
        };
    }
    // SAFETY: runs inside the forked child using pre-allocated CStrings and descriptors.
    unsafe {
        check!(unshare(CLONE_NEWUSER | CLONE_NEWNS));
        if let Err(error_code) = write_proc_file(c"/proc/self/setgroups".as_ptr(), b"deny") {
            return error_code;
        }
        if let Err(error_code) = write_proc_file(
            c"/proc/self/uid_map".as_ptr(),
            private_root_specification.uid_map.as_bytes(),
        ) {
            return error_code;
        }
        if let Err(error_code) = write_proc_file(
            c"/proc/self/gid_map".as_ptr(),
            private_root_specification.gid_map.as_bytes(),
        ) {
            return error_code;
        }
        check!(mount(
            std::ptr::null(),
            c"/".as_ptr(),
            std::ptr::null(),
            MS_REC | MS_PRIVATE,
            std::ptr::null(),
        ));
        check!(mount(
            c"tmpfs".as_ptr(),
            private_root_specification.mount_point.as_ptr(),
            c"tmpfs".as_ptr(),
            MS_NOSUID | MS_NODEV,
            c"size=64m,mode=0755".as_ptr().cast(),
        ));
        check!(chdir(private_root_specification.mount_point.as_ptr()));
        check!(chroot(c".".as_ptr()));
        check!(chdir(c"/".as_ptr()));
        umask(0o022);

        for directory in &private_root_specification.directories {
            check!(mkdir(directory.as_ptr(), 0o755));
        }
        for file in &private_root_specification.files {
            let file_descriptor = open(
                file.path.as_ptr(),
                O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC,
                0o644_u32,
            );
            if file_descriptor < 0 {
                return last_errno();
            }
            let mut offset = 0usize;
            while offset < file.content.len() {
                let written_count = write(
                    file_descriptor,
                    file.content[offset..].as_ptr().cast(),
                    file.content.len() - offset,
                );
                if written_count < 0 {
                    let error_code = last_errno();
                    if error_code == 4 {
                        continue;
                    }
                    close(file_descriptor);
                    return error_code;
                }
                if written_count == 0 {
                    close(file_descriptor);
                    return 5;
                }
                offset += written_count as usize;
            }
            close(file_descriptor);
            if file.read_only {
                let file_path_pointer = file.path.as_ptr();
                check!(mount(
                    file_path_pointer,
                    file_path_pointer,
                    std::ptr::null(),
                    MS_BIND,
                    std::ptr::null()
                ));
                check!(mount(
                    std::ptr::null(),
                    file_path_pointer,
                    std::ptr::null(),
                    MS_BIND | MS_REMOUNT | MS_RDONLY | MS_NOSUID | MS_NODEV | MS_NOEXEC,
                    std::ptr::null(),
                ));
            }
        }
        if sender_descriptor >= 0 {
            let root_descriptor = open(
                c"/".as_ptr(),
                private_root_specification.o_path_dir_flags,
                0_u32,
            );
            if root_descriptor < 0 {
                return last_errno();
            }
            let send_result = send_root_descriptor(sender_descriptor, root_descriptor);
            close(root_descriptor);
            if let Err(error_code) = send_result {
                return error_code;
            }
        }

        if private_root_specification.purpose != PURPOSE_NATIVE_TEST {
            let input = open(
                c"/".as_ptr(),
                private_root_specification.o_tmpfile_flags,
                0o600_u32,
            );
            if input < 0 {
                return last_errno();
            }
            let output = open(
                c"/".as_ptr(),
                private_root_specification.o_tmpfile_flags,
                0o600_u32,
            );
            if output < 0 {
                let error_code = last_errno();
                close(input);
                return error_code;
            }
            for (source_descriptor, destination_descriptor) in
                [(input, 0), (output, 1), (output, 2)]
            {
                if dup2(source_descriptor, destination_descriptor) < 0 {
                    let error_code = last_errno();
                    close(input);
                    close(output);
                    return error_code;
                }
            }
            close(input);
            close(output);
        }

        // Lock all five SECBIT_* bits (NOROOT, NOROOT_LOCKED, NO_SETUID_FIXUP,
        // NO_SETUID_FIXUP_LOCKED, KEEP_CAPS_LOCKED) before dropping capabilities
        // so UID 0 inside the user namespace cannot regain root privileges.
        let securebits: c_ulong = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 5);
        check!(prctl(PR_SET_SECUREBITS, securebits, 0, 0, 0));
        check!(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0));
        for capability in 0..64 {
            let _ = prctl(PR_CAPBSET_DROP, capability, 0, 0, 0);
        }
        let header = CapHeader {
            version: 0x2008_0522, // _LINUX_CAPABILITY_VERSION_3
            pid: 0,
        };
        let data = [
            CapData {
                effective: 0,
                permitted: 0,
                inheritable: 0,
            },
            CapData {
                effective: 0,
                permitted: 0,
                inheritable: 0,
            },
        ];
        check!(syscall(SYS_CAPSET, &raw const header, data.as_ptr()) as c_int);

        if private_root_specification.purpose != PURPOSE_NATIVE_TEST {
            let Ok(filter_length) = u16::try_from(private_root_specification.seccomp_filter.len())
            else {
                return 22;
            };
            if filter_length == 0 {
                return 22;
            }
            let program = SockFprog {
                len: filter_length,
                filter: private_root_specification
                    .seccomp_filter
                    .as_ptr()
                    .cast::<u8>(),
            };
            check!(prctl(
                PR_SET_SECCOMP,
                SECCOMP_MODE_FILTER,
                &raw const program
            ));
            if private_root_specification.purpose == PURPOSE_PROGRAM_ADMISSION_PROBE {
                _exit(0);
            }
        }

        syscall(
            SYS_EXECVEAT,
            image_descriptor,
            c"".as_ptr(),
            argument_pointers,
            environment_pointers,
            AT_EMPTY_PATH,
        );
        last_errno()
    }
}

/// Runs inside the freshly forked target child; never returns.
unsafe fn run_child(
    launch_request: &LaunchRequest,
    temporary_retained_descriptors: &mut [(c_int, c_int)],
    error_writer: c_int,
) -> ! {
    // SAFETY: single-threaded post-fork child using pre-allocated buffers and raw syscalls.
    unsafe {
        if setpgid(0, 0) < 0 {
            child_fail(error_writer, last_errno());
        }

        let maximum_target_descriptor = launch_request
            .retained_fds
            .iter()
            .map(|(target, _)| *target)
            .max()
            .unwrap_or(2)
            .max(3);

        // Relocate `error_writer` above every retained descriptor number and keep CLOEXEC.
        // `error_writer` was created with `pipe2(..., O_CLOEXEC)`, so when it already
        // sits above `maximum_target_descriptor` it needs no `fcntl`+`close` relocation.
        let error_descriptor = if error_writer > maximum_target_descriptor {
            error_writer
        } else {
            let relocated_error_descriptor =
                fcntl(error_writer, F_DUPFD_CLOEXEC, maximum_target_descriptor + 1);
            if relocated_error_descriptor < 0 {
                child_fail(error_writer, last_errno());
            }
            close(error_writer);
            relocated_error_descriptor
        };

        // Relocate received retained descriptors and any `private_root` descriptors
        // above `maximum_target_descriptor` and `error_descriptor` so `dup2` onto exact target descriptor
        // numbers cannot clobber any sibling, `image_descriptor`, or `sender_descriptor`.
        // Descriptors received with `MSG_CMSG_CLOEXEC` that already sit above
        // `maximum_target_descriptor` and differ from `error_descriptor` can stay in place.
        let relocation_floor = maximum_target_descriptor.max(error_descriptor) + 1;
        for (descriptor_index, &(_, received)) in launch_request.retained_fds.iter().enumerate() {
            if received > maximum_target_descriptor && received != error_descriptor {
                temporary_retained_descriptors[descriptor_index].1 = received;
                continue;
            }
            let relocated_descriptor = fcntl(received, F_DUPFD_CLOEXEC, relocation_floor);
            if relocated_descriptor < 0 {
                child_fail(error_descriptor, last_errno());
            }
            close(received);
            temporary_retained_descriptors[descriptor_index].1 = relocated_descriptor;
        }
        let mut private_root_descriptors =
            launch_request
                .private_root
                .as_ref()
                .map(|private_root_specification| {
                    (
                        private_root_specification.image_fd,
                        private_root_specification.sender_fd,
                    )
                });
        if let Some((image_descriptor, sender_descriptor)) = private_root_descriptors.as_mut() {
            if *image_descriptor <= maximum_target_descriptor
                || *image_descriptor == error_descriptor
            {
                let relocated_descriptor =
                    fcntl(*image_descriptor, F_DUPFD_CLOEXEC, relocation_floor);
                if relocated_descriptor < 0 {
                    child_fail(error_descriptor, last_errno());
                }
                close(*image_descriptor);
                *image_descriptor = relocated_descriptor;
            }
            if *sender_descriptor >= 0
                && (*sender_descriptor <= maximum_target_descriptor
                    || *sender_descriptor == error_descriptor)
            {
                let relocated_descriptor =
                    fcntl(*sender_descriptor, F_DUPFD_CLOEXEC, relocation_floor);
                if relocated_descriptor < 0 {
                    child_fail(error_descriptor, last_errno());
                }
                close(*sender_descriptor);
                *sender_descriptor = relocated_descriptor;
            }
        }

        close(CTRL_FD);

        if syscall(SYS_CLOSE_RANGE, 3_u32, u32::MAX, CLOSE_RANGE_CLOEXEC) == -1 {
            child_fail(error_descriptor, last_errno());
        }

        for &(target, relocated_descriptor) in temporary_retained_descriptors.iter() {
            if dup2(relocated_descriptor, target) < 0 {
                child_fail(error_descriptor, last_errno());
            }
            close(relocated_descriptor);
        }

        if launch_request.create_private_files {
            umask(0o077);
        }

        for (resource, limit) in &launch_request.limits {
            if setrlimit(*resource, limit) < 0 {
                child_fail(error_descriptor, last_errno());
            }
        }

        if let Some(directory) = &launch_request.current_dir
            && chdir(directory.as_ptr()) < 0
        {
            child_fail(error_descriptor, last_errno());
        }

        if let (Some(private_root_specification), Some((image_descriptor, sender_descriptor))) =
            (&launch_request.private_root, private_root_descriptors)
        {
            let error_code = enter_private_root(
                private_root_specification,
                image_descriptor,
                sender_descriptor,
                launch_request.argv.pointers.as_ptr(),
                launch_request.envp.pointers.as_ptr(),
            );
            child_fail(error_descriptor, error_code);
        }

        let mut first_error: Option<c_int> = None;
        for candidate in &launch_request.program_candidates {
            execve(
                candidate.as_ptr(),
                launch_request.argv.pointers.as_ptr(),
                launch_request.envp.pointers.as_ptr(),
            );
            let error_code = last_errno();
            // ENOENT (2), ENOTDIR (20): keep trying remaining PATH candidates.
            if error_code != 2 && error_code != 20 && first_error.is_none() {
                first_error = Some(error_code);
            }
        }
        child_fail(error_descriptor, first_error.unwrap_or(2));
    }
}

unsafe fn terminate_and_reap(target_pid: c_int, status: &mut c_int, raw_rusage: &mut [u8; 144]) {
    // SAFETY: `target_pid` is our direct process-group leader child.
    unsafe {
        let _ = killpg(target_pid, SIGKILL);
        loop {
            let waited = wait4(target_pid, status, 0, raw_rusage);
            if waited < 0 && last_errno() == 4 {
                continue;
            }
            break;
        }
    }
}

fn redirect_standard_streams_to_devnull() {
    // SAFETY: closing the target child's stdin/stdout/stderr pipes in the helper
    // ensures pipe EOF is controlled solely by the target process group.
    unsafe {
        let devnull = open(c"/dev/null".as_ptr(), O_RDWR | O_CLOEXEC);
        if devnull >= 0 {
            let _ = dup2(devnull, 0);
            let _ = dup2(devnull, 1);
            let _ = dup2(devnull, 2);
            if devnull > 2 {
                close(devnull);
            }
        } else {
            close(0);
            close(1);
            close(2);
        }
    }
}

fn main() {
    // Best-effort close of any leaked non-CLOEXEC parent descriptors >= 4
    // (`0..=2` are target stdio and `3` is `CTRL_FD`).
    // SAFETY: closing ambient descriptors >= 4 before reading `CTRL_FD`.
    unsafe {
        let _ = syscall(SYS_CLOSE_RANGE, 4_u32, u32::MAX, 0_u32);
    }

    let launch_request = match read_request() {
        Ok(launch_request) => launch_request,
        Err(error) => {
            send_spawn_reply(1, error.raw_os_error().unwrap_or(22));
            return;
        }
    };

    // Pre-allocate temporary `(target_fd, tmp_fd)` storage before `fork()` so
    // `run_child` performs zero heap allocations.
    let mut temporary_retained_descriptors: Vec<(c_int, c_int)> =
        launch_request.retained_fds.clone();

    let mut error_pipe = [-1 as c_int; 2];
    // SAFETY: `error_pipe` is a valid 2-element array.
    if unsafe { pipe2(error_pipe.as_mut_ptr(), O_CLOEXEC) } < 0 {
        send_spawn_reply(1, last_errno());
        return;
    }

    // SAFETY: all heap allocations are complete; child calls only async-signal-safe syscalls.
    let target_process_id = unsafe { fork() };
    if target_process_id < 0 {
        let error_code = last_errno();
        unsafe {
            close(error_pipe[0]);
            close(error_pipe[1]);
        }
        send_spawn_reply(1, error_code);
        return;
    }

    if target_process_id == 0 {
        unsafe {
            close(error_pipe[0]);
            signal(SIGCHLD, SIG_DFL);
            run_child(
                &launch_request,
                &mut temporary_retained_descriptors,
                error_pipe[1],
            );
        }
    }

    // Parent (trampoline helper): immediately close target's descriptors and error write end.
    unsafe {
        close(error_pipe[1]);
    }
    redirect_standard_streams_to_devnull();
    for &(_, file_descriptor) in &launch_request.retained_fds {
        unsafe { close(file_descriptor) };
    }
    if let Some(private_root_specification) = &launch_request.private_root {
        unsafe {
            close(private_root_specification.image_fd);
            if private_root_specification.sender_fd >= 0 {
                close(private_root_specification.sender_fd);
            }
        }
    }

    // Read child startup error code (4 bytes) or EOF (execve succeeded / probe exited).
    let mut error_buffer = [0u8; 4];
    let mut error_length = 0usize;
    while error_length < 4 {
        // SAFETY: `error_pipe[0]` is open and `error_buffer` is valid.
        let read_count = unsafe {
            read(
                error_pipe[0],
                error_buffer[error_length..].as_mut_ptr().cast(),
                4 - error_length,
            )
        };
        if read_count < 0 {
            if last_errno() == 4 {
                continue;
            }
            break;
        }
        if read_count == 0 {
            break;
        }
        error_length += read_count as usize;
    }
    unsafe { close(error_pipe[0]) };

    if error_length == 4 {
        let errno = i32::from_le_bytes(error_buffer);
        let mut status = 0;
        loop {
            let waited = unsafe { waitpid(target_process_id, &mut status, 0) };
            if waited < 0 && last_errno() == 4 {
                continue;
            }
            break;
        }
        send_spawn_reply(1, errno);
        return;
    }

    // Install SIGCHLD self-pipe before checking `wait4(..., WNOHANG, ...)` so no
    // child exit between `fork` and `poll` can miss a wakeup.
    let mut signal_pipe = [-1 as c_int; 2];
    let has_signal_pipe = unsafe { pipe2(signal_pipe.as_mut_ptr(), O_CLOEXEC | O_NONBLOCK) } == 0;
    if has_signal_pipe {
        SIGCHLD_WRITE_FD.store(signal_pipe[1], Ordering::Release);
        unsafe { signal(SIGCHLD, on_sigchld as *const () as usize) };
    }

    send_spawn_reply(0, target_process_id);

    let mut status: c_int = 0;
    let mut raw_rusage = [0u8; 144];
    loop {
        // SAFETY: `target_process_id` is our direct child; pointers are valid.
        let waited = unsafe {
            wait4(
                target_process_id,
                &raw mut status,
                WNOHANG,
                &raw mut raw_rusage,
            )
        };
        if waited == target_process_id {
            send_completion(status, &raw_rusage);
            break;
        }
        if waited < 0 && last_errno() != 4 {
            unsafe {
                terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
            }
            break;
        }

        if has_signal_pipe {
            let mut drain = [0u8; 32];
            while unsafe { read(signal_pipe[0], drain.as_mut_ptr().cast(), drain.len()) } > 0 {}
            // Re-check after draining pipe to avoid missed edge.
            let waited = unsafe {
                wait4(
                    target_process_id,
                    &raw mut status,
                    WNOHANG,
                    &raw mut raw_rusage,
                )
            };
            if waited == target_process_id {
                send_completion(status, &raw_rusage);
                break;
            }
            if waited < 0 && last_errno() != 4 {
                unsafe {
                    terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
                }
                break;
            }
            let mut file_descriptors = [
                PollFd {
                    fd: CTRL_FD,
                    events: POLLIN,
                    revents: 0,
                },
                PollFd {
                    fd: signal_pipe[0],
                    events: POLLIN,
                    revents: 0,
                },
            ];
            let polled = unsafe { poll(file_descriptors.as_mut_ptr(), 2, -1) };
            if polled < 0 && last_errno() != 4 {
                unsafe {
                    terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
                }
                break;
            }
            if polled > 0 && (file_descriptors[0].revents & (POLLHUP | POLLERR | POLLNVAL)) != 0 {
                // Parent dropped `BoundedProcessChild` or died: terminate target group & reap.
                unsafe {
                    terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
                }
                break;
            }
        } else {
            let mut file_descriptors = [PollFd {
                fd: CTRL_FD,
                events: POLLIN,
                revents: 0,
            }];
            let polled = unsafe { poll(file_descriptors.as_mut_ptr(), 1, 5) };
            if polled < 0 && last_errno() != 4 {
                unsafe {
                    terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
                }
                break;
            }
            if polled > 0 && (file_descriptors[0].revents & (POLLHUP | POLLERR | POLLNVAL)) != 0 {
                unsafe {
                    terminate_and_reap(target_process_id, &mut status, &mut raw_rusage);
                }
                break;
            }
        }
    }

    if has_signal_pipe {
        SIGCHLD_WRITE_FD.store(-1, Ordering::Release);
        unsafe {
            close(signal_pipe[0]);
            close(signal_pipe[1]);
        }
    }
}
