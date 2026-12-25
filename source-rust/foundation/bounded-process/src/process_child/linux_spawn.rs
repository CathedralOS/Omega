// Parent-side launcher and wire client for the sealed `memfd` Linux spawn trampoline.

use crate::private_root::{LinuxPrivateRoot, PrivateFilesystemPurpose};
use crate::process_child::ProcessResourceUsage;
use crate::process_child::resource_usage;
use rustix::fs::{Mode, OFlags, open};
use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
use std::ffi::{CString, OsString};
use std::io::{self, IoSlice, Read, Write};
use std::mem::MaybeUninit;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::net::UnixStream;
use std::os::unix::process::ExitStatusExt;
use std::process::{ChildStderr, ChildStdin, ChildStdout, ExitStatus};
use std::sync::OnceLock;

// @Volatile: wire protocol constants and the 152-byte completion frame
// (`status: i32`, reserved `0i32`, `rusage: [u8; 144]`) must stay in sync with
// `src/linux_trampoline/main.rs`.
const MAGIC: u32 = 0x4F4D_4250; // "OMBP"
const FLAG_CREATE_PRIVATE_FILES: u32 = 1 << 0;
const FLAG_HAS_CURRENT_DIR: u32 = 1 << 1;
const FLAG_HAS_PRIVATE_ROOT: u32 = 1 << 2;

static TRAMPOLINE_ELF: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/bounded-process-trampoline"));

static TRAMPOLINE_FD: OnceLock<Result<OwnedFd, i32>> = OnceLock::new();

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LinuxStreamDisposition {
    Null,
    Piped,
}

pub(crate) struct LinuxLaunchSpec {
    pub(crate) stdin: LinuxStreamDisposition,
    pub(crate) stdout: LinuxStreamDisposition,
    pub(crate) stderr: LinuxStreamDisposition,
    pub(crate) create_private_files: bool,
    pub(crate) limits: [(libc::c_int, u64, u64); 5],
    pub(crate) program_candidates: Vec<CString>,
    pub(crate) argv: Vec<CString>,
    pub(crate) envp: Vec<CString>,
    pub(crate) current_dir: Option<CString>,
    pub(crate) retained_descriptors: Vec<(RawFd, OwnedFd)>,
    pub(crate) private_root: Option<LinuxPrivateRoot>,
}

impl LinuxLaunchSpec {
    pub(crate) fn build(
        program: &std::ffi::OsStr,
        args: Vec<OsString>,
        env_entries: Vec<(OsString, Option<OsString>)>,
        env_cleared: bool,
        current_dir: Option<&std::path::Path>,
        stdin: LinuxStreamDisposition,
        stdout: LinuxStreamDisposition,
        stderr: LinuxStreamDisposition,
        create_private_files: bool,
        limits: [(libc::c_int, u64, u64); 5],
        retained_descriptors: Vec<(RawFd, OwnedFd)>,
        private_root: Option<(LinuxPrivateRoot, OsString)>,
    ) -> io::Result<Self> {
        let env_vars = if env_cleared {
            build_sorted_env(std::iter::empty(), env_entries)
        } else {
            build_sorted_env(std::env::vars_os(), env_entries)
        };
        let path_value = lookup_sorted_by(&env_vars, |(existing_name, _)| {
            existing_name.as_os_str().cmp(std::ffi::OsStr::new("PATH"))
        })
        .map(|entry_index| env_vars[entry_index].1.clone())
        .or_else(|| std::env::var_os("PATH"));

        let mut envp = Vec::with_capacity(env_vars.len());
        for (name, value) in env_vars {
            let name_bytes = name.as_bytes();
            if name_bytes.is_empty() || name_bytes.contains(&b'=') {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "environment variable name must be non-empty and exclude '='",
                ));
            }
            let value_bytes = value.as_bytes();
            let mut entry = Vec::with_capacity(name_bytes.len() + 1 + value_bytes.len());
            entry.extend_from_slice(name_bytes);
            entry.push(b'=');
            entry.extend_from_slice(value_bytes);
            envp.push(CString::new(entry)?);
        }

        let (private_root, argv0) = match private_root {
            Some((root, argv0)) => (Some(root), argv0),
            None => (None, program.to_owned()),
        };

        let mut argv = Vec::with_capacity(1 + args.len());
        argv.push(CString::new(argv0.as_bytes())?);
        for arg in args {
            argv.push(CString::new(arg.as_bytes())?);
        }

        let program_candidates = if private_root.is_some() {
            Vec::new()
        } else {
            resolve_program_candidates(program, path_value.as_deref())?
        };

        let current_dir = current_dir
            .map(|dir| CString::new(dir.as_os_str().as_bytes()).map_err(io::Error::from))
            .transpose()?;

        Ok(Self {
            stdin,
            stdout,
            stderr,
            create_private_files,
            limits,
            program_candidates,
            argv,
            envp,
            current_dir,
            retained_descriptors,
            private_root,
        })
    }
}

fn resolve_program_candidates(
    program: &std::ffi::OsStr,
    path_value: Option<&std::ffi::OsStr>,
) -> io::Result<Vec<CString>> {
    let prog_bytes = program.as_bytes();
    if prog_bytes.contains(&b'/') {
        return Ok(vec![CString::new(prog_bytes)?]);
    }
    if prog_bytes.is_empty() {
        return Ok(vec![CString::new(prog_bytes)?]);
    }
    let mut candidates = Vec::new();
    if let Some(path) = path_value {
        for dir in path.as_bytes().split(|&byte| byte == b':') {
            let base: &[u8] = if dir.is_empty() { b"." } else { dir };
            let needs_slash = !base.ends_with(b"/");
            let mut full =
                Vec::with_capacity(base.len() + usize::from(needs_slash) + prog_bytes.len());
            full.extend_from_slice(base);
            if needs_slash {
                full.push(b'/');
            }
            full.extend_from_slice(prog_bytes);
            if let Ok(cstr) = CString::new(full) {
                candidates.push(cstr);
            }
        }
    }
    if candidates.is_empty() {
        candidates.push(CString::new(prog_bytes)?);
    }
    Ok(candidates)
}

fn trampoline_memfd() -> io::Result<RawFd> {
    let result = TRAMPOLINE_FD.get_or_init(|| {
        // SAFETY: `memfd_create` receives a valid static NUL-terminated name.
        let raw = unsafe {
            libc::memfd_create(
                c"bounded-process-trampoline".as_ptr(),
                libc::MFD_CLOEXEC | libc::MFD_ALLOW_SEALING,
            )
        };
        if raw < 0 {
            return Err(io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(libc::EINVAL));
        }
        // SAFETY: `raw` is a newly created owned descriptor from `memfd_create`.
        let owned = unsafe { OwnedFd::from_raw_fd(raw) };
        // Guarantee `mfd >= 4` so `posix_spawn_file_actions_adddup2(..., 0..=3)`
        // cannot clobber `/proc/self/fd/{mfd}` before `execve` opens it.
        let owned = if owned.as_raw_fd() >= 4 {
            owned
        } else {
            rustix::io::fcntl_dupfd_cloexec(&owned, 4).map_err(|error| error.raw_os_error())?
        };
        let mut offset = 0usize;
        while offset < TRAMPOLINE_ELF.len() {
            match rustix::io::write(&owned, &TRAMPOLINE_ELF[offset..]) {
                Ok(0) => return Err(libc::EIO),
                Ok(written) => offset += written,
                Err(rustix::io::Errno::INTR) => continue,
                Err(error) => return Err(error.raw_os_error()),
            }
        }
        let seals =
            libc::F_SEAL_SHRINK | libc::F_SEAL_GROW | libc::F_SEAL_WRITE | libc::F_SEAL_SEAL;
        // SAFETY: `owned` is a valid `memfd` created with `MFD_ALLOW_SEALING`.
        if unsafe { libc::fcntl(owned.as_raw_fd(), libc::F_ADD_SEALS, seals) } < 0 {
            return Err(io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(libc::EINVAL));
        }
        Ok(owned)
    });
    match result {
        Ok(fd) => Ok(fd.as_raw_fd()),
        Err(errno) => Err(io::Error::from_raw_os_error(*errno)),
    }
}

struct FileActionsGuard(libc::posix_spawn_file_actions_t);

impl FileActionsGuard {
    fn new() -> io::Result<Self> {
        let mut fa = MaybeUninit::<libc::posix_spawn_file_actions_t>::uninit();
        // SAFETY: `fa` points to writable aligned storage.
        let rc = unsafe { libc::posix_spawn_file_actions_init(fa.as_mut_ptr()) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        // SAFETY: `posix_spawn_file_actions_init` succeeded and initialized `fa`.
        Ok(Self(unsafe { fa.assume_init() }))
    }

    fn add_dup2(&mut self, fd: RawFd, newfd: RawFd) -> io::Result<()> {
        // SAFETY: `self.0` was initialized by `posix_spawn_file_actions_init`.
        let rc = unsafe { libc::posix_spawn_file_actions_adddup2(&raw mut self.0, fd, newfd) };
        if rc != 0 {
            Err(io::Error::from_raw_os_error(rc))
        } else {
            Ok(())
        }
    }
}

impl Drop for FileActionsGuard {
    fn drop(&mut self) {
        // SAFETY: `self.0` is an initialized `posix_spawn_file_actions_t`.
        unsafe {
            let _ = libc::posix_spawn_file_actions_destroy(&raw mut self.0);
        }
    }
}

struct SpawnAttrGuard(libc::posix_spawnattr_t);

impl SpawnAttrGuard {
    fn new() -> io::Result<Self> {
        let mut attr = MaybeUninit::<libc::posix_spawnattr_t>::uninit();
        // SAFETY: `attr` points to writable aligned storage.
        let rc = unsafe { libc::posix_spawnattr_init(attr.as_mut_ptr()) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        // SAFETY: `posix_spawnattr_init` succeeded and initialized `attr`.
        let mut guard = Self(unsafe { attr.assume_init() });
        // SAFETY: `guard.0` is initialized.
        let rc = unsafe {
            libc::posix_spawnattr_setflags(&raw mut guard.0, libc::POSIX_SPAWN_SETPGROUP as i16)
        };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        // SAFETY: `guard.0` is initialized.
        let rc = unsafe { libc::posix_spawnattr_setpgroup(&raw mut guard.0, 0) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        Ok(guard)
    }
}

impl Drop for SpawnAttrGuard {
    fn drop(&mut self) {
        // SAFETY: `self.0` is an initialized `posix_spawnattr_t`.
        unsafe {
            let _ = libc::posix_spawnattr_destroy(&raw mut self.0);
        }
    }
}

pub(crate) struct LinuxTrampolineChild {
    helper_pid: libc::pid_t, // Direct child PID of the trampoline helper process.
    target_pid: libc::pid_t, // Grandchild PID and process-group leader (`pgid == target_pid`).
    ctrl: Option<UnixStream>, // Non-blocking control socket; closing it signals the helper to killpg & reap.
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    helper_reaped: bool, // Guards `waitpid(helper_pid)` so we never reap the helper twice.
    completion_buf: [u8; 152], // Incremental read buffer for the 8-byte status header + 144-byte `rusage`.
    completion_len: usize,
    resource_usage: Option<ProcessResourceUsage>,
}

fn relocate_descriptor_above_reserved(descriptor: OwnedFd) -> io::Result<OwnedFd> {
    if descriptor.as_raw_fd() >= 4 {
        return Ok(descriptor);
    }
    rustix::io::fcntl_dupfd_cloexec(&descriptor, 4).map_err(io::Error::from)
}

fn cloexec_pipe() -> io::Result<(OwnedFd, OwnedFd)> {
    let mut fds = [-1 as libc::c_int; 2];
    // SAFETY: `fds` is a valid 2-element array.
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `pipe2` returned two newly created owned descriptors.
    unsafe { Ok((OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1]))) }
}

impl LinuxTrampolineChild {
    pub(crate) fn spawn(spec: LinuxLaunchSpec) -> io::Result<Self> {
        let mfd = trampoline_memfd()?;
        let memfd_path = CString::new(format!("/proc/self/fd/{mfd}"))?;

        let (child_stdin, parent_stdin) = match spec.stdin {
            LinuxStreamDisposition::Null => {
                let fd = open(
                    c"/dev/null",
                    OFlags::RDONLY | OFlags::CLOEXEC,
                    Mode::empty(),
                )?;
                (fd, None)
            }
            LinuxStreamDisposition::Piped => {
                let (read_end, write_end) = cloexec_pipe()?;
                (read_end, Some(ChildStdin::from(write_end)))
            }
        };
        let (child_stdout, parent_stdout) = match spec.stdout {
            LinuxStreamDisposition::Null => {
                let fd = open(
                    c"/dev/null",
                    OFlags::WRONLY | OFlags::CLOEXEC,
                    Mode::empty(),
                )?;
                (fd, None)
            }
            LinuxStreamDisposition::Piped => {
                let (read_end, write_end) = cloexec_pipe()?;
                (write_end, Some(ChildStdout::from(read_end)))
            }
        };
        let (child_stderr, parent_stderr) = match spec.stderr {
            LinuxStreamDisposition::Null => {
                let fd = open(
                    c"/dev/null",
                    OFlags::WRONLY | OFlags::CLOEXEC,
                    Mode::empty(),
                )?;
                (fd, None)
            }
            LinuxStreamDisposition::Piped => {
                let (read_end, write_end) = cloexec_pipe()?;
                (write_end, Some(ChildStderr::from(read_end)))
            }
        };

        let (mut ctrl_parent, ctrl_child) = UnixStream::pair()?;

        // Relocate any child descriptor below `4` so `adddup2(src, 0..=3)`
        // never overwrites an unconsumed source descriptor and clears CLOEXEC on 0..=3.
        let child_stdin = relocate_descriptor_above_reserved(child_stdin)?;
        let child_stdout = relocate_descriptor_above_reserved(child_stdout)?;
        let child_stderr = relocate_descriptor_above_reserved(child_stderr)?;
        let ctrl_child = relocate_descriptor_above_reserved(ctrl_child.into())?;

        let mut fa = FileActionsGuard::new()?;
        fa.add_dup2(child_stdin.as_raw_fd(), 0)?;
        fa.add_dup2(child_stdout.as_raw_fd(), 1)?;
        fa.add_dup2(child_stderr.as_raw_fd(), 2)?;
        fa.add_dup2(ctrl_child.as_raw_fd(), 3)?;
        let attr = SpawnAttrGuard::new()?;

        let argv_ptrs: [*mut libc::c_char; 2] = [
            c"bounded-process-trampoline".as_ptr().cast_mut(),
            std::ptr::null_mut(),
        ];
        let envp_ptrs: [*mut libc::c_char; 1] = [std::ptr::null_mut()];
        let mut helper_pid: libc::pid_t = 0;

        // SAFETY: `memfd_path`, `fa.0`, `attr.0`, `argv_ptrs`, and `envp_ptrs`
        // are valid NUL-terminated/initialized arguments for `posix_spawn`.
        let rc = unsafe {
            libc::posix_spawn(
                &raw mut helper_pid,
                memfd_path.as_ptr(),
                &raw const fa.0,
                &raw const attr.0,
                argv_ptrs.as_ptr(),
                envp_ptrs.as_ptr(),
            )
        };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }

        drop(child_stdin);
        drop(child_stdout);
        drop(child_stderr);
        drop(ctrl_child);

        if let Err(error) = send_launch_spec(&mut ctrl_parent, &spec) {
            drop(ctrl_parent);
            reap_pid(helper_pid);
            return Err(error);
        }

        let mut spawn_reply = [0u8; 8];
        if let Err(error) = ctrl_parent.read_exact(&mut spawn_reply) {
            drop(ctrl_parent);
            reap_pid(helper_pid);
            return Err(error);
        }
        let reply_kind = i32::from_le_bytes(spawn_reply[0..4].try_into().unwrap());
        let pid_or_errno = i32::from_le_bytes(spawn_reply[4..8].try_into().unwrap());
        if reply_kind != 0 {
            drop(ctrl_parent);
            reap_pid(helper_pid);
            return Err(io::Error::from_raw_os_error(pid_or_errno));
        }
        if pid_or_errno <= 0 {
            drop(ctrl_parent);
            reap_pid(helper_pid);
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Linux spawn trampoline reported invalid target process id",
            ));
        }

        if let Err(error) = ctrl_parent.set_nonblocking(true) {
            drop(ctrl_parent);
            reap_pid(helper_pid);
            return Err(error);
        }

        Ok(Self {
            helper_pid,
            target_pid: pid_or_errno,
            ctrl: Some(ctrl_parent),
            stdin: parent_stdin,
            stdout: parent_stdout,
            stderr: parent_stderr,
            helper_reaped: false,
            completion_buf: [0u8; 152],
            completion_len: 0,
            resource_usage: None,
        })
    }

    pub(crate) fn id(&self) -> u32 {
        self.target_pid as u32
    }

    pub(crate) fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.stdin.take()
    }

    pub(crate) fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.stdout.take()
    }

    pub(crate) fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.stderr.take()
    }

    pub(crate) fn kill_group(&self) -> io::Result<()> {
        if self.target_pid <= 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "process group id must be positive",
            ));
        }
        // SAFETY: `self.target_pid` is a validated positive process-group leader PID.
        let kill_result = unsafe { libc::killpg(self.target_pid, libc::SIGKILL) };
        if kill_result == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    pub(crate) fn try_wait(&mut self, observe_resources: bool) -> io::Result<Option<ExitStatus>> {
        let Some(control_stream) = self.ctrl.as_mut() else {
            return Ok(None);
        };
        while self.completion_len < 152 {
            match control_stream.read(&mut self.completion_buf[self.completion_len..]) {
                Ok(0) => {
                    self.ctrl = None;
                    self.reap_helper();
                    return Err(io::Error::new(
                        io::ErrorKind::BrokenPipe,
                        "Linux spawn trampoline exited before reporting child status",
                    ));
                }
                Ok(byte_count) => {
                    self.completion_len += byte_count;
                }
                Err(completion_read_error)
                    if completion_read_error.kind() == io::ErrorKind::Interrupted =>
                {
                    continue;
                }
                Err(completion_read_error)
                    if completion_read_error.kind() == io::ErrorKind::WouldBlock =>
                {
                    return Ok(None);
                }
                Err(completion_read_error) => return Err(completion_read_error),
            }
        }
        let raw_exit_status = i32::from_le_bytes(self.completion_buf[0..4].try_into().unwrap());
        let resource_usage_bytes: [u8; 144] = self.completion_buf[8..152].try_into().unwrap();
        if observe_resources {
            self.resource_usage =
                Some(resource_usage::from_raw_rusage_bytes(&resource_usage_bytes));
        }
        self.ctrl = None;
        self.reap_helper();
        Ok(Some(ExitStatus::from_raw(raw_exit_status)))
    }

    pub(crate) fn take_resource_usage(&mut self) -> Option<ProcessResourceUsage> {
        self.resource_usage.take()
    }

    pub(crate) fn terminate_and_reap_on_drop(&mut self, kill_group: bool) {
        if self.helper_reaped {
            return;
        }
        if kill_group {
            let _ = self.kill_group();
        }
        self.ctrl = None;
        self.reap_helper();
    }

    fn reap_helper(&mut self) {
        if !self.helper_reaped {
            reap_pid(self.helper_pid);
            self.helper_reaped = true;
        }
    }
}

impl Drop for LinuxTrampolineChild {
    fn drop(&mut self) {
        self.terminate_and_reap_on_drop(true);
    }
}

fn reap_pid(pid: libc::pid_t) {
    let mut status = 0;
    loop {
        // SAFETY: `pid` is our direct child process and `status` is writable.
        let waited = unsafe { libc::waitpid(pid, &raw mut status, 0) };
        if waited < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
            continue;
        }
        break;
    }
}

fn write_u8(payload: &mut Vec<u8>, value: u8) {
    payload.push(value);
}

fn write_u32(payload: &mut Vec<u8>, value: u32) {
    payload.extend_from_slice(&value.to_le_bytes());
}

fn write_i32(payload: &mut Vec<u8>, value: i32) {
    payload.extend_from_slice(&value.to_le_bytes());
}

fn write_u64(payload: &mut Vec<u8>, value: u64) {
    payload.extend_from_slice(&value.to_le_bytes());
}

fn write_bytes(payload: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    let byte_count = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "launch payload too large"))?;
    write_u32(payload, byte_count);
    payload.extend_from_slice(bytes);
    Ok(())
}

fn write_cstrings(payload: &mut Vec<u8>, strings: &[CString]) -> io::Result<()> {
    let string_count = u32::try_from(strings.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "launch list too large"))?;
    write_u32(payload, string_count);
    for string in strings {
        write_bytes(payload, string.as_bytes())?;
    }
    Ok(())
}

fn send_launch_spec(control_stream: &mut UnixStream, spec: &LinuxLaunchSpec) -> io::Result<()> {
    let mut launch_payload = Vec::with_capacity(4096);
    write_u32(&mut launch_payload, MAGIC);

    let mut flags = 0u32;
    if spec.create_private_files {
        flags |= FLAG_CREATE_PRIVATE_FILES;
    }
    if spec.current_dir.is_some() {
        flags |= FLAG_HAS_CURRENT_DIR;
    }
    if spec.private_root.is_some() {
        flags |= FLAG_HAS_PRIVATE_ROOT;
    }
    write_u32(&mut launch_payload, flags);

    write_u32(&mut launch_payload, spec.limits.len() as u32);
    for &(resource, soft_limit, hard_limit) in &spec.limits {
        write_i32(&mut launch_payload, resource);
        write_u64(&mut launch_payload, soft_limit);
        write_u64(&mut launch_payload, hard_limit);
    }

    write_cstrings(&mut launch_payload, &spec.program_candidates)?;
    write_cstrings(&mut launch_payload, &spec.argv)?;
    write_cstrings(&mut launch_payload, &spec.envp)?;
    if let Some(dir) = &spec.current_dir {
        write_bytes(&mut launch_payload, dir.as_bytes())?;
    }

    write_u32(&mut launch_payload, spec.retained_descriptors.len() as u32);
    let mut descriptors_to_send: Vec<BorrowedFd<'_>> =
        Vec::with_capacity(spec.retained_descriptors.len() + 2);
    for (target_fd, owned_fd) in &spec.retained_descriptors {
        write_i32(&mut launch_payload, *target_fd);
        descriptors_to_send.push(owned_fd.as_fd());
    }

    if let Some(root) = &spec.private_root {
        let purpose = match root.purpose {
            PrivateFilesystemPurpose::NativeTest => 0_u8,
            PrivateFilesystemPurpose::ReviewedProgram => 1_u8,
            PrivateFilesystemPurpose::ProgramAdmissionProbe => 2_u8,
        };
        write_u8(&mut launch_payload, purpose);
        write_u8(&mut launch_payload, u8::from(root.sender.is_some()));
        write_i32(
            &mut launch_payload,
            libc::O_TMPFILE | libc::O_RDWR | libc::O_CLOEXEC,
        );
        write_i32(
            &mut launch_payload,
            libc::O_PATH | libc::O_DIRECTORY | libc::O_CLOEXEC,
        );
        write_bytes(&mut launch_payload, root.mount_point.as_bytes())?;
        write_bytes(&mut launch_payload, root.uid_map.as_bytes())?;
        write_bytes(&mut launch_payload, root.gid_map.as_bytes())?;
        write_cstrings(&mut launch_payload, &root.directories)?;
        write_u32(&mut launch_payload, root.files.len() as u32);
        for (path, content, read_only) in &root.files {
            write_bytes(&mut launch_payload, path.as_bytes())?;
            write_u8(&mut launch_payload, u8::from(*read_only));
            write_bytes(&mut launch_payload, content)?;
        }
        let filter_bytes: &[u8] = if root.seccomp_filter.is_empty() {
            &[]
        } else {
            // SAFETY: `libc::sock_filter` is `#[repr(C)]` plain data of 8 bytes.
            unsafe {
                std::slice::from_raw_parts(
                    root.seccomp_filter.as_ptr().cast::<u8>(),
                    std::mem::size_of_val(root.seccomp_filter),
                )
            }
        };
        write_bytes(&mut launch_payload, filter_bytes)?;
        descriptors_to_send.push(root.image.as_fd());
        if let Some(sender) = &root.sender {
            descriptors_to_send.push(sender.as_fd());
        }
    }

    control_stream.write_all(&launch_payload)?;

    for descriptor_batch in descriptors_to_send.chunks(64) {
        let mut ancillary_bytes = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(64))];
        let mut ancillary_buffer = SendAncillaryBuffer::new(&mut ancillary_bytes);
        if !ancillary_buffer.push(SendAncillaryMessage::ScmRights(descriptor_batch)) {
            return Err(io::Error::other(
                "control buffer overflow sending descriptors",
            ));
        }
        loop {
            match sendmsg(
                &*control_stream,
                &[IoSlice::new(b"F")],
                &mut ancillary_buffer,
                SendFlags::NOSIGNAL,
            ) {
                Ok(1) => break,
                Ok(_) => return Err(io::Error::from(io::ErrorKind::WriteZero)),
                Err(rustix::io::Errno::INTR) => continue,
                Err(send_error) => return Err(send_error.into()),
            }
        }
    }

    Ok(())
}

fn build_sorted_env(
    inherited: impl IntoIterator<Item = (OsString, OsString)>,
    env_entries: Vec<(OsString, Option<OsString>)>,
) -> Vec<(OsString, OsString)> {
    let mut env_vars: Vec<(OsString, OsString)> = inherited.into_iter().collect();
    if env_vars.len() > 1 {
        let mut is_strictly_sorted = true;
        for pair in env_vars.windows(2) {
            if pair[0].0 >= pair[1].0 {
                is_strictly_sorted = false;
                break;
            }
        }
        if !is_strictly_sorted {
            // Stable sort preserves arrival order among duplicate keys so the
            // last occurrence wins, matching `BTreeMap::insert`.
            env_vars.sort_by(|left, right| left.0.cmp(&right.0));
            let mut write_index = 0usize;
            for read_index in 0..env_vars.len() {
                if write_index > 0 && env_vars[write_index - 1].0 == env_vars[read_index].0 {
                    env_vars[write_index - 1] = std::mem::take(&mut env_vars[read_index]);
                } else {
                    if write_index != read_index {
                        env_vars.swap(write_index, read_index);
                    }
                    write_index += 1;
                }
            }
            env_vars.truncate(write_index);
        }
    }
    for (name, value) in env_entries {
        match value {
            Some(override_value) => {
                if env_vars
                    .last()
                    .is_none_or(|(last_name, _)| last_name.as_os_str() < name.as_os_str())
                {
                    env_vars.push((name, override_value));
                } else {
                    match search_sorted_by(&env_vars, |(existing_name, _)| {
                        existing_name.as_os_str().cmp(name.as_os_str())
                    }) {
                        Ok(existing_index) => env_vars[existing_index].1 = override_value,
                        Err(insert_index) => env_vars.insert(insert_index, (name, override_value)),
                    }
                }
            }
            None => {
                if let Some(existing_index) = lookup_sorted_by(&env_vars, |(existing_name, _)| {
                    existing_name.as_os_str().cmp(name.as_os_str())
                }) {
                    env_vars.remove(existing_index);
                }
            }
        }
    }
    env_vars
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::build_sorted_env;
    use std::ffi::OsString;

    fn pair(name: &str, value: &str) -> (OsString, OsString) {
        (OsString::from(name), OsString::from(value))
    }

    fn set(name: &str, value: &str) -> (OsString, Option<OsString>) {
        (OsString::from(name), Some(OsString::from(value)))
    }

    fn unset(name: &str) -> (OsString, Option<OsString>) {
        (OsString::from(name), None)
    }

    #[test]
    fn build_sorted_env_keeps_last_duplicate_and_applies_overrides_and_removals() {
        let env_vars = build_sorted_env(
            vec![
                pair("PATH", "/usr/bin"),
                pair("ALPHA", "first"),
                pair("BETA", "one"),
                pair("ALPHA", "second"),
            ],
            vec![
                set("ZETA", "tail"),
                set("BETA", "two"),
                unset("ALPHA"),
                unset("MISSING"),
                set("GAMMA", "mid"),
                set("ALPHA", "restored"),
            ],
        );
        assert_eq!(
            env_vars,
            vec![
                pair("ALPHA", "restored"),
                pair("BETA", "two"),
                pair("GAMMA", "mid"),
                pair("PATH", "/usr/bin"),
                pair("ZETA", "tail"),
            ]
        );
    }

    #[test]
    fn build_sorted_env_handles_cleared_environment() {
        let env_vars = build_sorted_env(
            std::iter::empty(),
            vec![set("B", "2"), set("A", "1"), unset("B"), set("C", "3")],
        );
        assert_eq!(env_vars, vec![pair("A", "1"), pair("C", "3")]);
    }

    #[test]
    fn launch_spec_build_rejects_empty_or_equals_in_environment_name() {
        use super::{LinuxLaunchSpec, LinuxStreamDisposition};
        use std::{ffi::OsStr, io};

        let limits = [(libc::RLIMIT_CPU as libc::c_int, 1, 1); 5];
        let valid = LinuxLaunchSpec::build(
            OsStr::new("/bin/true"),
            Vec::new(),
            vec![set("OK_KEY", "a=b")],
            true,
            None,
            LinuxStreamDisposition::Null,
            LinuxStreamDisposition::Null,
            LinuxStreamDisposition::Null,
            false,
            limits,
            Vec::new(),
            None,
        )
        .expect("valid environment entry should build");
        assert_eq!(valid.envp.len(), 1);
        assert_eq!(valid.envp[0].as_bytes(), b"OK_KEY=a=b");

        for invalid_name in ["", "FORGED=KEY"] {
            assert!(matches!(
                LinuxLaunchSpec::build(
                    OsStr::new("/bin/true"),
                    Vec::new(),
                    vec![set(invalid_name, "value")],
                    true,
                    None,
                    LinuxStreamDisposition::Null,
                    LinuxStreamDisposition::Null,
                    LinuxStreamDisposition::Null,
                    false,
                    limits,
                    Vec::new(),
                    None,
                ),
                Err(error) if error.kind() == io::ErrorKind::InvalidInput
            ));
        }
    }
}
