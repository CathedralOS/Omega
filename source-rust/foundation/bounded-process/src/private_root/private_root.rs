// Linux private tmpfs root setup for isolated native test and reviewed-program
// invocations.
//
// On Linux, the kernel supplies the private filesystem: inside the low-RSS
// trampoline's forked child, we enter a new user and mount namespace, mount an
// empty tmpfs (`size=64m`, root `0755`) and `chroot` into it, materialize any
// declared initial directories and files (bind-remounting protected inputs
// read-only for reviewed programs), hand a `O_PATH` root descriptor back over
// a Unix datagram socket when declared outputs are requested, drop all
// capabilities (`SECBIT_*`, `NO_NEW_PRIVS`, bounding set, `capset`), optionally
// install the classic BPF seccomp allowlist (`program_syscalls::filter`), and
// execute the pre-opened target binary via `execveat(..., AT_EMPTY_PATH)`.
// Every step between fork and exec uses raw syscalls on memory prepared here
// before spawn so `wait4` `ru_maxrss` never inherits the parent's RSS.

// Scope boundary: this module never falls back to the host filesystem. A host
// that is not Linux, lacks unprivileged user namespaces, or runs an
// unsupported seccomp architecture reports `Unsupported` and fails closed.

// Provenance: governed by
// `wiki/spec/build/testing.md#group-configuration-and-authority`. The
// interpreter's private namespace (`native_provider_runtime::PrivateLinuxFilesystem`)
// mirrors these same mount, umask (`022`), and capability-drop rules so native
// and Psi executions observe identical filesystem behavior.

mod observations;
#[cfg(target_os = "linux")]
pub(crate) mod program_syscalls;
pub(crate) use observations::Setup;
pub use observations::{PrivateFilesystemFiles, PrivateFilesystemOutputs};

/// The invoking host decides whether to supply an ordinary test filesystem
/// or the stricter reviewed-program boundary (including its admission probe).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrivateFilesystemPurpose {
    NativeTest,
    ReviewedProgram,
    ProgramAdmissionProbe,
}
use std::io;
#[cfg(not(target_os = "linux"))]
use std::process::Command;

#[cfg(not(target_os = "linux"))]
pub(crate) fn install(_: &mut Command, _: Setup) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "this host cannot supply the private test filesystem",
    ))
}

#[cfg(target_os = "linux")]
pub(crate) struct LinuxPrivateRoot {
    pub(crate) purpose: PrivateFilesystemPurpose,
    pub(crate) image: std::fs::File,
    pub(crate) mount_point: std::ffi::CString,
    pub(crate) uid_map: std::ffi::CString,
    pub(crate) gid_map: std::ffi::CString,
    pub(crate) directories: Vec<std::ffi::CString>,
    pub(crate) files: Vec<(std::ffi::CString, std::sync::Arc<[u8]>, bool)>,
    pub(crate) sender: Option<std::os::unix::net::UnixDatagram>,
    pub(crate) seccomp_filter: &'static [libc::sock_filter],
}

#[cfg(target_os = "linux")]
pub(crate) fn prepare_linux(
    program: &std::ffi::OsStr,
    setup: Setup,
) -> io::Result<(LinuxPrivateRoot, std::ffi::OsString)> {
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;

    let image = std::fs::File::open(program)?;
    let mount_point = std::path::absolute(&setup.scratch)?.join("private-root");
    std::fs::create_dir(&mount_point)?;

    let argv0 = if setup.purpose != PrivateFilesystemPurpose::NativeTest {
        std::ffi::OsStr::new("program").to_owned()
    } else {
        program.to_owned()
    };

    // SAFETY: identity queries take no arguments and cannot fail.
    let uid_map = CString::new(format!("0 {} 1", unsafe { libc::geteuid() }))?;
    let gid_map = CString::new(format!("0 {} 1", unsafe { libc::getegid() }))?;
    let mount_point = CString::new(mount_point.as_os_str().as_bytes())?;
    let seccomp_filter = if setup.purpose != PrivateFilesystemPurpose::NativeTest {
        if !matches!(std::env::consts::ARCH, "x86_64" | "aarch64") {
            return Err(io::ErrorKind::Unsupported.into());
        }
        program_syscalls::filter()
    } else {
        &[]
    };

    Ok((
        LinuxPrivateRoot {
            purpose: setup.purpose,
            image,
            mount_point,
            uid_map,
            gid_map,
            directories: setup.contents.directories,
            files: setup.contents.files,
            sender: setup.contents.sender,
            seccomp_filter,
        },
        argv0,
    ))
}
