/*
Run a native test executable over a private filesystem created for that invocation
(wiki/spec/build/testing.md#group-configuration-and-authority).

On Linux the kernel supplies it: the child enters a new user and mount
namespace, mounts an empty tmpfs (`size=64m`, root `0755`) and makes it its
root, installs any declared initial files, then executes the test from a descriptor
opened beforehand. A private descriptor retains the mount for declared output reads. The test's
ordinary filesystem calls therefore reach only that tmpfs, which disappears
with the namespace, and no host path, absolute or relative, is reachable.

The child is root only inside its namespace, and gives up every capability
before it executes the test, so owner permission bits bind it as they bind an
ordinary user; umask is 022. The interpreter's private namespace
(`native_provider_runtime::PrivateLinuxFilesystem`) follows the same rules, so
both engines observe one filesystem behavior.

On Linux, the bounded trampoline executes this setup inside the low-RSS forked
child right before `execveat` so `wait4` `ru_maxrss` never inherits the parent's
RSS. Everything between fork and exec uses raw system calls on memory prepared
before the fork. A host that cannot create the namespace (no unprivileged user
namespaces, or not Linux) reports the native engine unavailable; it never falls
back to the host's filesystem.
*/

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
    pub(crate) seccomp_filter: Vec<libc::sock_filter>,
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
        Vec::new()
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
