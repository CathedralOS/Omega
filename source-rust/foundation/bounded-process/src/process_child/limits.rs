// Unix `setrlimit` ceiling calculation and `pre_exec` installation for bounded children.

#[cfg(not(target_os = "linux"))]
use std::io;
#[cfg(not(target_os = "linux"))]
use std::process::Command;

use crate::BoundedProcessLimits;

#[cfg(target_os = "linux")]
pub(crate) fn linux_rlimits(limits: BoundedProcessLimits) -> [(libc::c_int, u64, u64); 5] {
    let pair = |resource: rustix::process::Resource, ceiling: u64| {
        let limit = intersect_limit(rustix::process::getrlimit(resource), ceiling);
        (
            limit.current.unwrap_or(ceiling),
            limit.maximum.unwrap_or(ceiling),
        )
    };
    let (core_cur, core_max) = pair(rustix::process::Resource::Core, 0);
    let (cpu_cur, cpu_max) = pair(rustix::process::Resource::Cpu, limits.cpu_seconds);
    let (as_cur, as_max) = pair(rustix::process::Resource::As, limits.address_space_bytes);
    let (fsize_cur, fsize_max) = pair(rustix::process::Resource::Fsize, limits.file_size_bytes);
    let (nofile_cur, nofile_max) = pair(rustix::process::Resource::Nofile, limits.open_files);
    [
        (libc::RLIMIT_CORE as libc::c_int, core_cur, core_max),
        (libc::RLIMIT_CPU as libc::c_int, cpu_cur, cpu_max),
        (libc::RLIMIT_AS as libc::c_int, as_cur, as_max),
        (libc::RLIMIT_FSIZE as libc::c_int, fsize_cur, fsize_max),
        (libc::RLIMIT_NOFILE as libc::c_int, nofile_cur, nofile_max),
    ]
}

#[cfg(all(unix, not(target_os = "linux")))]
pub(crate) fn configure_child_resource_limits(
    command: &mut Command,
    limits: BoundedProcessLimits,
) -> io::Result<()> {
    use std::os::unix::process::CommandExt;

    // SAFETY: the pre-exec closure performs only fixed `setrlimit` syscalls and
    // captures no references. The limits are inherited by the complete helper
    // process tree after exec.
    unsafe {
        command.pre_exec(move || {
            set_limit(rustix::process::Resource::Core, 0)?;
            set_limit(rustix::process::Resource::Cpu, limits.cpu_seconds)?;
            set_limit(rustix::process::Resource::Fsize, limits.file_size_bytes)?;
            set_limit(rustix::process::Resource::Nofile, limits.open_files)
        });
    }
    Ok(())
}

#[cfg(not(unix))]
pub(crate) fn configure_child_resource_limits(
    _command: &mut Command,
    _limits: BoundedProcessLimits,
) -> io::Result<()> {
    Ok(())
}

#[cfg(all(unix, not(target_os = "linux")))]
fn set_limit(resource: rustix::process::Resource, value: u64) -> io::Result<()> {
    let limit = intersect_limit(rustix::process::getrlimit(resource), value);
    rustix::process::setrlimit(resource, limit).map_err(io::Error::from)
}

// Intersect both hard and soft limits with the parent's inherited `Rlimit` so
// a child never attempts to raise a hard limit (which fails with `EPERM`) and
// never loosens an already-stricter host ceiling.
#[cfg(unix)]
pub(crate) fn intersect_limit(
    inherited: rustix::process::Rlimit,
    ceiling: u64,
) -> rustix::process::Rlimit {
    let maximum = inherited
        .maximum
        .map_or(ceiling, |limit| limit.min(ceiling));
    let current = inherited
        .current
        .map_or(maximum, |limit| limit.min(maximum));
    rustix::process::Rlimit {
        current: Some(current),
        maximum: Some(maximum),
    }
}
