// Opt-in kernel resource-usage collection (`wait4` on Unix, Win32 process
// counters on Windows) for `process_child`.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessResourceUsage {
    pub provider: &'static str,
    pub scope: &'static str,
    pub user_cpu_ns: Option<u64>,   // Nanoseconds of user-mode CPU time.
    pub system_cpu_ns: Option<u64>, // Nanoseconds of kernel-mode CPU time.
    pub peak_resident_bytes: Option<u64>, // Peak RSS (Unix `ru_maxrss`, normalized to bytes) or Windows peak working set.
    pub minor_page_faults: Option<u64>,
    pub major_page_faults: Option<u64>,
    pub total_page_faults: Option<u64>,
    pub cpu_cycles: Option<u64>,
    pub error: Option<String>,
}

impl ProcessResourceUsage {
    pub fn unavailable(reason: impl Into<String>) -> Self {
        Self {
            provider: "unavailable",
            scope: "unavailable",
            user_cpu_ns: None,
            system_cpu_ns: None,
            peak_resident_bytes: None,
            minor_page_faults: None,
            major_page_faults: None,
            total_page_faults: None,
            cpu_cycles: None,
            error: Some(reason.into()),
        }
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
pub(super) fn try_wait_with_usage(
    process_id: u32,
) -> std::io::Result<Option<(std::process::ExitStatus, ProcessResourceUsage)>> {
    use std::os::unix::process::ExitStatusExt;
    let process_id = super::validate_process_group_id(process_id)?;
    let mut status = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::uninit();
    // SAFETY: `process_id` is validated positive (`> 0`) so `wait4` targets this exact
    // child rather than the caller's process group or an arbitrary child. Both
    // output pointers are valid; rusage is read only when wait4 reports
    // `waited == pid`.
    let waited = unsafe { libc::wait4(process_id, &mut status, libc::WNOHANG, usage.as_mut_ptr()) };
    if waited == 0 {
        return Ok(None);
    }
    if waited < 0 {
        let error = std::io::Error::last_os_error();
        if error.kind() == std::io::ErrorKind::Interrupted {
            return Ok(None);
        }
        return Err(error);
    }
    if waited != process_id {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "wait4 reported a different child process id",
        ));
    }
    // SAFETY: successful wait4 initialized the complete resource structure.
    let usage = unsafe { usage.assume_init() };
    Ok(Some((
        std::process::ExitStatus::from_raw(status),
        from_rusage(usage),
    )))
}

// @Volatile: the 144-byte `rusage` buffer size is hardcoded in
// `src/linux_trampoline/main.rs` and `src/process_child/linux_spawn.rs`.
#[cfg(target_os = "linux")]
const _: () = assert!(std::mem::size_of::<libc::rusage>() == 144);

#[cfg(target_os = "linux")]
pub(super) fn from_raw_rusage_bytes(bytes: &[u8; 144]) -> ProcessResourceUsage {
    // SAFETY: `[u8; 144]` matches `libc::rusage`'s exact size (asserted above)
    // and was written directly by `wait4` in the Linux spawn trampoline.
    let usage = unsafe { std::ptr::read_unaligned(bytes.as_ptr().cast::<libc::rusage>()) };
    from_rusage(usage)
}

#[cfg(unix)]
pub(super) fn from_rusage(usage: libc::rusage) -> ProcessResourceUsage {
    let nanoseconds = |time: libc::timeval| {
        u64::try_from(time.tv_sec)
            .ok()?
            .checked_mul(1_000_000_000)?
            .checked_add(u64::try_from(time.tv_usec).ok()?.checked_mul(1000)?)
    };
    // macOS reports `ru_maxrss` in bytes; Linux and BSD report KiB.
    #[cfg(target_os = "macos")]
    let rss_multiplier = 1;
    #[cfg(not(target_os = "macos"))]
    let rss_multiplier = 1024;
    ProcessResourceUsage {
        provider: "wait4_rusage",
        scope: "exact child; includes reaped descendant usage as defined by the OS",
        user_cpu_ns: nanoseconds(usage.ru_utime),
        system_cpu_ns: nanoseconds(usage.ru_stime),
        peak_resident_bytes: u64::try_from(usage.ru_maxrss)
            .ok()
            .and_then(|rss| rss.checked_mul(rss_multiplier)),
        minor_page_faults: u64::try_from(usage.ru_minflt).ok(),
        major_page_faults: u64::try_from(usage.ru_majflt).ok(),
        total_page_faults: None,
        cpu_cycles: None,
        error: None,
    }
}

#[cfg(windows)]
pub(super) fn windows_usage(
    process: windows_sys::Win32::Foundation::HANDLE,
) -> ProcessResourceUsage {
    use windows_sys::Win32::Foundation::FILETIME;
    use windows_sys::Win32::System::ProcessStatus::{
        GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS,
    };
    use windows_sys::Win32::System::Threading::GetProcessTimes;
    use windows_sys::Win32::System::WindowsProgramming::QueryProcessCycleTime;
    let mut result = ProcessResourceUsage::unavailable("kernel observations were not collected");
    result.provider = "Win32_GetProcessTimes_GetProcessMemoryInfo_QueryProcessCycleTime";
    result.scope = "primary process only; excludes descendants";
    result.error = None;
    let mut creation = FILETIME::default();
    let mut exit = FILETIME::default();
    let mut kernel = FILETIME::default();
    let mut user = FILETIME::default();
    // SAFETY: the child owns a live process handle through completion. Each
    // API receives writable, correctly sized output storage and no aliases.
    if unsafe { GetProcessTimes(process, &mut creation, &mut exit, &mut kernel, &mut user) } != 0 {
        // Win32 `FILETIME` counts 100-nanosecond intervals.
        let nanoseconds = |time: FILETIME| {
            ((u64::from(time.dwHighDateTime) << 32) | u64::from(time.dwLowDateTime))
                .checked_mul(100)
        };
        result.user_cpu_ns = nanoseconds(user);
        result.system_cpu_ns = nanoseconds(kernel);
    } else {
        result.error = Some(format!(
            "GetProcessTimes: {}",
            std::io::Error::last_os_error()
        ));
    }
    let mut memory = PROCESS_MEMORY_COUNTERS {
        cb: std::mem::size_of::<PROCESS_MEMORY_COUNTERS>() as u32,
        ..Default::default()
    };
    // SAFETY: memory.cb matches the pointed-to initialized structure.
    if unsafe { GetProcessMemoryInfo(process, &mut memory, memory.cb) } != 0 {
        result.peak_resident_bytes = u64::try_from(memory.PeakWorkingSetSize).ok();
        result.total_page_faults = Some(u64::from(memory.PageFaultCount));
    } else {
        result.error = Some(format!(
            "GetProcessMemoryInfo: {}",
            std::io::Error::last_os_error()
        ));
    }
    let mut cycles = 0;
    // SAFETY: cycles is a writable u64 and process is still owned.
    if unsafe { QueryProcessCycleTime(process, &mut cycles) } != 0 {
        result.cpu_cycles = Some(cycles);
    } else {
        result.error = Some(format!(
            "QueryProcessCycleTime: {}",
            std::io::Error::last_os_error()
        ));
    }
    result
}

#[cfg(all(test, unix, not(target_os = "linux")))]
mod tests {
    use super::try_wait_with_usage;
    use std::io;

    #[test]
    fn try_wait_with_usage_rejects_zero_and_out_of_range_pids() {
        for invalid_process_id in [0u32, u32::MAX] {
            let error = try_wait_with_usage(invalid_process_id)
                .expect_err("non-positive or overflowing pid must be rejected before wait4");
            assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        }
    }
}
