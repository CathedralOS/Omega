// Shared helpers and subprocess launcher for Windows Job Object tests.

use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use super::super::WindowsJobChild;
use super::super::limits::WindowsJobLimits;
use crate::ProcessLimit;

pub(super) const WORKER_MODE: &str = "OMEGA_BOUNDED_PROCESS_WINDOWS_JOB_WORKER";
pub(super) const WORKER_VALUE: &str = "OMEGA_BOUNDED_PROCESS_WINDOWS_JOB_WORKER_VALUE";
pub(super) const WORKER_TEST: &str = "process_child::windows::tests::worker::job_limit_worker";
pub(super) const MIB: u64 = 1024 * 1024;
// Serializes heavy memory/CPU limit tests in `resource_limits.rs` so parallel
// test threads do not contend on host RAM or CPU time.
pub(super) static JOB_LIMIT_TEST_LOCK: Mutex<()> = Mutex::new(());

pub(super) fn wait_bounded(
    child: &mut WindowsJobChild,
    timeout: Duration,
) -> std::process::ExitStatus {
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().expect("query Windows Job completion") {
            return status;
        }
        assert!(
            Instant::now() < deadline,
            "Windows Job did not reach active-process zero"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
}

pub(super) fn test_limits(
    active_processes: u64,
    process_memory_mib: u64,
    aggregate_memory_mib: u64,
    aggregate_cpu: Duration,
) -> WindowsJobLimits {
    let aggregate_cpu_ticks = u64::try_from(aggregate_cpu.as_nanos() / u128::from(100_u64))
        .expect("test CPU limit fits Windows ticks");
    WindowsJobLimits {
        active_processes,
        process_memory_bytes: process_memory_mib * MIB,
        aggregate_memory_bytes: aggregate_memory_mib * MIB,
        aggregate_cpu_ticks,
    }
}

// Re-invokes the current test binary scoped to `job_limit_worker` on a single
// thread so child jobs run only the requested workload without extra harness
// threads or sibling tests.
pub(super) fn worker_command(mode: &str, value: &str) -> Command {
    let mut command = Command::new(std::env::current_exe().expect("resolve test executable"));
    command
        .args(["--exact", WORKER_TEST, "--test-threads=1"])
        .env(WORKER_MODE, mode)
        .env(WORKER_VALUE, value)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    command
}

pub(super) fn run_worker(
    mode: &str,
    value: &str,
    limits: WindowsJobLimits,
    timeout: Duration,
) -> (std::process::ExitStatus, Vec<ProcessLimit>) {
    let command = worker_command(mode, value);
    let mut child = WindowsJobChild::spawn_with_config(command, limits, false)
        .expect("spawn limited Windows Job worker");
    let status = wait_bounded(&mut child, timeout);
    (status, child.take_limit_events())
}
