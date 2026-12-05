// Tests verifying that `WindowsJobChild` reaches `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO`
// on both normal exit and forced job termination, and that `observe_abnormal_exit`
// distinguishes normal `ExitProcess` codes (including `0xC000_0005`) from
// unhandled exceptions.

use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::super::WindowsJobChild;
use super::support::{test_limits, wait_bounded, worker_command};
use crate::{BoundedProcessChild, BoundedProcessLimits, BoundedProcessPrepared};

#[test]
fn job_reaches_active_process_zero_after_normal_exit() {
    let mut command = Command::new("cmd.exe");
    command
        .args(["/D", "/S", "/C", "exit /b 0"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let limits = test_limits(4, 512, 1024, Duration::from_secs(30));
    let mut child =
        WindowsJobChild::spawn_with_config(command, limits, false).expect("spawn contained child");
    assert!(wait_bounded(&mut child, Duration::from_secs(5)).success());
}

#[test]
fn job_termination_reaches_active_process_zero() {
    let mut command = Command::new("cmd.exe");
    command
        .args(["/D", "/S", "/C", "ping -n 30 127.0.0.1 >nul"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let limits = test_limits(4, 512, 1024, Duration::from_secs(30));
    let mut child =
        WindowsJobChild::spawn_with_config(command, limits, false).expect("spawn contained child");
    child.kill().expect("terminate complete Windows Job");
    assert!(!wait_bounded(&mut child, Duration::from_secs(5)).success());
}

fn run_observed_worker(mode: &str, value: &str) -> crate::BoundedProcessCompletion {
    let limits = BoundedProcessLimits::new(30, 1 << 30, 64 << 20, 64, 16, 1 << 30, 1 << 30);
    let mut prepared = BoundedProcessPrepared::new(
        worker_command(mode, value),
        limits,
        "observed Windows worker",
    )
    .expect("prepare observed worker");
    prepared
        .stdin_null()
        .stdout_null()
        .stderr_null()
        .observe_abnormal_exit();
    let mut child = BoundedProcessChild::spawn(prepared).expect("spawn observed worker");
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if child.try_wait().expect("poll observed worker").is_some() {
            break;
        }
        assert!(Instant::now() < deadline, "observed worker timed out");
        std::thread::sleep(Duration::from_millis(5));
    }
    child.terminate().expect("close observed worker container");
    child.finish().expect("finish observed worker")
}

#[test]
fn observed_normal_exit_preserves_full_u32_status_including_ntstatus_values() {
    for expected in [0xC000_0005_u32, u32::MAX] {
        let completed = run_observed_worker("exit-u32", &format!("0x{expected:08X}"));
        assert!(completed.limits_reached().is_empty());
        assert!(!completed.status().abnormal_termination());
        assert_eq!(completed.status().code_u32(), Some(expected));
    }
}

#[test]
fn observed_handled_exception_then_normal_exit_is_not_abnormal() {
    let completed = run_observed_worker("caught-panic-then-exit-u32", "0xC0000005");
    assert!(completed.limits_reached().is_empty());
    assert!(!completed.status().abnormal_termination());
    assert_eq!(completed.status().code_u32(), Some(0xC000_0005));
}

#[test]
fn observed_unhandled_exceptions_and_abort_report_abnormal_termination() {
    for mode in ["raise-access-violation", "null-deref", "abort"] {
        let completed = run_observed_worker(mode, "");
        assert!(
            completed.status().abnormal_termination(),
            "mode `{mode}` must be observed as abnormal termination"
        );
        assert!(!completed.status().success());
    }
}
