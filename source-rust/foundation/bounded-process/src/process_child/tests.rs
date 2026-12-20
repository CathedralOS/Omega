// Unix unit tests for `process_child`: `Rlimit` intersection, stream validation,
// container termination/reaping invariants, drop cleanup, and `ToolCommandChild`.

use super::BoundedProcessChild;
use crate::{BoundedProcessLimits, BoundedProcessPrepared};
use std::path::Path;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[test]
fn configured_resource_ceilings_never_loosen_inherited_limits() {
    use super::limits::intersect_limit;
    use rustix::process::Rlimit;

    assert_eq!(
        intersect_limit(
            Rlimit {
                current: Some(64),
                maximum: Some(1_024),
            },
            256,
        ),
        Rlimit {
            current: Some(64),
            maximum: Some(256),
        }
    );
    assert_eq!(
        intersect_limit(
            Rlimit {
                current: Some(64),
                maximum: Some(64),
            },
            256,
        ),
        Rlimit {
            current: Some(64),
            maximum: Some(64),
        }
    );
    assert_eq!(
        intersect_limit(
            Rlimit {
                current: None,
                maximum: None,
            },
            256,
        ),
        Rlimit {
            current: Some(256),
            maximum: Some(256),
        }
    );
}

fn limits() -> BoundedProcessLimits {
    BoundedProcessLimits::new(
        120,
        8 * 1024 * 1024 * 1024,
        1024 * 1024 * 1024,
        256,
        16,
        2 * 1024 * 1024 * 1024,
        4 * 1024 * 1024 * 1024,
    )
}

fn prepared(executable: &Path) -> BoundedProcessPrepared {
    let mut command = Command::new(executable);
    command.current_dir(
        std::env::temp_dir()
            .canonicalize()
            .expect("canonical temporary root"),
    );
    BoundedProcessPrepared::new(command, limits(), "test bounded process")
        .expect("prepare bounded process")
}

#[test]
fn preparation_rejects_inconsistent_resource_limits() {
    let executable = Path::new("/usr/bin/true")
        .canonicalize()
        .expect("canonical true executable");
    let mut invalid = limits();
    invalid.cpu_seconds = 0;
    let error =
        BoundedProcessPrepared::new(Command::new(executable), invalid, "test bounded process")
            .expect_err("zero CPU ceiling must be rejected");
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput);
}

#[test]
fn spawn_rejects_implicit_inherited_standard_streams() {
    let executable = Path::new("/usr/bin/true")
        .canonicalize()
        .expect("canonical true executable");
    let prepared = prepared(&executable);

    let error = BoundedProcessChild::spawn(prepared)
        .err()
        .expect("implicit standard streams must be rejected");
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput);
    assert!(error.to_string().contains("explicitly null or piped"));
}

#[test]
fn completion_requires_process_container_closure_and_reaping() {
    let executable = Path::new("/usr/bin/true")
        .canonicalize()
        .expect("canonical true executable");
    let mut prepared = prepared(&executable);
    prepared.stdin_null().stdout_null().stderr_null();
    let mut child = BoundedProcessChild::spawn(prepared).expect("spawn prepared execution");
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if let Some(status) = child.try_wait().expect("poll prepared execution") {
            break status;
        }
        assert!(Instant::now() < deadline, "prepared execution timed out");
        std::thread::sleep(Duration::from_millis(5));
    };
    assert!(status.success());
    child.terminate().expect("close process container");
    child.try_wait().expect("confirm reaped execution");
    let completion = child.finish().expect("finish execution");
    assert!(completion.status().success());
}

#[test]
fn unfinished_execution_cannot_finish() {
    let executable = Path::new("/usr/bin/true")
        .canonicalize()
        .expect("canonical true executable");
    let mut prepared = prepared(&executable);
    prepared.stdin_null().stdout_null().stderr_null();
    let mut child = BoundedProcessChild::spawn(prepared).expect("spawn prepared execution");
    while child.try_wait().expect("poll prepared execution").is_none() {
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(child.finish().is_err());
}

#[test]
fn dropping_execution_kills_descendants_remaining_in_the_process_group() {
    let (test_root, marker, shell) = cleanup_probe_tree("omega-bounded-tree-cleanup");
    let mut prepared = prepared(&shell);
    prepared
        .args([
            "-c",
            "(sleep 1; printf escaped > \"$1\") & wait",
            "omega-bounded-cleanup",
        ])
        .arg(&marker)
        .stdin_null()
        .stdout_null()
        .stderr_null();

    let child = BoundedProcessChild::spawn(prepared).expect("spawn cleanup execution");
    std::thread::sleep(Duration::from_millis(100));
    drop(child);
    std::thread::sleep(Duration::from_millis(1100));

    assert!(
        !marker.exists(),
        "descendant survived process-group cleanup"
    );
    std::fs::remove_dir_all(test_root).expect("remove cleanup root");
}

#[cfg(unix)]
#[test]
fn terminate_closes_a_group_whose_primary_already_exited() {
    let executable = Path::new("/bin/cat")
        .canonicalize()
        .expect("canonical cat executable");
    let mut prepared = prepared(&executable);
    prepared.stdin_null().stdout_null().stderr_null();
    let mut child = BoundedProcessChild::spawn(prepared).expect("spawn prepared execution");
    std::thread::sleep(Duration::from_millis(200));
    child
        .terminate()
        .expect("an exited primary is not a live process this caller cannot signal");
    while child.try_wait().expect("poll prepared execution").is_none() {
        std::thread::sleep(Duration::from_millis(5));
    }
    let completion = child
        .finish()
        .expect("closed and reaped execution completes");
    assert!(completion.status().success());
}

#[cfg(unix)]
#[test]
fn terminate_still_kills_descendants_after_the_primary_exited() {
    let (test_root, marker, shell) = cleanup_probe_tree("omega-bounded-exited-primary-cleanup");
    let mut prepared = prepared(&shell);
    prepared
        .args([
            "-c",
            "(sleep 1; printf escaped > \"$1\") & exit 0",
            "omega-bounded-exited-primary",
        ])
        .arg(&marker)
        .stdin_null()
        .stdout_null()
        .stderr_null();

    let mut child = BoundedProcessChild::spawn(prepared).expect("spawn cleanup execution");
    std::thread::sleep(Duration::from_millis(200));
    child
        .terminate()
        .expect("descendants of an exited primary are still terminated");
    while child.try_wait().expect("poll cleanup execution").is_none() {
        std::thread::sleep(Duration::from_millis(5));
    }
    std::thread::sleep(Duration::from_millis(1100));
    assert!(
        !marker.exists(),
        "descendant survived process-group cleanup after the primary exited"
    );
    std::fs::remove_dir_all(test_root).expect("remove cleanup root");
}

fn cleanup_probe_tree(root_name: &str) -> (PathBuf, PathBuf, PathBuf) {
    let test_root = std::env::temp_dir().join(format!("{root_name}-{}", std::process::id()));
    std::fs::create_dir_all(&test_root).expect("create cleanup root");
    let test_root = test_root.canonicalize().expect("canonical cleanup root");
    let marker = test_root.join("escaped-descendant");
    let shell = Path::new("/bin/sh")
        .canonicalize()
        .expect("canonical shell executable");
    (test_root, marker, shell)
}

#[test]
fn tooling_file_streams_keep_primary_status_and_close_descendants() {
    let (root, marker, shell) = cleanup_probe_tree("omega-tool-command-files");
    let output = root.join("stdout");
    let errors = root.join("stderr");
    let mut command = Command::new(shell);
    command
        .args([
            "-c",
            "printf output; printf error >&2; (sleep 1; printf escaped > \"$1\") & exit 23",
            "tool-command",
        ])
        .arg(&marker)
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&output).unwrap())
        .stderr(std::fs::File::create(&errors).unwrap());
    let mut child = crate::ToolCommandChild::spawn(&mut command).unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        assert!(Instant::now() < deadline);
        std::thread::sleep(Duration::from_millis(5));
    };
    assert_eq!(status.code(), Some(23));
    child.terminate().unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(23));
    assert_eq!(child.finish().unwrap().status().code(), Some(23));
    assert_eq!(std::fs::read_to_string(output).unwrap(), "output");
    assert_eq!(std::fs::read_to_string(errors).unwrap(), "error");
    std::thread::sleep(Duration::from_millis(1100));
    assert!(!marker.exists(), "tool descendant escaped shared owner");
    drop(command);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn terminate_is_idempotent_and_observed_reap_drop_skips_rewait() {
    let executable = Path::new("/usr/bin/true")
        .canonicalize()
        .expect("canonical true executable");

    // Reap via `observe_resources` (`wait4` on non-Linux Unix), call `terminate()` twice
    // to confirm idempotency, then drop without calling `finish()`.
    let mut prepared_closed = prepared(&executable);
    prepared_closed
        .stdin_null()
        .stdout_null()
        .stderr_null()
        .observe_resources();
    let mut child = BoundedProcessChild::spawn(prepared_closed).expect("spawn observed child");
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Some(status) = child.try_wait().expect("poll observed child") {
            assert!(status.success());
            break;
        }
        assert!(Instant::now() < deadline, "observed child timed out");
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(child.resource_usage.is_some());
    child.terminate().expect("first terminate succeeds");
    assert!(child.container_closed);
    child
        .terminate()
        .expect("repeated terminate is an idempotent no-op");
    drop(child);

    // Reap via `observe_resources`, attempt `finish()` before `terminate()` (must fail),
    // and ensure the resulting drop closes the container without re-waiting the reaped PID.
    let mut prepared_unclosed = prepared(&executable);
    prepared_unclosed
        .stdin_null()
        .stdout_null()
        .stderr_null()
        .observe_resources();
    let mut unclosed =
        BoundedProcessChild::spawn(prepared_unclosed).expect("spawn second observed child");
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Some(status) = unclosed.try_wait().expect("poll second observed child") {
            assert!(status.success());
            break;
        }
        assert!(Instant::now() < deadline, "second observed child timed out");
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(unclosed.finish().is_err());
}

#[test]
fn process_group_id_validation_rejects_zero_and_overflow_values() {
    use super::validate_process_group_id;

    assert_eq!(validate_process_group_id(1).unwrap(), 1);
    assert_eq!(validate_process_group_id(42).unwrap(), 42);
    assert_eq!(
        validate_process_group_id(i32::MAX as u32).unwrap(),
        i32::MAX
    );

    assert_eq!(
        validate_process_group_id(0).unwrap_err().kind(),
        std::io::ErrorKind::InvalidInput
    );
    assert_eq!(
        validate_process_group_id((i32::MAX as u32) + 1)
            .unwrap_err()
            .kind(),
        std::io::ErrorKind::InvalidInput
    );
    assert_eq!(
        validate_process_group_id(u32::MAX).unwrap_err().kind(),
        std::io::ErrorKind::InvalidInput
    );
}
