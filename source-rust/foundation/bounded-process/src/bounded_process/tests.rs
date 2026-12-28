// Unix integration tests for `bounded_process`: duplex I/O, capture ceilings,
// timeout process-group cleanup, Linux trampoline RSS isolation, and descriptor retention.

#![cfg(unix)]

#[cfg(target_os = "linux")]
use super::run_bounded_process_truncating;
use super::{
    BoundedCaptureBudget, BoundedCaptureLimits, BoundedProcessInput, BoundedProcessRunError,
    BoundedProcessStream, run_bounded_process,
};
use crate::{BoundedProcessLimits, BoundedProcessPrepared};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

fn process_limits() -> BoundedProcessLimits {
    BoundedProcessLimits::new(
        30,
        1024 * 1024 * 1024,
        64 * 1024 * 1024,
        64,
        8,
        512 * 1024 * 1024,
        768 * 1024 * 1024,
    )
}

fn capture_limits(
    stdout_bytes: usize,
    stderr_bytes: usize,
    timeout: Duration,
) -> BoundedCaptureLimits {
    BoundedCaptureLimits::new(
        stdout_bytes,
        stderr_bytes,
        timeout,
        Duration::from_millis(500),
        Duration::from_millis(5),
    )
}

fn shell(script: &str) -> BoundedProcessPrepared {
    let shell = Path::new("/bin/sh")
        .canonicalize()
        .expect("canonical test shell");
    let mut command = Command::new(shell);
    command.arg("-c").arg(script);
    BoundedProcessPrepared::new(command, process_limits(), "test bounded process")
        .expect("prepare test process")
}

#[test]
fn transfers_input_and_drains_both_output_streams() {
    let output = run_bounded_process(
        shell("read value; printf '%s' \"$value\"; printf err >&2"),
        BoundedProcessInput::Bytes(b"input\n".to_vec()),
        capture_limits(16, 16, Duration::from_secs(5)),
        BoundedCaptureBudget::new(32),
    )
    .expect("bounded duplex execution succeeds");
    assert!(output.status.success());
    assert_eq!(output.stdout, b"input");
    assert_eq!(output.stderr, b"err");
}

#[test]
fn a_child_asked_for_private_files_creates_them_whatever_umask_the_parent_has() {
    // The child reports the mask it runs with; without `create_private_files`
    // it would inherit the test runner's, commonly 022 or 002.
    let mut prepared = shell("umask");
    prepared.create_private_files();
    let output = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(16, 16, Duration::from_secs(5)),
        BoundedCaptureBudget::new(32),
    )
    .expect("bounded umask report succeeds");
    assert!(output.status.success());
    assert_eq!(output.stdout, b"0077\n");
}

#[cfg(target_os = "linux")]
#[test]
fn a_private_image_that_never_starts_has_no_guest_result() {
    let scratch =
        std::env::temp_dir().join(format!("omega-private-unstarted-{}", std::process::id()));
    std::fs::create_dir(&scratch).unwrap();
    let image = scratch.join("not-an-executable");
    std::fs::write(&image, b"").unwrap();
    let mut prepared =
        BoundedProcessPrepared::new(Command::new(image), process_limits(), "private test").unwrap();
    prepared
        .use_private_filesystem(
            &scratch,
            Default::default(),
            crate::PrivateFilesystemPurpose::NativeTest,
        )
        .unwrap();
    let result = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(16, 16, Duration::from_secs(5)),
        BoundedCaptureBudget::new(32),
    );
    std::fs::remove_dir_all(scratch).unwrap();
    assert!(
        matches!(result, Err(BoundedProcessRunError::Spawn(_))),
        "{result:?}"
    );
}

#[test]
fn rejects_each_output_ceiling_and_the_shared_budget() {
    for (stream, redirect) in [
        (BoundedProcessStream::Stdout, ""),
        (BoundedProcessStream::Stderr, "1>&2"),
    ] {
        let error = run_bounded_process(
            shell(&format!("printf 12345 {redirect}")),
            BoundedProcessInput::Null,
            capture_limits(4, 4, Duration::from_secs(5)),
            BoundedCaptureBudget::new(16),
        )
        .expect_err("stream ceiling must reject");
        let expected = matches!(
            &error,
            BoundedProcessRunError::OutputOverflow { stream: actual, limit: 4 }
                if *actual == stream
        );
        let fail_closed_macos_cleanup =
            cfg!(target_os = "macos") && matches!(&error, BoundedProcessRunError::Cleanup(_));
        assert!(
            expected || fail_closed_macos_cleanup,
            "unexpected overflow error: {error:?}"
        );
    }

    let budget = BoundedCaptureBudget::new(7);
    let error = run_bounded_process(
        shell("printf 1234; printf 5678 >&2"),
        BoundedProcessInput::Null,
        capture_limits(4, 4, Duration::from_secs(5)),
        budget.clone(),
    )
    .expect_err("shared output budget must reject");
    let expected = matches!(
        &error,
        BoundedProcessRunError::AggregateOutputOverflow {
            ceiling: 7,
            attempted: 8
        }
    );
    let fail_closed_macos_cleanup =
        cfg!(target_os = "macos") && matches!(&error, BoundedProcessRunError::Cleanup(_));
    assert!(
        expected || fail_closed_macos_cleanup,
        "unexpected budget error: {error:?}"
    );
    assert!(budget.observed() <= budget.ceiling());
}

#[test]
fn timeout_terminates_the_owned_process_group() {
    let root = std::env::temp_dir().join(format!("omega-bounded-timeout-{}", std::process::id()));
    std::fs::create_dir_all(&root).expect("create timeout test root");
    let marker = root.join("survived");
    let mut prepared = shell("(sleep 0.75; printf survived > \"$MARKER\") & exec sleep 10");
    prepared.env("MARKER", &marker);
    let started = Instant::now();
    let error = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(16, 16, Duration::from_millis(500)),
        BoundedCaptureBudget::new(32),
    )
    .expect_err("deadline must reject");
    assert!(
        matches!(error, BoundedProcessRunError::TimedOut { .. }),
        "unexpected timeout failure: {error:?}"
    );
    assert!(started.elapsed() < Duration::from_secs(2));
    std::thread::sleep(Duration::from_millis(750));
    assert!(
        !marker.exists(),
        "descendant survived process-group cleanup"
    );
    std::fs::remove_dir_all(root).expect("remove timeout test root");
}

#[test]
fn completed_parent_closes_descendant_held_pipes() {
    let started = Instant::now();
    let output = run_bounded_process(
        shell("(sleep 10) &"),
        BoundedProcessInput::Null,
        capture_limits(16, 16, Duration::from_secs(2)),
        BoundedCaptureBudget::new(32),
    )
    .expect("natural parent exit still closes descendants");
    assert!(output.status.success());
    assert!(started.elapsed() < Duration::from_secs(1));
}

#[test]
fn output_overflow_of_an_already_exited_child_reports_the_overflow() {
    let error = run_bounded_process(
        shell("printf 0123456789"),
        BoundedProcessInput::Null,
        capture_limits(1, 16, Duration::from_secs(5)),
        BoundedCaptureBudget::new(64),
    )
    .expect_err("output exceeds its bound");
    assert!(
        matches!(
            error,
            BoundedProcessRunError::OutputOverflow {
                stream: BoundedProcessStream::Stdout,
                limit: 1,
            }
        ),
        "unexpected error: {error:?}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn child_peak_rss_does_not_inherit_large_parent_rss() {
    // Allocate and touch >= 128 MiB across every 4 KiB page in the test parent
    // so `mm->hiwater_rss` is at least 128 MiB across the child's full run.
    let mut parent_pages = vec![0u8; 128 * 1024 * 1024];
    for (page, byte) in parent_pages.iter_mut().step_by(4096).enumerate() {
        *byte = (page as u8).wrapping_add(1);
    }
    std::hint::black_box(&parent_pages);

    let executable = Path::new("/bin/true")
        .canonicalize()
        .expect("canonical true executable");
    let command = Command::new(executable);
    let prepared = BoundedProcessPrepared::new(command, process_limits(), "rss isolation test")
        .expect("prepare tiny child");
    let output = run_bounded_process_truncating(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(64, 64, Duration::from_secs(5)),
        BoundedCaptureBudget::new(128),
    )
    .expect("tiny child succeeds");
    assert!(output.status.success());

    let usage = output
        .resource_usage
        .as_ref()
        .expect("resource usage observed");
    let peak_rss_bytes = usage
        .peak_resident_bytes
        .expect("peak_resident_bytes collected on Linux");
    assert!(
        peak_rss_bytes > 0 && peak_rss_bytes < 32 * 1024 * 1024,
        "child peak_rss_bytes={peak_rss_bytes} inherited parent RSS"
    );
    assert_eq!(parent_pages[0], 1);
}

#[cfg(target_os = "linux")]
#[test]
fn retains_only_explicitly_retained_descriptors_at_their_exact_numbers() {
    use std::io::Read;
    use std::os::fd::{AsRawFd, OwnedFd};

    let (mut keep_read, keep_write) = std::os::unix::net::UnixStream::pair().unwrap();
    // Parallel tests can put this socket outside the single-digit range supported by dash.
    let keep_owned = rustix::io::fcntl_dupfd_cloexec(keep_write, 10).expect("duplicate socket");
    let keep_raw = keep_owned.as_raw_fd();

    // Open an unretained non-CLOEXEC ambient descriptor that must be closed across exec.
    let (ambient_reader, ambient_writer) = std::os::unix::net::UnixStream::pair().unwrap();
    let ambient_descriptor = ambient_writer.as_raw_fd();
    let ambient_owned_descriptor: OwnedFd = ambient_writer.into();
    // SAFETY: clearing FD_CLOEXEC on a valid descriptor we own.
    assert_eq!(
        unsafe { libc::fcntl(ambient_owned_descriptor.as_raw_fd(), libc::F_SETFD, 0) },
        0
    );

    let script = format!(
        "if [ -e /proc/self/fd/{ambient_descriptor} ]; then echo ambient_leaked; exit 1; fi; \
         printf retained >&{keep_raw}"
    );
    let mut command = Command::new(
        Path::new("/bin/bash")
            .canonicalize()
            .expect("canonical bash"),
    );
    command.args(["--noprofile", "--norc", "-c", &script]);
    let mut prepared =
        BoundedProcessPrepared::new(command, process_limits(), "descriptor retention")
            .expect("prepare descriptor test");
    let assigned = prepared.retain_descriptor(keep_owned).unwrap();
    assert_eq!(assigned, keep_raw);

    let output = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(64, 64, Duration::from_secs(5)),
        BoundedCaptureBudget::new(128),
    )
    .expect("descriptor retention test succeeds");
    assert!(
        output.status.success(),
        "stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    drop(ambient_owned_descriptor);
    drop(ambient_reader);

    let mut retained_bytes = Vec::new();
    keep_read.read_to_end(&mut retained_bytes).unwrap();
    assert_eq!(retained_bytes, b"retained");
}

#[test]
fn env_clear_does_not_leak_parent_environment() {
    assert!(std::env::var_os("PATH").is_some());
    let environment_binary = Path::new("/usr/bin/env")
        .canonicalize()
        .expect("canonical env");
    let mut command = Command::new(&environment_binary);
    command.env_clear().env("OMEGA_EXPLICIT_ENV", "1");
    let prepared =
        BoundedProcessPrepared::new(command, process_limits(), "env_clear test").unwrap();
    let output = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(256, 64, Duration::from_secs(5)),
        BoundedCaptureBudget::new(512),
    )
    .expect("env_clear execution succeeds");
    assert!(output.status.success());
    assert_eq!(output.stdout, b"OMEGA_EXPLICIT_ENV=1\n");
}

#[cfg(target_os = "linux")]
#[test]
fn private_filesystem_admission_probe_succeeds_and_reports_low_peak_rss() {
    let mut parent_pages = vec![0u8; 128 * 1024 * 1024];
    for (page, byte) in parent_pages.iter_mut().step_by(4096).enumerate() {
        *byte = (page as u8).wrapping_add(3);
    }
    std::hint::black_box(&parent_pages);

    let scratch =
        std::env::temp_dir().join(format!("omega-private-probe-rss-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir(&scratch).unwrap();
    let image = scratch.join("probe-image");
    std::fs::write(&image, b"stub").unwrap();
    let mut prepared =
        BoundedProcessPrepared::new(Command::new(&image), process_limits(), "private probe")
            .unwrap();
    prepared
        .use_private_filesystem(
            &scratch,
            Default::default(),
            crate::PrivateFilesystemPurpose::ProgramAdmissionProbe,
        )
        .unwrap();
    let result = run_bounded_process_truncating(
        prepared,
        BoundedProcessInput::Null,
        capture_limits(64, 64, Duration::from_secs(5)),
        BoundedCaptureBudget::new(128),
    );
    std::fs::remove_dir_all(&scratch).unwrap();
    let output = result.expect("private admission probe succeeds");
    assert!(output.status.success());
    let peak_rss_bytes = output
        .resource_usage
        .as_ref()
        .and_then(|usage| usage.peak_resident_bytes)
        .expect("peak_resident_bytes collected");
    assert!(
        peak_rss_bytes > 0 && peak_rss_bytes < 32 * 1024 * 1024,
        "private probe peak_rss_bytes={peak_rss_bytes} inherited parent RSS"
    );
    assert_eq!(parent_pages[0], 3);
}

#[cfg(target_os = "linux")]
#[test]
fn fresh_process_with_fd3_free_spawns_via_trampoline() {
    const PROBE_ENV: &str = "OMEGA_BOUNDED_PROCESS_FD3_PROBE";
    if std::env::var_os(PROBE_ENV).is_some() {
        // Ensure fd 3.. are closed so `memfd_create` inside `trampoline_memfd()`
        // initially allocates fd 3 and must relocate it above 0..=3.
        // SAFETY: single-test subprocess with `--nocapture`; only fds 0..=2 are needed.
        let return_code = unsafe { libc::syscall(libc::SYS_close_range, 3_u32, u32::MAX, 0_u32) };
        assert_eq!(
            return_code,
            0,
            "close_range failed: {}",
            std::io::Error::last_os_error()
        );
        // SAFETY: checking descriptor 3 is closed before `trampoline_memfd()` runs.
        assert_eq!(unsafe { libc::fcntl(3, libc::F_GETFD) }, -1);

        let executable = Path::new("/bin/true")
            .canonicalize()
            .expect("canonical true executable");
        let prepared = BoundedProcessPrepared::new(
            Command::new(executable),
            process_limits(),
            "fd3 relocation test",
        )
        .expect("prepare child");
        let output = run_bounded_process_truncating(
            prepared,
            BoundedProcessInput::Null,
            capture_limits(64, 64, Duration::from_secs(5)),
            BoundedCaptureBudget::new(128),
        )
        .expect("spawn succeeds when fd 3 was initially free");
        assert!(output.status.success());
        return;
    }

    let executable_path = std::env::current_exe().expect("current test binary");
    let status = Command::new(executable_path)
        .args([
            "--exact",
            "bounded_process::tests::fresh_process_with_fd3_free_spawns_via_trampoline",
            "--nocapture",
        ])
        .env(PROBE_ENV, "1")
        .status()
        .expect("run fd3 probe subprocess");
    assert!(status.success(), "fd3 probe subprocess failed: {status}");
}

#[test]
fn capture_stream_retries_interrupted_reads_and_fails_on_real_errors() {
    use super::{StreamCaptureResult, capture_stream};
    use std::io::{self, Read};

    struct ScriptedReader {
        steps: std::collections::VecDeque<io::Result<Vec<u8>>>,
    }

    impl Read for ScriptedReader {
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            match self.steps.pop_front() {
                None => Ok(0),
                Some(Ok(chunk)) => {
                    let count = chunk.len().min(buffer.len());
                    buffer[..count].copy_from_slice(&chunk[..count]);
                    Ok(count)
                }
                Some(Err(error)) => Err(error),
            }
        }
    }

    // Interrupted reads before and between payload chunks must be retried transparently.
    let reader = ScriptedReader {
        steps: [
            Err(io::Error::from(io::ErrorKind::Interrupted)),
            Ok(b"ab".to_vec()),
            Err(io::Error::from(io::ErrorKind::Interrupted)),
            Ok(b"cd".to_vec()),
        ]
        .into(),
    };
    let strict = capture_stream(reader, 8, &BoundedCaptureBudget::new(16), false);
    assert!(
        matches!(strict, StreamCaptureResult::Complete { ref bytes, truncated: false } if bytes == b"abcd"),
        "expected complete capture across EINTR"
    );

    // Truncating mode also retries Interrupted reads and marks truncation past the stream ceiling.
    let reader = ScriptedReader {
        steps: [
            Err(io::Error::from(io::ErrorKind::Interrupted)),
            Ok(b"ab".to_vec()),
            Err(io::Error::from(io::ErrorKind::Interrupted)),
            Ok(b"cd".to_vec()),
        ]
        .into(),
    };
    let truncated = capture_stream(reader, 2, &BoundedCaptureBudget::new(16), true);
    assert!(
        matches!(truncated, StreamCaptureResult::Complete { ref bytes, truncated: true } if bytes == b"ab"),
        "expected truncated capture across EINTR"
    );

    // Non-Interrupted I/O errors still fail capture immediately.
    let failing = ScriptedReader {
        steps: [Err(io::Error::from(io::ErrorKind::BrokenPipe))].into(),
    };
    assert!(matches!(
        capture_stream(failing, 8, &BoundedCaptureBudget::new(16), false),
        StreamCaptureResult::Failed(_)
    ));

    // Strict mode still rejects output exceeding the stream ceiling after retrying EINTR.
    let overflowing = ScriptedReader {
        steps: [
            Err(io::Error::from(io::ErrorKind::Interrupted)),
            Ok(b"abc".to_vec()),
        ]
        .into(),
    };
    assert!(matches!(
        capture_stream(overflowing, 2, &BoundedCaptureBudget::new(16), false),
        StreamCaptureResult::Overflow
    ));
}

#[test]
fn large_timeout_and_cleanup_durations_do_not_overflow_into_immediate_timeout() {
    let huge_limits = BoundedCaptureLimits::new(
        64,
        64,
        Duration::MAX,
        Duration::MAX,
        Duration::from_millis(5),
    );
    let output = run_bounded_process(
        shell("printf ok"),
        BoundedProcessInput::Null,
        huge_limits,
        BoundedCaptureBudget::new(128),
    )
    .expect("Duration::MAX timeout must not overflow Instant into immediate timeout");
    assert!(output.status.success());
    assert_eq!(output.stdout, b"ok");

    let zero_timeout = capture_limits(16, 16, Duration::ZERO);
    let error = run_bounded_process(
        shell("printf ok"),
        BoundedProcessInput::Null,
        zero_timeout,
        BoundedCaptureBudget::new(32),
    )
    .expect_err("zero timeout must still be rejected");
    assert!(matches!(error, BoundedProcessRunError::InvalidLimits));
}
