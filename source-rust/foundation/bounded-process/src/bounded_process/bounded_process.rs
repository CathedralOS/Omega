// Duplex I/O and wall-clock deadline runner (`run_bounded_process`,
// `run_bounded_process_truncating`, `capture_child`) for one bounded child.
//
// We reserve `cleanup_timeout.min(timeout / 4)` at the end of the caller's
// wall-clock budget so an execution timeout still leaves time to terminate and
// reap the process container before the outer deadline expires. Dedicated
// worker threads drain stdout and stderr against per-stream ceilings
// (`limits.stdout_bytes`, `limits.stderr_bytes`) and a shared lock-free
// `BoundedCaptureBudget`, while an optional stdin worker transfers bytes or
// file content concurrently so large writes cannot deadlock on a full pipe.
//
// In truncating mode (`run_bounded_process_truncating`), excess bytes past the
// per-stream ceiling are drained and discarded rather than failing with
// `OutputOverflow`, while still charging `drain_budget` so an unbounded output
// flood cannot spin the capture thread indefinitely.
//
// Any failure path (worker spawn error, overflow, timeout, I/O error) routes
// through `fail_after_cleanup`, which grants the full `limits.cleanup_timeout`
// to terminate and reap the container before returning the original error (or
// a cleanup error if the container could not be closed).

mod budget;
mod capture_contract;

use crate::{BoundedProcessChild, BoundedProcessPrepared};
pub use budget::BoundedCaptureBudget;
pub(crate) use budget::BoundedCaptureBudgetExceeded;
pub(crate) use capture_contract::BoundedProcessStream;
pub use capture_contract::{
    BoundedCaptureLimits, BoundedProcessInput, BoundedProcessOutput, BoundedProcessRunError,
    BoundedProcessTruncatedOutput,
};
use std::io::{Read, Write};
use std::process::ChildStdin;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Instant;

enum StreamCaptureResult {
    Complete { bytes: Vec<u8>, truncated: bool },
    Overflow,
    AggregateOverflow(BoundedCaptureBudgetExceeded),
    Failed(String),
}

struct StreamCapture {
    stream: BoundedProcessStream,
    result: StreamCaptureResult,
}

enum WorkerResult {
    Stream(StreamCapture),
    Input(Result<(), String>),
}

pub fn run_bounded_process(
    mut prepared: BoundedProcessPrepared,
    input: BoundedProcessInput,
    limits: BoundedCaptureLimits,
    captured_output_budget: BoundedCaptureBudget,
) -> Result<BoundedProcessOutput, BoundedProcessRunError> {
    validate_limits(limits)?;
    let started = Instant::now();
    let input_is_piped = !matches!(&input, BoundedProcessInput::Null);
    if input_is_piped {
        prepared.stdin_piped();
    } else {
        prepared.stdin_null();
    }
    prepared.stdout_piped().stderr_piped();

    let child = BoundedProcessChild::spawn(prepared)
        .map_err(|error| BoundedProcessRunError::Spawn(error.to_string()))?;
    capture_child(child, input, limits, captured_output_budget, started)
}

/// Run a bounded child capturing up to `limits.stdout_bytes` and
/// `limits.stderr_bytes` per stream. Excess output is drained and discarded
/// (bounded by `captured_output_budget` as a drain safety cap) rather than
/// failing with `OutputOverflow`, reporting `stdout_truncated` /
/// `stderr_truncated` and wall-clock `elapsed` alongside OS resource usage.
pub fn run_bounded_process_truncating(
    mut prepared: BoundedProcessPrepared,
    input: BoundedProcessInput,
    limits: BoundedCaptureLimits,
    drain_budget: BoundedCaptureBudget,
) -> Result<BoundedProcessTruncatedOutput, BoundedProcessRunError> {
    validate_limits(limits)?;
    let started = Instant::now();
    let input_is_piped = !matches!(&input, BoundedProcessInput::Null);
    if input_is_piped {
        prepared.stdin_piped();
    } else {
        prepared.stdin_null();
    }
    prepared.stdout_piped().stderr_piped().observe_resources();

    let child = BoundedProcessChild::spawn(prepared)
        .map_err(|error| BoundedProcessRunError::Spawn(error.to_string()))?;
    capture_child_inner(child, input, limits, drain_budget, started, true)
}

pub fn capture_child(
    child: BoundedProcessChild,
    input: BoundedProcessInput,
    limits: BoundedCaptureLimits,
    captured_output_budget: BoundedCaptureBudget,
    started: Instant,
) -> Result<BoundedProcessOutput, BoundedProcessRunError> {
    let output = capture_child_inner(child, input, limits, captured_output_budget, started, false)?;
    Ok(BoundedProcessOutput {
        status: output.status,
        stdout: output.stdout,
        stderr: output.stderr,
        resource_usage: output.resource_usage,
        limits_reached: output.limits_reached,
    })
}

fn capture_child_inner(
    mut child: BoundedProcessChild,
    input: BoundedProcessInput,
    limits: BoundedCaptureLimits,
    captured_output_budget: BoundedCaptureBudget,
    started: Instant,
    truncate: bool,
) -> Result<BoundedProcessTruncatedOutput, BoundedProcessRunError> {
    validate_limits(limits)?;
    let deadline = started.checked_add(limits.timeout).unwrap_or(started);
    let cleanup_reserve = limits.cleanup_timeout.min(limits.timeout / 4);
    let execution_deadline = deadline.checked_sub(cleanup_reserve).unwrap_or(started);
    let input_is_piped = !matches!(&input, BoundedProcessInput::Null);
    let stdout = child.take_stdout().expect("bounded stdout was piped");
    let stderr = child.take_stderr().expect("bounded stderr was piped");
    let child_stdin = if input_is_piped {
        Some(
            child
                .take_stdin()
                .expect("bounded stdin was piped for non-null input"),
        )
    } else {
        drop(child.take_stdin());
        None
    };
    let (sender, receiver) = mpsc::channel();

    gate_worker_spawn(
        spawn_stream_capture(
            stdout,
            BoundedProcessStream::Stdout,
            limits.stdout_bytes,
            captured_output_budget.clone(),
            truncate,
            &sender,
        ),
        "stdout capture",
        &mut child,
        limits,
    )?;
    gate_worker_spawn(
        spawn_stream_capture(
            stderr,
            BoundedProcessStream::Stderr,
            limits.stderr_bytes,
            captured_output_budget,
            truncate,
            &sender,
        ),
        "stderr capture",
        &mut child,
        limits,
    )?;
    if let Some(child_stdin) = child_stdin {
        gate_worker_spawn(
            spawn_input_transfer(input, child_stdin, &sender),
            "stdin transfer",
            &mut child,
            limits,
        )?;
    }
    drop(sender);

    macro_rules! fail {
        ($error:expr) => {
            fail_after_cleanup(&mut child, limits, $error)
        };
    }

    let mut status_complete = false;
    let mut stdout: Option<(Vec<u8>, bool)> = None;
    let mut stderr: Option<(Vec<u8>, bool)> = None;
    let mut input_complete = !input_is_piped;
    loop {
        if Instant::now() >= deadline {
            return fail!(BoundedProcessRunError::TimedOut {
                timeout: limits.timeout,
            });
        }
        if !status_complete {
            status_complete = match child.try_wait() {
                Ok(Some(_)) => {
                    terminate_before(&mut child, limits)?;
                    true
                }
                Ok(None) => false,
                Err(error) => {
                    return fail!(BoundedProcessRunError::Wait(error.to_string()));
                }
            };
        }
        // Match by `&mut` first and `take` only once both streams are present;
        // taking inside the pattern would consume the first stream while the
        // second is still pending and later trigger `WorkersEndedEarly`.
        if status_complete
            && input_complete
            && let (Some(stdout), Some(stderr)) = (&mut stdout, &mut stderr)
        {
            let (stdout, stdout_truncated) = std::mem::take(stdout);
            let (stderr, stderr_truncated) = std::mem::take(stderr);
            let elapsed = started.elapsed();
            let (status, resource_usage, limits_reached) = child
                .finish()
                .map_err(|error| BoundedProcessRunError::Finalize(error.to_string()))?
                .into_parts();
            return Ok(BoundedProcessTruncatedOutput {
                status,
                resource_usage,
                limits_reached,
                stdout,
                stderr,
                stdout_truncated,
                stderr_truncated,
                elapsed,
            });
        }

        let now = Instant::now();
        if now >= execution_deadline {
            return fail!(BoundedProcessRunError::TimedOut {
                timeout: limits.timeout,
            });
        }
        let wait = limits
            .poll_interval
            .min(execution_deadline.saturating_duration_since(now));
        match receiver.recv_timeout(wait) {
            Ok(WorkerResult::Stream(capture)) => {
                let captured = match capture.result {
                    StreamCaptureResult::Complete { bytes, truncated } => (bytes, truncated),
                    StreamCaptureResult::Overflow => {
                        let limit = match capture.stream {
                            BoundedProcessStream::Stdout => limits.stdout_bytes,
                            BoundedProcessStream::Stderr => limits.stderr_bytes,
                        };
                        return fail!(BoundedProcessRunError::OutputOverflow {
                            stream: capture.stream,
                            limit,
                        });
                    }
                    StreamCaptureResult::AggregateOverflow(exceeded) => {
                        return fail!(BoundedProcessRunError::AggregateOutputOverflow {
                            ceiling: exceeded.ceiling(),
                            attempted: exceeded.attempted(),
                        });
                    }
                    StreamCaptureResult::Failed(message) => {
                        return fail!(BoundedProcessRunError::StreamCapture {
                            stream: capture.stream,
                            message,
                        });
                    }
                };
                match capture.stream {
                    BoundedProcessStream::Stdout => stdout = Some(captured),
                    BoundedProcessStream::Stderr => stderr = Some(captured),
                }
            }
            Ok(WorkerResult::Input(result)) => match result {
                Ok(()) => input_complete = true,
                Err(message) => {
                    return fail!(BoundedProcessRunError::InputTransfer(message));
                }
            },
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                if stdout.is_none() || stderr.is_none() || !input_complete {
                    return fail!(BoundedProcessRunError::WorkersEndedEarly);
                }
                std::thread::sleep(wait);
            }
        }
    }
}

fn validate_limits(limits: BoundedCaptureLimits) -> Result<(), BoundedProcessRunError> {
    if limits.timeout.is_zero()
        || limits.cleanup_timeout.is_zero()
        || limits.poll_interval.is_zero()
    {
        return Err(BoundedProcessRunError::InvalidLimits);
    }
    Ok(())
}

fn spawn_stream_capture<R>(
    reader: R,
    stream: BoundedProcessStream,
    limit: usize,
    budget: BoundedCaptureBudget,
    truncate: bool,
    sender: &mpsc::Sender<WorkerResult>,
) -> std::io::Result<()>
where
    R: Read + Send + 'static,
{
    let sender = sender.clone();
    std::thread::Builder::new()
        .name(stream.worker_thread_name().to_owned())
        .spawn(move || {
            let result = capture_stream(reader, limit, &budget, truncate);
            let _ = sender.send(WorkerResult::Stream(StreamCapture { stream, result }));
        })?;
    Ok(())
}

fn spawn_input_transfer(
    input: BoundedProcessInput,
    child_stdin: ChildStdin,
    sender: &mpsc::Sender<WorkerResult>,
) -> std::io::Result<()> {
    let sender = sender.clone();
    std::thread::Builder::new()
        .name("omega-bounded-stdin".to_owned())
        .spawn(move || {
            let result = transfer_input(input, child_stdin).map_err(|error| error.to_string());
            let _ = sender.send(WorkerResult::Input(result));
        })?;
    Ok(())
}

fn transfer_input(input: BoundedProcessInput, mut child_stdin: ChildStdin) -> std::io::Result<()> {
    match input {
        BoundedProcessInput::Null => unreachable!("null input is never transferred"),
        BoundedProcessInput::Bytes(bytes) => child_stdin.write_all(&bytes)?,
        BoundedProcessInput::File(mut file) => {
            std::io::copy(&mut file, &mut child_stdin)?;
        }
    }
    child_stdin.flush()
}

fn capture_stream<R>(
    mut reader: R,
    limit: usize,
    budget: &BoundedCaptureBudget,
    truncate: bool,
) -> StreamCaptureResult
where
    R: Read,
{
    let mut bytes = Vec::new();
    let mut truncated = false;
    let mut chunk = [0_u8; 64 * 1024];
    loop {
        let count = match reader.read(&mut chunk) {
            Ok(0) => return StreamCaptureResult::Complete { bytes, truncated },
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return StreamCaptureResult::Failed(error.to_string()),
        };
        if truncate {
            // Charge the aggregate drain budget even for bytes we discard so a
            // runaway child cannot keep the reader thread spinning past the cap.
            if let Err(exceeded) = budget.charge(count) {
                return StreamCaptureResult::AggregateOverflow(exceeded);
            }
            let remaining = limit.saturating_sub(bytes.len());
            let keep = count.min(remaining);
            if keep < count {
                truncated = true;
            }
            if keep > 0 {
                if bytes.try_reserve(keep).is_err() {
                    return StreamCaptureResult::Failed(
                        "output capture allocation failed".to_owned(),
                    );
                }
                bytes.extend_from_slice(&chunk[..keep]);
            }
        } else {
            let Some(next_length) = bytes.len().checked_add(count) else {
                return StreamCaptureResult::Overflow;
            };
            if next_length > limit {
                return StreamCaptureResult::Overflow;
            }
            if let Err(exceeded) = budget.charge(count) {
                return StreamCaptureResult::AggregateOverflow(exceeded);
            }
            if bytes.try_reserve(count).is_err() {
                return StreamCaptureResult::Failed("output capture allocation failed".to_owned());
            }
            bytes.extend_from_slice(&chunk[..count]);
        }
    }
}

fn gate_worker_spawn(
    result: std::io::Result<()>,
    worker: &'static str,
    child: &mut BoundedProcessChild,
    limits: BoundedCaptureLimits,
) -> Result<(), BoundedProcessRunError> {
    result
        .map_err(|error| BoundedProcessRunError::WorkerSpawn {
            worker,
            message: error.to_string(),
        })
        .or_else(|error| fail_after_cleanup(child, limits, error))
}

fn fail_after_cleanup<T>(
    child: &mut BoundedProcessChild,
    limits: BoundedCaptureLimits,
    original: BoundedProcessRunError,
) -> Result<T, BoundedProcessRunError> {
    match terminate_before(child, limits) {
        Ok(()) => Err(original),
        Err(cleanup) => Err(cleanup),
    }
}

fn terminate_before(
    child: &mut BoundedProcessChild,
    limits: BoundedCaptureLimits,
) -> Result<(), BoundedProcessRunError> {
    // Always grant the full bounded cleanup_timeout to terminate and reap the
    // process container; OS scheduling jitter or spawn latency near deadline
    // must not shrink reaping to a few milliseconds and mask a clean timeout.
    let started = Instant::now();
    let cleanup_budget = limits.cleanup_timeout;
    let cleanup_deadline = started.checked_add(cleanup_budget).unwrap_or(started);
    loop {
        match child.terminate() {
            Ok(()) => break,
            Err(error) if BoundedProcessChild::group_signal_refused(&error) => {
                // On macOS, a primary process mid-exit can make `killpg` return
                // `EPERM` while `try_wait` still sees it running; retry until
                // it reaches zombie state, gets reaped, and descendants can be
                // signalled.
                let now = Instant::now();
                if now >= cleanup_deadline {
                    return Err(BoundedProcessRunError::Cleanup(format!(
                        "could not terminate the process container: {error}"
                    )));
                }
                std::thread::sleep(
                    limits
                        .poll_interval
                        .min(cleanup_deadline.saturating_duration_since(now)),
                );
            }
            Err(error) => {
                return Err(BoundedProcessRunError::Cleanup(format!(
                    "could not terminate the process container: {error}"
                )));
            }
        }
    }
    loop {
        match child.try_wait() {
            Ok(Some(_)) => return Ok(()),
            Ok(None) => {}
            Err(error) => {
                return Err(BoundedProcessRunError::Cleanup(format!(
                    "could not reap the process: {error}"
                )));
            }
        }
        let now = Instant::now();
        if now >= cleanup_deadline {
            return Err(BoundedProcessRunError::Cleanup(format!(
                "could not reap the terminated process container within {} milliseconds",
                cleanup_budget.as_millis()
            )));
        }
        std::thread::sleep(
            limits
                .poll_interval
                .min(cleanup_deadline.saturating_duration_since(now)),
        );
    }
}

#[cfg(test)]
mod tests;
