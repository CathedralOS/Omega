/*
Complete run loop (`run_bounded_process`, `capture_child`) for one bounded child
with duplex I/O and process-container cleanup under a shared wall-clock
deadline.

We reserve `cleanup_timeout.min(timeout / 4)` at the end of the caller's
wall-clock budget so an execution timeout still leaves time to terminate and
reap the process container. Worker threads drain stdout and stderr against
per-stream limits (`limits.stdout_bytes`, `limits.stderr_bytes`) and a shared
atomic `BoundedCaptureBudget`, while an optional stdin worker transfers input
bytes or file content.

Two subtle completion invariants:
1. When checking whether both stdout and stderr have completed in the main poll
   loop, we match `(&mut stdout, &mut stderr)` by reference before calling
   `std::mem::take` inside the body; taking the `Option`s inside the pattern
   would consume the first stream when the second is still pending and falsely
   trigger `WorkersEndedEarly`.
2. In `terminate_before`, if `child.terminate()` returns POSIX `EPERM`
   (`group_signal_refused`), macOS may be reporting a primary process that is
   mid-exit and neither signallable nor reapable yet; we sleep for
   `poll_interval` within `cleanup_deadline` and retry `terminate()` so the
   exiting primary can reach zombie state, be reaped, and let any surviving
   descendants be signalled.
*/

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
        if status_complete
            && input_complete
            && let (Some(stdout), Some(stderr)) = (&mut stdout, &mut stderr)
        {
            let (stdout, stdout_truncated) = std::mem::take(stdout);
            let (stderr, stderr_truncated) = std::mem::take(stderr);
            let elapsed = started.elapsed();
            let completion = child
                .finish()
                .map_err(|error| BoundedProcessRunError::Finalize(error.to_string()))?;
            return Ok(BoundedProcessTruncatedOutput {
                status: completion.status(),
                resource_usage: completion.resource_usage().cloned(),
                limits_reached: completion.limits_reached().to_vec(),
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
        .name(format!("omega-bounded-{}", stream.name()))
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
            Err(error) => return StreamCaptureResult::Failed(error.to_string()),
        };
        if truncate {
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
                if Instant::now() >= cleanup_deadline {
                    return Err(BoundedProcessRunError::Cleanup(format!(
                        "could not terminate the process container: {error}"
                    )));
                }
                std::thread::sleep(
                    limits
                        .poll_interval
                        .min(cleanup_deadline.saturating_duration_since(Instant::now())),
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
        if Instant::now() >= cleanup_deadline {
            return Err(BoundedProcessRunError::Cleanup(format!(
                "could not reap the terminated process container within {} milliseconds",
                cleanup_budget.as_millis()
            )));
        }
        std::thread::sleep(
            limits
                .poll_interval
                .min(cleanup_deadline.saturating_duration_since(Instant::now())),
        );
    }
}

#[cfg(test)]
mod tests;
