/*
Frames one Gamma source (and optional sealed input) and runs it through a
selected evaluator binary (`mbx xtask gamma-invoke`).

Wire request format on evaluator stdin: a 4-byte little-endian `u32` source
byte length, followed immediately by the raw source bytes, followed by the
optional sealed input bytes. We feed stdin and drain stdout on separate
threads so large requests cannot deadlock the pipes, while the main thread
polls `try_wait` against `--timeout` (default 120 s). On Unix we put the
child in its own process group (`process_group(0)`) so timeout cleanup kills
both a shell wrapper and any child it spawned.

Exit status and publication contract:
- A timeout or a source longer than `u32::MAX` bytes exits `3` and leaves the
  output path untouched.
- A nonzero evaluator exit with empty stdout leaves any existing output in
  place; any produced stdout (even on nonzero exit, for diagnostics) is
  published atomically via a same-directory temp file, `sync_all`, and rename.
- A `BrokenPipe` on stdin is tolerated only when the evaluator exited nonzero
  (rejecting early after emitting its diagnostic); a zero-exit evaluator that
  never consumed its request is treated as an invocation error.
*/

use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;
use std::time::{Duration, Instant};

pub(crate) fn run(args: &[String]) -> i32 {
    let invocation = match parse_args(args) {
        Ok(invocation) => invocation,
        Err(message) => {
            eprintln!("{message}");
            return 2;
        }
    };
    match invoke(&invocation) {
        Ok(status) => status,
        Err(message) => {
            eprintln!("gamma invoke: {message}");
            1
        }
    }
}

struct Invocation {
    evaluator: PathBuf,     // Executable invoked with the framed request on stdin.
    source: PathBuf,        // Gamma source file whose length prefixes the request.
    input: Option<PathBuf>, // Optional sealed input appended after the source bytes.
    output: PathBuf,        // Destination path published atomically when stdout is retained.
    timeout: Duration,      // End-to-end wall-clock budget for run, stdout drain, and stdin write.
}

fn parse_args(args: &[String]) -> Result<Invocation, String> {
    let mut evaluator = None;
    let mut source = None;
    let mut input = None;
    let mut output = None;
    let mut timeout = Duration::from_secs(120);
    let mut index = 0;
    while index < args.len() {
        let flag = &args[index];
        let value = args
            .get(index + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag.as_str() {
            "--evaluator" => evaluator = Some(PathBuf::from(value)),
            "--source" => source = Some(PathBuf::from(value)),
            "--input" => input = Some(PathBuf::from(value)),
            "--output" => output = Some(PathBuf::from(value)),
            "--timeout" => {
                let seconds: f64 = value
                    .parse()
                    .map_err(|_| format!("timeout {value:?} is not a number"))?;
                if !seconds.is_finite() || seconds < 0.0 {
                    return Err(format!("timeout {value:?} is not a positive duration"));
                }
                timeout = Duration::try_from_secs_f64(seconds)
                    .map_err(|_| format!("timeout {value:?} is not a positive duration"))?;
            }
            _ => return Err(usage()),
        }
        index += 2;
    }
    Ok(Invocation {
        evaluator: evaluator.ok_or_else(usage)?,
        source: source.ok_or_else(usage)?,
        input,
        output: output.ok_or_else(usage)?,
        timeout,
    })
}

fn usage() -> String {
    "usage: mbx xtask gamma-invoke --evaluator PATH --source PATH --output PATH [--input PATH] [--timeout SECONDS]".to_owned()
}

fn invoke(invocation: &Invocation) -> Result<i32, String> {
    let source = fs::read(&invocation.source).map_err(|error| error.to_string())?;
    let sealed = invocation
        .input
        .as_ref()
        .map(fs::read)
        .transpose()
        .map_err(|error| error.to_string())?
        .unwrap_or_default();
    let request = match frame_request(&source, &sealed) {
        Ok(request) => request,
        Err(status) => return Ok(i32::from(status)),
    };
    let (output, status) = match run_evaluator(&invocation.evaluator, &request, invocation.timeout)
    {
        Ok(completed) => completed,
        Err(EvaluatorStop::TimedOut) => return Ok(3),
        Err(EvaluatorStop::Failed(message)) => return Err(message),
    };
    let code = exit_code(status);
    if code != 0 && output.is_empty() {
        return Ok(code);
    }
    publish(&invocation.output, &output)?;
    Ok(code)
}

enum EvaluatorStop {
    TimedOut,
    Failed(String),
}

fn frame_request(source: &[u8], sealed_input: &[u8]) -> Result<Vec<u8>, u8> {
    frame_request_len(source.len(), source, sealed_input)
}

fn frame_request_len(source_len: usize, source: &[u8], sealed_input: &[u8]) -> Result<Vec<u8>, u8> {
    let Ok(len) = u32::try_from(source_len) else {
        return Err(3);
    };
    if source.len() != source_len {
        return Err(3);
    }
    let mut request = Vec::with_capacity(4 + source.len() + sealed_input.len());
    request.extend_from_slice(&len.to_le_bytes());
    request.extend_from_slice(source);
    request.extend_from_slice(sealed_input);
    Ok(request)
}

fn run_evaluator(
    evaluator: &Path,
    request: &[u8],
    timeout: Duration,
) -> Result<(Vec<u8>, ExitStatus), EvaluatorStop> {
    let mut command = Command::new(evaluator);
    command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut child = command
        .spawn()
        .map_err(|error| EvaluatorStop::Failed(error.to_string()))?;
    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| EvaluatorStop::Failed("evaluator stdin was not piped".into()))?;
    let mut stdout = child
        .stdout
        .take()
        .ok_or_else(|| EvaluatorStop::Failed("evaluator stdout was not piped".into()))?;
    let request = request.to_vec();
    let (writer_tx, writer_rx) = std::sync::mpsc::channel();
    thread::spawn(move || {
        let result = stdin.write_all(&request).and_then(|()| stdin.flush());
        drop(stdin);
        let _ = writer_tx.send(result);
    });
    let (reader_tx, reader_rx) = std::sync::mpsc::channel();
    thread::spawn(move || {
        let mut output = Vec::new();
        let result = stdout.read_to_end(&mut output).map(|_| output);
        let _ = reader_tx.send(result);
    });
    let deadline = Instant::now() + timeout;
    let status = loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|error| EvaluatorStop::Failed(error.to_string()))?
        {
            break status;
        }
        if Instant::now() >= deadline {
            terminate(&mut child);
            return Err(EvaluatorStop::TimedOut);
        }
        thread::sleep(Duration::from_millis(10));
    };
    let remaining = deadline.saturating_duration_since(Instant::now());
    let output = match reader_rx.recv_timeout(remaining) {
        Ok(result) => result
            .map_err(|error| EvaluatorStop::Failed(format!("read evaluator stdout: {error}")))?,
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            terminate(&mut child);
            return Err(EvaluatorStop::TimedOut);
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
            return Err(EvaluatorStop::Failed(
                "evaluator stdout reader panicked".into(),
            ));
        }
    };
    let remaining = deadline.saturating_duration_since(Instant::now());
    let delivery = match writer_rx.recv_timeout(remaining) {
        Ok(result) => result,
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            terminate(&mut child);
            return Err(EvaluatorStop::TimedOut);
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
            return Err(EvaluatorStop::Failed(
                "evaluator stdin writer panicked".into(),
            ));
        }
    };
    // A rejecting evaluator can report its own diagnostic and close the pipe early.
    if let Err(error) = delivery
        && (status.success() || error.kind() != ErrorKind::BrokenPipe)
    {
        return Err(EvaluatorStop::Failed(format!(
            "write evaluator stdin: {error}"
        )));
    }
    Ok((output, status))
}

fn terminate(child: &mut Child) {
    #[cfg(unix)]
    {
        if let Ok(pid) = i32::try_from(child.id()) {
            // The child is a process-group leader (`process_group(0)`). A
            // negative pid asks the kernel to signal that whole group, which
            // is what stops a shell evaluator and the command it spawned.
            unsafe { libc::kill(-pid, libc::SIGKILL) };
        }
    }
    #[cfg(not(unix))]
    {
        let _ = child.kill();
    }
    let _ = child.wait();
}

fn exit_code(status: ExitStatus) -> i32 {
    if let Some(code) = status.code() {
        return code;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return i32::from((-signal) as u8);
        }
    }
    1
}

fn publish(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
    }
    let parent = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let mut attempts = 0u32;
    let temporary = loop {
        attempts += 1;
        if attempts > 100 {
            return Err("could not create a temporary evaluator output".into());
        }
        let candidate = parent.join(format!(".invoke.{}.{attempts}", std::process::id()));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(mut file) => {
                file.write_all(bytes).map_err(|error| error.to_string())?;
                file.flush().map_err(|error| error.to_string())?;
                file.sync_all().map_err(|error| error.to_string())?;
                break candidate;
            }
            Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error.to_string()),
        }
    };
    if let Err(error) = fs::rename(&temporary, path) {
        let _ = fs::remove_file(&temporary);
        return Err(error.to_string());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn request_prefixes_the_source_length() {
        let source = b"abc";
        let sealed = b"XYZ";
        let request = frame_request(source, sealed).unwrap();
        assert_eq!(&request[..4], &3u32.to_le_bytes());
        assert_eq!(&request[4..], b"abcXYZ");
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn source_longer_than_u32_returns_status_3() {
        assert_eq!(frame_request_len(u32::MAX as usize + 1, b"", b""), Err(3));
    }

    #[cfg(windows)]
    #[test]
    fn windows_evaluator_status_preserves_all_32_bits() {
        use std::os::windows::process::ExitStatusExt;

        for code in [0, 7, 255, 256, 257, 65_536, u32::MAX] {
            assert_eq!(exit_code(ExitStatus::from_raw(code)) as u32, code);
        }
    }

    #[cfg(windows)]
    #[test]
    fn a_successful_child_must_accept_the_evaluator_request() {
        // hostname exits zero and writes output without ever opening its input.
        let evaluator =
            PathBuf::from(std::env::var_os("SystemRoot").unwrap()).join("System32/hostname.exe");
        let result = run_evaluator(&evaluator, &vec![0; 4 << 20], Duration::from_secs(5));
        assert!(
            matches!(result, Err(EvaluatorStop::Failed(message)) if message.contains("write evaluator stdin"))
        );
    }

    /// The evaluator in these tests is a `/bin/sh` script, so they and the
    /// fixture that writes it build only where a shell script is executable.
    #[cfg(unix)]
    mod evaluator_process {
        use super::super::*;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicUsize, Ordering};

        static NEXT: AtomicUsize = AtomicUsize::new(0);

        struct Fixture(PathBuf);

        impl Fixture {
            fn new() -> Self {
                let path = std::env::temp_dir().join(format!(
                    "omega-invoke-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                fs::create_dir_all(&path).unwrap();
                Self(path)
            }

            fn script(&self, body: &str) -> PathBuf {
                let path = self.0.join("evaluator.sh");
                fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
                let mut permissions = fs::metadata(&path).unwrap().permissions();
                permissions.set_mode(0o755);
                fs::set_permissions(&path, permissions).unwrap();
                path
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        fn prepare(fixture: &Fixture, evaluator: PathBuf, timeout: Duration) -> Invocation {
            let source = fixture.0.join("source.gamma");
            fs::write(&source, b"(def main () Int 1)\n").unwrap();
            Invocation {
                evaluator,
                source,
                input: None,
                output: fixture.0.join("out"),
                timeout,
            }
        }

        fn invocation_source_len() -> [u8; 4] {
            u32::try_from(b"(def main () Int 1)\n".len())
                .unwrap()
                .to_le_bytes()
        }

        #[test]
        fn success_publishes_stdout_and_empty_failure_does_not() {
            let fixture = Fixture::new();
            let evaluator = fixture.script("cat");
            let invocation = prepare(&fixture, evaluator, Duration::from_secs(5));
            assert_eq!(invoke(&invocation).unwrap(), 0);
            let published = fs::read(&invocation.output).unwrap();
            assert_eq!(&published[..4], invocation_source_len().as_slice());
            assert!(published.ends_with(b"(def main () Int 1)\n"));

            let fixture = Fixture::new();
            let evaluator = fixture.script("exit 7");
            let invocation = prepare(&fixture, evaluator, Duration::from_secs(5));
            fs::write(&invocation.output, b"keep").unwrap();
            assert_eq!(invoke(&invocation).unwrap(), 7);
            assert_eq!(fs::read(&invocation.output).unwrap(), b"keep");

            let fixture = Fixture::new();
            let evaluator = fixture.script("printf hi; exit 2");
            let invocation = prepare(&fixture, evaluator, Duration::from_secs(5));
            assert_eq!(invoke(&invocation).unwrap(), 2);
            assert_eq!(fs::read(&invocation.output).unwrap(), b"hi");
        }

        #[test]
        fn early_success_preserves_the_output_and_early_refusal_keeps_its_diagnostic() {
            let fixture = Fixture::new();
            let evaluator = fixture.script("exec 0<&-; printf partial");
            let invocation = prepare(&fixture, evaluator, Duration::from_secs(5));
            fs::write(&invocation.source, vec![0; 4 << 20]).unwrap();
            fs::write(&invocation.output, b"previous").unwrap();
            assert!(
                invoke(&invocation)
                    .unwrap_err()
                    .contains("write evaluator stdin")
            );
            assert_eq!(fs::read(&invocation.output).unwrap(), b"previous");

            fixture.script("exec 0<&-; printf refused; exit 7");
            assert_eq!(invoke(&invocation).unwrap(), 7);
            assert_eq!(fs::read(&invocation.output).unwrap(), b"refused");
        }

        #[test]
        fn timeout_exits_3_and_leaves_the_output_in_place() {
            let fixture = Fixture::new();
            let evaluator = fixture.script("sleep 30");
            let invocation = prepare(&fixture, evaluator, Duration::from_millis(200));
            fs::write(&invocation.output, b"keep").unwrap();
            assert_eq!(invoke(&invocation).unwrap(), 3);
            assert_eq!(fs::read(&invocation.output).unwrap(), b"keep");
        }
    }
}
