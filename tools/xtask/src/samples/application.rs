/*
Support module for `samples`: runs a sample's published native or Wasm
executable alongside source and saved Psi interpretations in isolated working
directories, then checks stdout, stderr, declared output files, and termination
against both the sample's oracle and each other.
*/

mod native_report;
pub(super) mod process_exit;

use super::file_outputs;
use super::{
    CliCommand, SampleCompiler, SampleProject, host_target, optional_text, parse_header_oracle,
    with_cli_args, with_source_inputs,
};
use crate::execution;
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

#[derive(Clone, Copy)]
enum ExpectedTermination {
    Exit(i32),
    Trap,
}

pub(super) struct Oracle {
    termination: Option<ExpectedTermination>, // From `expected_native_exit.<target>.txt`, `expected_native_exit.txt`, or `// Expected exit:`.
    stdout: Option<Vec<u8>>, // Exact byte expectation from `expected_stdout.txt`; takes precedence over `stdout_contains`.
    stdout_contains: Option<String>, // Substring expectation from `// Expected output contains:`.
    stderr: Option<Vec<u8>>, // Exact byte expectation from `expected_stderr.txt`.
    files: file_outputs::ObservedFiles,
}

impl Oracle {
    pub(super) fn load(
        project: &SampleProject,
        entry: &Path,
        target: &str,
        evidence: &Path,
    ) -> Result<Self, String> {
        let directory = &project.directory;
        let (exit, stdout_contains) = parse_header_oracle(entry)?;
        let mut termination = exit.map(ExpectedTermination::Exit);
        for path in [
            directory.join(format!("expected_native_exit.{target}.txt")),
            directory.join("expected_native_exit.txt"),
        ] {
            if let Some(text) = optional_text(&path)? {
                termination = Some(match text.trim() {
                    "trap" => ExpectedTermination::Trap,
                    code => ExpectedTermination::Exit(code.parse().map_err(|_| {
                        format!("{} requires an i32 exit status or `trap`", path.display())
                    })?),
                });
                break;
            }
        }
        Ok(Self {
            termination,
            stdout: optional_bytes(&directory.join("expected_stdout.txt"))?,
            stdout_contains,
            stderr: optional_bytes(&directory.join("expected_stderr.txt"))?,
            files: file_outputs::expected(
                directory,
                &project.output_files,
                &evidence.join("expected-files"),
            )?,
        })
    }

    pub(super) fn is_empty(&self) -> bool {
        self.termination.is_none()
            && self.stdout.is_none()
            && self.stdout_contains.is_none()
            && self.stderr.is_none()
            && self.files.is_empty()
    }

    fn check(&self, observation: &Observation) -> Result<(), String> {
        match self.termination {
            Some(ExpectedTermination::Exit(code)) if observation.exit != Some(code) => {
                return Err(format!(
                    "expected exit {code}, got {}",
                    observation.termination
                ));
            }
            Some(ExpectedTermination::Trap)
                if observation.trap != Some(true) || observation.explicit_native_exit =>
            {
                return Err(format!("expected Trap, got {}", observation.termination));
            }
            _ => {}
        }
        if let Some(expected) = &self.stdout {
            equal_bytes("expected stdout", expected, &observation.stdout)?;
        } else if let Some(text) = &self.stdout_contains
            && !text.is_empty()
            && !observation
                .stdout
                .windows(text.len())
                .any(|bytes| bytes == text.as_bytes())
        {
            return Err(format!("expected stdout containing {text:?}"));
        }
        if let Some(expected) = &self.stderr {
            equal_bytes("expected stderr", expected, &observation.stderr)?;
        }
        file_outputs::compare(&self.files, &observation.files)
    }
}

fn optional_bytes(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match path
        .try_exists()
        .map_err(|e| format!("{}: {e}", path.display()))?
    {
        true => execution::read_bounded(path).map(Some),
        false => Ok(None),
    }
}

pub(super) fn equal_bytes(channel: &str, left: &[u8], right: &[u8]) -> Result<(), String> {
    if left == right {
        return Ok(());
    }
    let offset = left
        .iter()
        .zip(right)
        .position(|(a, b)| a != b)
        .unwrap_or(left.len().min(right.len()));
    let byte = |value: Option<&u8>| value.map_or_else(|| "EOF".into(), |n| format!("0x{n:02x}"));
    Err(format!(
        "{channel} differs at byte {offset} ({} vs {})",
        byte(left.get(offset)),
        byte(right.get(offset))
    ))
}

pub(super) struct Observation {
    termination: String, // Human-readable `termination.tsv` payload (tabs replaced with spaces).
    returned_unit: bool, // True for Psi `return`, native `return`, or native exit 0 when process exit is excluded.
    explicit_native_exit: bool, // True when OS-level tracing or Darwin SIGCHLD proved an explicit exit call.
    signed_native_zero: bool, // Darwin SIGCHLD reported full signed status 0 (still ambiguous with unit return unless excluded).
    exit_limitation: Option<String>, // Why this host could not observe the full native exit status, if known.
    exit: Option<i32>,
    trap: Option<bool>, // `Some(true)` = expected trap presentation, `Some(false)` = other termination, `None` = unknown.
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    files: file_outputs::ObservedFiles,
}

impl Observation {
    fn read(directory: &Path, source: &str) -> Result<Self, String> {
        let path = directory.join("termination.tsv");
        let record = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let (record_source, termination) = record
            .trim_end()
            .split_once('\t')
            .ok_or("missing source in termination record")?;
        if record_source != source {
            return Err(format!(
                "expected {source} observation, found {record_source}"
            ));
        }
        let mut fields: Vec<_> = termination.split('\t').collect();
        let process_exit_excluded = if source == "native" {
            match fields.pop() {
                Some("process-exit-excluded") => true,
                Some("process-exit-possible" | "process-exit-unknown") => false,
                _ => return Err("missing native process-exit admission".into()),
            }
        } else {
            false
        };
        let number = |text: &str| {
            text.parse::<i32>()
                .map_err(|_| format!("invalid process status {text:?}"))
        };
        let (exit, trap) = match (source, fields.as_slice()) {
            ("native", ["explicit-exit", code, _]) if !process_exit_excluded => {
                (Some(number(code)?), native_trap(&fields)?)
            }
            ("native", ["signed-zero", _]) if !process_exit_excluded => {
                (Some(0), native_trap(&fields)?)
            }
            ("native", ["exit", code, _]) => (Some(number(code)?), native_trap(&fields)?),
            ("native", ["return", "other"]) => (Some(0), Some(false)),
            ("native", ["signal", signal, _]) => {
                number(signal)?;
                (None, native_trap(&fields)?)
            }
            ("native", ["wasm", "trap", _]) => (None, native_trap(&fields)?),
            ("native", ["terminated", _]) => (None, native_trap(&fields)?),
            ("psi", ["exit", code]) => (Some(number(code)?), None),
            ("psi", ["return"]) => (Some(0), None),
            ("psi", ["crash", "Trap"]) => (None, Some(true)),
            ("psi", ["crash", "Abort"]) => (None, None),
            ("psi", ["failed" | "unavailable" | "incomplete", ..]) => {
                return Err(termination.replace('\t', " "));
            }
            _ => return Err(format!("invalid {source} termination {termination:?}")),
        };
        Ok(Self {
            termination: termination.replace('\t', " "),
            returned_unit: fields.first() == Some(&"return")
                || (exit == Some(0) && process_exit_excluded),
            explicit_native_exit: fields.first() == Some(&"explicit-exit"),
            signed_native_zero: fields.first() == Some(&"signed-zero"),
            exit_limitation: optional_bytes(&directory.join(EXIT_LIMITATION_FILE))?
                .map(|bytes| String::from_utf8_lossy(&bytes).into_owned()),
            exit,
            trap,
            stdout: execution::read_bounded(&directory.join("stdout"))?,
            stderr: execution::read_bounded(&directory.join("stderr"))?,
            files: Default::default(),
        })
    }
}

/// Names the file beside `termination.tsv` that records why the host could
/// not observe the full native exit status.
const EXIT_LIMITATION_FILE: &str = "exit-limitation";

fn limitation_suffix(native: &Observation) -> String {
    native
        .exit_limitation
        .as_deref()
        .map_or_else(String::new, |reason| format!(" ({reason})"))
}

fn native_trap(fields: &[&str]) -> Result<Option<bool>, String> {
    match fields.last() {
        Some(&"trap") => Ok(Some(true)),
        Some(&"other") => Ok(Some(false)),
        Some(&"unknown") => Ok(None),
        _ => Err("invalid native trap presentation".into()),
    }
}

fn agreement(native: &Observation, psi: &Observation) -> Result<(), String> {
    equal_bytes("stdout", &native.stdout, &psi.stdout)?;
    equal_bytes("stderr", &native.stderr, &psi.stderr)?;
    file_outputs::compare(&native.files, &psi.files)?;
    if let Some(code) = psi.exit {
        if native.signed_native_zero && code != 0 {
            return Err(format!(
                "native signed exit status 0 vs Psi {}",
                psi.termination
            ));
        }
        if native.explicit_native_exit {
            if !psi.returned_unit && native.exit == Some(code) {
                return Ok(());
            }
            return Err(format!(
                "native {} vs Psi {}",
                native.termination, psi.termination
            ));
        }
        if psi.returned_unit && !native.returned_unit && native.exit == Some(0) {
            return Err("unavailable: the native program can exit the process; wait status 0 cannot establish a unit return".into());
        }
        if !psi.returned_unit && native.returned_unit {
            return Err(format!("native returned unit vs explicit Psi exit {code}"));
        }
        if cfg!(unix)
            && !native.signed_native_zero
            && !psi.returned_unit
            && native.exit == Some(code & 255)
        {
            return Err(format!(
                "unavailable: native wait status {} exposes only the low byte of the process exit; Psi explicitly exited {code}{}",
                code & 255,
                limitation_suffix(native)
            ));
        }
        if !psi.returned_unit && code == 0 && native.exit == Some(0) {
            return Err(format!(
                "unavailable: native wait status 0 cannot distinguish explicit exit 0 from a unit return{}",
                limitation_suffix(native)
            ));
        }
        if native.exit != Some(code) {
            return Err(format!(
                "native {} vs Psi {}",
                native.termination, psi.termination
            ));
        }
    } else {
        match (psi.trap, native.trap) {
            (Some(true), Some(true)) => {}
            (Some(true), Some(false)) => {
                return Err(format!(
                    "native {} vs Psi {}",
                    native.termination, psi.termination
                ));
            }
            _ => {
                return Err(format!(
                    "unavailable: no host presentation for Psi {}",
                    psi.termination
                ));
            }
        }
    }
    Ok(())
}

fn resolve_native_termination(
    explicit_exit: Option<process_exit::ExitEvidence>,
    admission: &str,
    unit_return_excluded: bool,
    zero_exit_status_excluded: bool,
    exit_code: Option<i32>,
    trap: &str,
    fallback_termination: &str,
) -> String {
    let proves_unit_return = admission == "possible"
        && !unit_return_excluded
        && exit_code == Some(0)
        && trap == "other"
        && zero_exit_status_excluded;
    match explicit_exit {
        Some(process_exit::ExitEvidence::Explicit(code)) => format!("explicit-exit\t{code}"),
        #[cfg(target_os = "macos")]
        Some(process_exit::ExitEvidence::SignedZero)
            if unit_return_excluded && admission != "excluded" =>
        {
            String::from("explicit-exit\t0")
        }
        #[cfg(target_os = "macos")]
        Some(process_exit::ExitEvidence::SignedZero) if proves_unit_return => {
            String::from("return")
        }
        #[cfg(target_os = "macos")]
        Some(process_exit::ExitEvidence::SignedZero) => String::from("signed-zero"),
        #[cfg(target_os = "windows")]
        None if unit_return_excluded && admission != "excluded" && exit_code == Some(0) => {
            String::from("explicit-exit\t0")
        }
        None if proves_unit_return => String::from("return"),
        None => fallback_termination.replace(' ', "\t"),
    }
}

pub(super) fn publication(
    scratch: &Path,
    build: &Path,
    text: &str,
) -> Result<(std::path::PathBuf, native_report::Publication), String> {
    let report = native_report::read(text)?;
    let artifact = scratch
        .join(&report.executable)
        .canonicalize()
        .map_err(|e| format!("published executable: {e}"))?;
    if !artifact.is_file()
        || !artifact.starts_with(build.canonicalize().map_err(|e| e.to_string())?)
    {
        return Err("reported executable is outside this sample's native build directory".into());
    }
    Ok((artifact, report))
}

fn run_artifact(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    entry: &Path,
    target: &str,
    scratch: &Path,
    directory: &Path,
    evidence: &Path,
    stdin: Stdio,
) -> Result<(), String> {
    let build = evidence.join("native-build");
    let report = evidence.join("native-build.txt");
    let mut compiler = cli.command();
    compiler
        .args(["build", "--target", target])
        .arg("--build-dir")
        .arg(&build)
        .arg("--report-file")
        .arg(&report);
    with_cli_args(&mut compiler, &project.cli_args, CliCommand::Build);
    with_source_inputs(&mut compiler, &project.source_inputs);
    compiler
        .arg(entry)
        .current_dir(scratch)
        .stdin(Stdio::null());
    let output = execution::output(&mut compiler, evidence, "compile-native")?;
    if !output.status.success() {
        return Err(format!(
            "build {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let report = fs::read_to_string(&report).map_err(|e| format!("{}: {e}", report.display()))?;
    let (artifact, report) = publication(scratch, &build, &report)?;
    let admission = report.process_exit.as_str();
    let expected_trap = report.trap.as_str();
    let (output, explicit_exit, wasm_trapped, limitation) = if super::wasm::is_wasm_target(target) {
        let (output, trapped) = super::wasm::run(&artifact, scratch, stdin, evidence, target)?;
        (output, None, trapped, None)
    } else {
        let (output, explicit, limitation) =
            process_exit::run(&artifact, scratch, stdin, evidence, &report, cli.fixture)?;
        (output, explicit, false, limitation)
    };
    let status = bounded_process::BoundedProcessExitStatus::from(output.status);
    let termination = if wasm_trapped {
        "wasm trap".to_owned()
    } else {
        match (status.code(), status.unix_signal()) {
            (Some(code), _) => format!("exit {code}"),
            (_, Some(signal)) => format!("signal {signal}"),
            _ => "terminated".into(),
        }
    };
    let trap = if expected_trap == "unknown" {
        "unknown"
    } else if termination == expected_trap {
        "trap"
    } else {
        "other"
    };
    let unit_return_excluded = report
        .records
        .lines()
        .any(|line| line == "unit-return-excluded");
    let zero_exit_status_excluded = report
        .records
        .lines()
        .any(|line| line == "zero-exit-status-excluded");
    let termination = resolve_native_termination(
        explicit_exit,
        admission,
        unit_return_excluded,
        zero_exit_status_excluded,
        status.code(),
        trap,
        &termination,
    );
    fs::create_dir(directory)
        .and_then(|_| fs::write(directory.join("stdout"), output.stdout))
        .and_then(|_| fs::write(directory.join("stderr"), output.stderr))
        .and_then(|_| {
            fs::write(
                directory.join("termination.tsv"),
                format!("native\t{termination}\t{trap}\tprocess-exit-{admission}\n"),
            )
        })
        .and_then(|_| match limitation {
            Some(reason) => fs::write(directory.join(EXIT_LIMITATION_FILE), reason),
            None => Ok(()),
        })
        .map_err(|e| format!("{}: {e}", directory.display()))
}

// Only paired runs authorize both compilers built by the gate. Use the
// identity from the publishing command, never one read from the artifact.
struct SavedProgram {
    path: std::path::PathBuf,
    publication: Vec<u8>,
}

impl SavedProgram {
    fn manifest(&self) -> Result<&str, String> {
        let mut rows = self
            .publication
            .split(|&b| b == b'\n')
            .filter_map(|line| line.strip_prefix(b"Psi manifest "));
        let id = rows.next().ok_or("missing published Psi manifest")?;
        let id = id.strip_suffix(b"\r").unwrap_or(id);
        if id.len() != 64 || !id.iter().all(u8::is_ascii_hexdigit) || rows.next().is_some() {
            return Err("invalid or ambiguous published Psi manifest".into());
        }
        std::str::from_utf8(id).map_err(|e| e.to_string())
    }
}

// A saved execution consumes only the published artifact. Keep its build
// separate from both execution directories so no guest can observe its files.
fn emit_psi(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    entry: &Path,
    target: &str,
    evidence: &Path,
) -> Result<SavedProgram, String> {
    let scratch = evidence.join("emit-psi-cwd");
    fs::create_dir(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let artifact = evidence.join("program.psi");
    let mut compiler = cli.command();
    compiler
        .args(["build", "--target", target, "--emit-psi"])
        .arg(&artifact);
    with_cli_args(&mut compiler, &project.cli_args, CliCommand::Build);
    with_source_inputs(&mut compiler, &project.source_inputs);
    compiler
        .arg(entry)
        .current_dir(scratch)
        .stdin(Stdio::null());
    let output = execution::output(&mut compiler, evidence, "emit-psi")?;
    if !output.status.success() {
        return Err(format!(
            "publication {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    if !artifact.is_file() {
        return Err("publication did not produce program.psi".into());
    }
    Ok(SavedProgram {
        path: artifact,
        publication: output.stdout,
    })
}

pub(super) fn same_psi(source: &Observation, saved: &Observation) -> Result<(), String> {
    // Native exit statuses can lose information. Both interpreters have
    // the complete termination record, including return versus exit zero.
    if source.termination != saved.termination {
        return Err(format!("{} vs {}", source.termination, saved.termination));
    }
    equal_bytes("stdout", &source.stdout, &saved.stdout)?;
    equal_bytes("stderr", &source.stderr, &saved.stderr)?;
    file_outputs::compare(&source.files, &saved.files)
}

#[derive(Clone, Copy)]
enum Execution {
    Native,
    SourcePsi,
    SavedPsi,
    TrustedPsi,
}

pub(super) fn compare(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    entry: &Path,
    target: &str,
    evidence: &Path,
    input: Option<&Path>,
    oracle: &Oracle,
    saved_psi: bool,
) -> Result<super::hosted::Verdict, String> {
    if (target != host_target() && !super::wasm::is_wasm_target(target)) || target == "unsupported"
    {
        return Err(format!(
            "native/Psi execution requires host target {} or a supported Wasm target, requested {target}",
            host_target()
        ));
    }
    fs::create_dir_all(evidence).map_err(|e| format!("{}: {e}", evidence.display()))?;
    let snapshot = evidence.join("stdin");
    if let Some(path) = input {
        fs::copy(path, &snapshot).map_err(|e| format!("capture {}: {e}", path.display()))?;
    }
    // Each producer publishes once. Both readers receive those exact bytes.
    let artifact = saved_psi.then(|| {
        if cli.fixture.is_some() {
            return Err("fixture host requires source and cannot execute saved Psi".to_owned());
        }
        emit_psi(cli, project, entry, target, evidence)
    });
    let run = |reader: SampleCompiler<'_>,
               name: &str,
               execution: Execution|
     -> Result<Observation, String> {
        let source = if matches!(execution, Execution::Native) {
            "native"
        } else {
            "psi"
        };
        let scratch = evidence.join(format!("{name}-cwd"));
        fs::create_dir(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
        let directory = evidence.join(format!("{name}-outputs"));
        let stdin = match input {
            Some(_) => fs::File::open(&snapshot)
                .map(Stdio::from)
                .map_err(|e| format!("{}: {e}", snapshot.display()))?,
            None => Stdio::null(),
        };
        if matches!(execution, Execution::Native) {
            run_artifact(
                cli, project, entry, target, &scratch, &directory, evidence, stdin,
            )?;
        } else {
            let saved = matches!(execution, Execution::SavedPsi | Execution::TrustedPsi);
            let mut cmd = if let Some(fixture) = cli.fixture {
                if saved || cli.peer.is_some() {
                    return Err("fixture host only supports Rust source execution".into());
                }
                let mut cmd = Command::new(&fixture.host);
                cli.configure(&mut cmd);
                fixture.configure_loader(&mut cmd)?;
                if with_cli_args(&mut cmd, &project.cli_args, CliCommand::Run)
                    .get_args()
                    .next()
                    .is_some()
                {
                    return Err("test host does not implement the selected run options".into());
                }
                cmd.arg(entry)
                    .arg(&directory)
                    .arg(fixture.library_names()?)
                    .arg(if fixture.scratch_filesystem {
                        "scratch-directory"
                    } else {
                        "unprovided"
                    })
                    .arg(fixture.allows_memset.to_string())
                    .arg(fixture.allows_host_audio.to_string())
                    .arg(fixture.retained_native_image.to_string())
                    .arg(
                        project
                            .psi_work_budget
                            .map_or(10_000_000, std::num::NonZeroU64::get)
                            .to_string(),
                    )
                    .args(&project.source_inputs);
                cmd
            } else {
                let mut cmd = reader.command();
                cmd.args(["run", "--target", target, "--outputs"])
                    .arg(&directory);
                if let Some(budget) = project.psi_work_budget {
                    cmd.arg("--psi-work-budget").arg(budget.to_string());
                }
                if saved {
                    let artifact = artifact
                        .as_ref()
                        .ok_or("missing publication")?
                        .as_ref()
                        .map_err(Clone::clone)?;
                    with_cli_args(&mut cmd, &project.cli_args, CliCommand::RunSaved);
                    if matches!(execution, Execution::TrustedPsi) {
                        cmd.args(["--trusted-artifact", artifact.manifest()?]);
                    }
                    cmd.arg(&artifact.path);
                } else {
                    with_cli_args(&mut cmd, &project.cli_args, CliCommand::Run);
                    with_source_inputs(&mut cmd, &project.source_inputs);
                    cmd.arg(entry);
                }
                cmd
            };
            cmd.current_dir(&scratch).stdin(stdin);
            let output = execution::output(&mut cmd, evidence, &format!("run-{name}"))?;
            if !output.status.success() {
                return Err(format!(
                    "command {}: {} {}",
                    output.status,
                    Observation::read(&directory, source)
                        .err()
                        .unwrap_or_default(),
                    String::from_utf8_lossy(&output.stderr),
                ));
            }
        }
        let mut observation = Observation::read(&directory, source)?;
        observation.files =
            file_outputs::collect(&scratch, &oracle.files, &directory.join("files"))?;
        Ok(observation)
    };
    let native = run(cli, "native", Execution::Native);
    let psi = run(cli, "psi", Execution::SourcePsi);
    let mut reads = Vec::new();
    if saved_psi {
        for (reader, contained, trusted) in [
            (Some(cli.path), "saved-psi", "trusted-psi"),
            (cli.peer, "cross-psi", "cross-trusted-psi"),
        ] {
            let Some(path) = reader else { continue };
            let reader = SampleCompiler { path, ..cli };
            reads.push((contained, run(reader, contained, Execution::SavedPsi)));
            if cli.peer.is_some() {
                reads.push((trusted, run(reader, trusted, Execution::TrustedPsi)));
            }
        }
    }
    let mut failures = Vec::new();
    for (name, observation) in [("native", &native), ("Psi", &psi)]
        .into_iter()
        .chain(reads.iter().map(|(name, out)| (*name, out)))
    {
        match observation {
            Ok(observation) => {
                if let Err(reason) = oracle.check(observation) {
                    failures.push(format!("{name} expectation: {reason}"));
                }
            }
            Err(reason) => failures.push(format!("{name} execution: {reason}")),
        }
    }
    for (label, execution) in reads {
        if let (Ok(source), Ok(read)) = (&psi, execution)
            && let Err(reason) = same_psi(source, &read)
        {
            failures.push(format!("{label} comparison: {reason}"));
        }
    }
    let comparison = match (&native, &psi) {
        (Ok(native), Ok(psi)) => agreement(native, psi),
        _ => Err("unavailable: both observations are required".into()),
    };
    if let Err(reason) = &comparison {
        failures.push(format!("comparison: {reason}"));
    } else if !failures.is_empty() {
        failures.push("comparison: native and Psi agree".into());
    }
    if !failures.is_empty() {
        return Err(failures.join("; "));
    }
    let psi = psi?;
    let status = match psi.exit {
        Some(0) if psi.returned_unit => "pass (native wait status 0, Psi returned unit)".into(),
        Some(code) => format!("pass (native exit {code}, Psi exit {code})"),
        None => format!("pass (native and Psi {})", psi.termination),
    };
    Ok(super::hosted::Verdict::program(status, psi))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn saved_program_requires_one_complete_producer_identity() {
        let id = "aB09".repeat(16);
        let mut program = SavedProgram {
            path: "absent.psi".into(),
            publication: format!("target: linux_x86_64\nPsi manifest {id}\r\n").into_bytes(),
        };
        assert_eq!(program.manifest().unwrap(), id);
        for output in [
            id.clone(),
            format!("Psi manifest {}", &id[1..]),
            format!("Psi manifest {id}0"),
            format!("Psi manifest z{}", &id[1..]),
            format!("Psi manifest {id}\nPsi manifest {id}"),
        ] {
            program.publication = output.into_bytes();
            assert!(program.manifest().is_err());
        }
    }

    #[test]
    fn paired_programs_compare_raw_streams_and_exact_termination() {
        use super::super::hosted::{self, Verdict};
        let dir = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(dir.join("stderr"), []).unwrap();
        let one = |termination: &str, bytes: &[u8]| {
            fs::write(dir.join("stdout"), bytes).unwrap();
            fs::write(dir.join("termination.tsv"), termination).unwrap();
            Ok(Verdict::program(
                "pass".into(),
                Observation::read(&dir, "psi").unwrap(),
            ))
        };
        let reference = || one("psi\treturn\n", &[0xff]);
        assert!(hosted::compare(reference(), reference()).is_ok());
        assert!(hosted::compare(reference(), one("psi\texit\t0\n", &[0xff])).is_err());
        assert!(
            hosted::compare(reference(), one("psi\treturn\n", &[0xfe]))
                .unwrap_err()
                .contains("stdout differs")
        );
        assert!(hosted::compare(reference(), Ok(Verdict::status("pass"))).is_err());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn compare_recorded_exits_crashes_and_incomplete_runs() {
        let dir = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(dir.join("stdout"), []).unwrap();
        fs::write(dir.join("stderr"), []).unwrap();
        let read = |source: &str, record: &str| {
            fs::write(dir.join("termination.tsv"), record).unwrap();
            Observation::read(&dir, source)
        };
        let native_zero =
            read("native", "native\texit\t0\tother\tprocess-exit-possible\n").unwrap();
        let psi_return = read("psi", "psi\treturn\n").unwrap();
        let mut saved = read("psi", "psi\treturn\n").unwrap();
        same_psi(&psi_return, &saved).unwrap();
        saved.stderr.push(0xff);
        assert!(
            same_psi(&psi_return, &saved)
                .unwrap_err()
                .contains("stderr differs")
        );
        let zero = read("psi", "psi\texit\t0\n").unwrap();
        let returned = read("native", "native\treturn\tother\tprocess-exit-possible\n").unwrap();
        agreement(&returned, &psi_return).unwrap();
        assert!(agreement(&returned, &zero).is_err());
        assert!(same_psi(&psi_return, &zero).is_err());
        for code in [0, 326] {
            let native = read(
                "native",
                &format!("native\texplicit-exit\t{code}\tother\tprocess-exit-possible\n"),
            )
            .unwrap();
            let explicit = read("psi", &format!("psi\texit\t{code}\n")).unwrap();
            agreement(&native, &explicit).unwrap();
            assert!(agreement(&native, &psi_return).is_err());
            let other = read("psi", &format!("psi\texit\t{}\n", code ^ 256)).unwrap();
            assert!(agreement(&native, &other).is_err());
        }
        assert!(
            agreement(&native_zero, &psi_return)
                .unwrap_err()
                .contains("cannot establish")
        );
        let known_return =
            read("native", "native\texit\t0\tother\tprocess-exit-excluded\n").unwrap();
        agreement(&known_return, &psi_return).unwrap();
        for code in [0, 23, 279, -1] {
            let host = if cfg!(unix) { code & 255 } else { code };
            let native = read(
                "native",
                &format!("native\texit\t{host}\tother\tprocess-exit-possible\n"),
            )
            .unwrap();
            let explicit = read("psi", &format!("psi\texit\t{code}\n")).unwrap();
            let comparison = agreement(&native, &explicit);
            if cfg!(unix) {
                assert!(comparison.unwrap_err().contains("only the low byte"));
            } else if code == 0 {
                assert!(comparison.unwrap_err().contains("distinguish"));
            } else {
                comparison.unwrap();
            }
        }
        // A host that cannot attribute a libc exit still refuses; the verdict names why.
        fs::write(
            dir.join(EXIT_LIMITATION_FILE),
            process_exit::UNTRACEABLE_FOREIGN_EXIT,
        )
        .unwrap();
        let untraced = read("native", "native\texit\t0\tother\tprocess-exit-possible\n").unwrap();
        let psi_exit_zero = read("psi", "psi\texit\t0\n").unwrap();
        let refusal = agreement(&untraced, &psi_exit_zero).unwrap_err();
        assert!(refusal.starts_with("unavailable: "), "{refusal}");
        assert!(
            refusal.contains("strace cannot print stack traces"),
            "{refusal}"
        );
        fs::remove_file(dir.join(EXIT_LIMITATION_FILE)).unwrap();
        let signed_zero = read(
            "native",
            "native\tsigned-zero\tother\tprocess-exit-possible\n",
        )
        .unwrap();
        let psi_256 = read("psi", "psi\texit\t256\n").unwrap();
        assert!(
            agreement(&signed_zero, &psi_256)
                .unwrap_err()
                .contains("signed exit status 0")
        );
        let psi_0 = read("psi", "psi\texit\t0\n").unwrap();
        assert!(
            agreement(&signed_zero, &psi_0)
                .unwrap_err()
                .contains("cannot distinguish")
        );
        let native_trap =
            read("native", "native\tsignal\t4\ttrap\tprocess-exit-excluded\n").unwrap();
        let psi_trap = read("psi", "psi\tcrash\tTrap\n").unwrap();
        assert!(agreement(&native_trap, &psi_trap).is_ok());
        assert!(agreement(&native_zero, &psi_trap).is_err());
        let psi_abort = read("psi", "psi\tcrash\tAbort\n").unwrap();
        assert!(
            agreement(&native_trap, &psi_abort)
                .unwrap_err()
                .contains("unavailable")
        );
        let entry = dir.join("main.omg");
        fs::write(&entry, "// Expected exit: 0.\n").unwrap();
        fs::write(dir.join("expected_native_exit.txt"), "trap\n").unwrap();
        let project = super::super::project_at(&dir, &dir).unwrap();
        let oracle = Oracle::load(&project, &entry, "linux_x86_64", &dir).unwrap();
        oracle.check(&native_trap).unwrap();
        oracle.check(&psi_trap).unwrap();
        for wrong in [&known_return, &psi_return, &psi_abort] {
            assert!(oracle.check(wrong).unwrap_err().contains("expected Trap"));
        }
        for kind in ["incomplete", "unavailable", "failed"] {
            let report = format!("psi\t{kind}\treason\n");
            let result = read("psi", &report);
            assert_eq!(result.err().unwrap(), format!("{kind} reason"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn resolve_native_termination_proves_unit_return_when_zero_exit_is_excluded() {
        assert_eq!(
            resolve_native_termination(None, "possible", false, true, Some(0), "other", "exit 0"),
            "return"
        );
        assert_eq!(
            resolve_native_termination(None, "possible", false, false, Some(0), "other", "exit 0"),
            "exit\t0"
        );
        assert_eq!(
            resolve_native_termination(None, "possible", false, true, Some(0), "trap", "exit 0"),
            "exit\t0"
        );
        #[cfg(target_os = "macos")]
        {
            assert_eq!(
                resolve_native_termination(
                    Some(process_exit::ExitEvidence::SignedZero),
                    "possible",
                    false,
                    true,
                    Some(0),
                    "other",
                    "exit 0",
                ),
                "return"
            );
            assert_eq!(
                resolve_native_termination(
                    Some(process_exit::ExitEvidence::SignedZero),
                    "possible",
                    false,
                    false,
                    Some(0),
                    "other",
                    "exit 0",
                ),
                "signed-zero"
            );
            assert_eq!(
                resolve_native_termination(
                    Some(process_exit::ExitEvidence::SignedZero),
                    "possible",
                    true,
                    false,
                    Some(0),
                    "other",
                    "exit 0",
                ),
                "explicit-exit\t0"
            );
            assert_eq!(
                resolve_native_termination(
                    Some(process_exit::ExitEvidence::SignedZero),
                    "possible",
                    false,
                    true,
                    Some(0),
                    "trap",
                    "exit 0",
                ),
                "signed-zero"
            );
        }
    }
}
