// Stages and executes registered native test executables (or delegates Wasm tests) inside bounded processes with private filesystem capture.
use super::observation::{
    EngineError, EngineRun, FileObservation, NativeTermination, TestObservation, TestTermination,
};
use super::{TEST_FILE_CAPTURE_BYTES, standard_input};
use crate::NativeEntryLimits;
use bounded_process::{
    BoundedCaptureBudget, BoundedProcessInput, BoundedProcessOutput, BoundedProcessPrepared,
    BoundedProcessRunError, run_bounded_process,
};
use product_publication::CompletedProduct;
use source_compiler::registered_tests::{TestExpectations, TestInvocationInputs};
use std::path::Path;
use std::process::Command;
use std::sync::Arc;
use target::TargetProfile;

#[derive(Debug)]
pub(super) struct NativeCapture {
    pub(super) output: BoundedProcessOutput,
    pub(super) files: Vec<Option<Vec<u8>>>, // Parallel to `expected.files`; `None` means the file was absent after exit.
}

pub(super) struct SharedCohortExecutable {
    _directory: platform_custody::temporary_directory::TemporaryDirectory, // Owns the shared cohort runner executable until every test in the cohort finishes.
    executable: Arc<Path>,
    limits: NativeEntryLimits,
}

pub(super) enum StagedNativeTest {
    Native {
        directory: platform_custody::temporary_directory::TemporaryDirectory, // Owns the published binary and `fixture/` subdir until execution finishes.
        executable: Arc<Path>,
        limits: NativeEntryLimits,
        can_exit: bool, // True if the checked Psi module can invoke explicit process exit (makes exit 0 ambiguous).
    },
    NativeCohort {
        shared: Arc<SharedCohortExecutable>,
        entry_index: usize,
        can_exit: bool, // True if this cohort entry can invoke explicit process exit (makes exit 0 ambiguous).
    },
    Wasm {
        report: CompletedProduct,
        entry: semantic_vocabulary::MachineId,
    },
}

pub(super) type PreparedNativeTest = Result<StagedNativeTest, EngineError>;

fn stage_single(
    report: CompletedProduct,
    entry: semantic_vocabulary::MachineId,
) -> PreparedNativeTest {
    if report.retained_wasm_artifact().is_some() {
        return Ok(StagedNativeTest::Wasm { report, entry });
    }
    let program = report.retained_native_program().ok_or_else(|| {
        EngineError::Failed("the scheduled native test lost its retained Psi program".into())
    })?;
    let module = program.psi_artifact().semantic_module();
    let can_exit = module.can_end_the_process_from(entry);
    let mapping_bytes = report
        .retained_native_artifact()
        .map(|artifact| artifact.object())
        .or_else(|| {
            report
                .retained_dynamic_elf_artifact()
                .map(|artifact| artifact.object())
        })
        .map_or(0, |object| object.entry_stack_mapping_bytes());
    let limits = NativeEntryLimits::for_native_entry(mapping_bytes).ok_or_else(|| {
        EngineError::Failed("native test stack exceeds the address-space limit".into())
    })?;
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "test", false,
    )
    .map_err(|error| {
        EngineError::Unavailable(format!("cannot create a test directory: {error}").into())
    })?;
    let published = report
        .publish(directory.path(), directory.path())
        .map_err(|reason| EngineError::Failed(format!("cannot be published: {reason}").into()))?;
    let executable: Arc<Path> = published
        .checked_native_executable_path()
        .map(Arc::from)
        .ok_or_else(|| {
            EngineError::Failed("test publication has no checked native executable".into())
        })?;
    published
        .validate_component_process_inputs(&executable)
        .map_err(|reason| EngineError::Failed(reason.into()))?;
    Ok(StagedNativeTest::Native {
        directory,
        executable,
        limits,
        can_exit,
    })
}

pub(super) fn stage_cohort(
    report: CompletedProduct,
    entries: &[semantic_vocabulary::MachineId],
) -> Vec<Option<PreparedNativeTest>> {
    if let [entry] = entries {
        return vec![Some(stage_single(report, *entry))];
    }
    let staged = (|| -> Result<(Arc<SharedCohortExecutable>, Vec<bool>), EngineError> {
        let program = report.retained_native_program().ok_or_else(|| {
            EngineError::Failed("the scheduled native test lost its retained Psi program".into())
        })?;
        let module = program.psi_artifact().semantic_module();
        let entry_can_exit: Vec<bool> = entries
            .iter()
            .map(|&entry| module.can_end_the_process_from(entry))
            .collect();
        let mapping_bytes = report
            .retained_native_artifact()
            .map(|artifact| artifact.object())
            .or_else(|| {
                report
                    .retained_dynamic_elf_artifact()
                    .map(|artifact| artifact.object())
            })
            .map_or(0, |object| object.entry_stack_mapping_bytes());
        let limits = NativeEntryLimits::for_native_entry(mapping_bytes).ok_or_else(|| {
            EngineError::Failed("native test stack exceeds the address-space limit".into())
        })?;
        let directory =
            platform_custody::temporary_directory::TemporaryDirectory::create("test-cohort", false)
                .map_err(|error| {
                    EngineError::Unavailable(
                        format!("cannot create a test directory: {error}").into(),
                    )
                })?;
        let published = report
            .publish(directory.path(), directory.path())
            .map_err(|reason| {
                EngineError::Failed(format!("cannot be published: {reason}").into())
            })?;
        let executable: Arc<Path> = published
            .checked_native_executable_path()
            .map(Arc::from)
            .ok_or_else(|| {
                EngineError::Failed("test publication has no checked native executable".into())
            })?;
        published
            .validate_component_process_inputs(&executable)
            .map_err(|reason| EngineError::Failed(reason.into()))?;
        Ok((
            Arc::new(SharedCohortExecutable {
                _directory: directory,
                executable,
                limits,
            }),
            entry_can_exit,
        ))
    })();
    match staged {
        Ok((shared, entry_can_exit)) => entry_can_exit
            .into_iter()
            .enumerate()
            .map(|(entry_index, can_exit)| {
                Some(Ok(StagedNativeTest::NativeCohort {
                    shared: Arc::clone(&shared),
                    entry_index,
                    can_exit,
                }))
            })
            .collect(),
        Err(error) => (0..entries.len())
            .map(|_| Some(Err(error.clone())))
            .collect(),
    }
}

pub(super) fn execute(
    staged: Option<PreparedNativeTest>,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
    target: TargetProfile,
) -> EngineRun {
    let staged = staged.unwrap_or_else(|| {
        Err(EngineError::Failed(
            "the scheduled native test lost its retained Psi program".into(),
        ))
    })?;
    let (_owner_directory, _shared_owner, working, executable, limits, can_exit, cohort_entry) =
        match staged {
            StagedNativeTest::Wasm { report, entry } => {
                return super::wasm::execute(report, entry, inputs, expected, target);
            }
            StagedNativeTest::Native {
                directory,
                executable,
                limits,
                can_exit,
            } => {
                let working = directory.path().join("fixture");
                std::fs::create_dir(&working).map_err(|error| {
                    EngineError::Unavailable(
                        format!("cannot create the test's private working directory: {error}")
                            .into(),
                    )
                })?;
                (
                    Some(directory),
                    None,
                    working,
                    executable,
                    limits,
                    can_exit,
                    None,
                )
            }
            StagedNativeTest::NativeCohort {
                shared,
                entry_index,
                can_exit,
            } => {
                let fixture_directory =
                    platform_custody::temporary_directory::TemporaryDirectory::create(
                        "test-fixture",
                        false,
                    )
                    .map_err(|error| {
                        EngineError::Unavailable(
                            format!("cannot create the test's private working directory: {error}")
                                .into(),
                        )
                    })?;
                let working = fixture_directory.path().to_path_buf();
                let executable = Arc::clone(&shared.executable);
                let limits = shared.limits;
                (
                    Some(fixture_directory),
                    Some(shared),
                    working,
                    executable,
                    limits,
                    can_exit,
                    Some(entry_index),
                )
            }
        };
    let mut command = Command::new(&*executable);
    // Clear host env and run in a fresh per-test directory so the guest cannot observe ambient state or its own binary directory.
    // For shared cohort binaries, pass only the internal entry index, which the entry shim erases before entering guest code.
    command.env_clear().current_dir(&working);
    if let Some(entry_index) = cohort_entry {
        command.env(compiler::COHORT_ENTRY_ENV_KEY, entry_index.to_string());
    }
    let NativeCapture { output, files } = capture(
        command,
        limits,
        inputs.private_filesystem.then(|| {
            (
                working.as_path(),
                bounded_process::PrivateFilesystemFiles {
                    initial: inputs
                        .files
                        .iter()
                        .map(|(path, bytes)| (path.clone(), std::sync::Arc::clone(bytes)))
                        .collect(),
                    outputs: expected
                        .files
                        .iter()
                        .map(|(path, _)| path.clone())
                        .collect(),
                },
            )
        }),
        standard_input(inputs, target),
    )?;
    let files = expected
        .files
        .iter()
        .map(|(path, _)| path.clone())
        .zip(files.into_iter().map(FileObservation::from_option))
        .collect();
    Ok(TestObservation {
        termination: TestTermination::Native(NativeTermination {
            target,
            status: output.status.into(),
            can_exit,
        }),
        stdout: output.stdout,
        stderr: output.stderr,
        files,
    })
}

pub(super) fn capture(
    command: Command,
    limits: NativeEntryLimits,
    private_root: Option<(&std::path::Path, bounded_process::PrivateFilesystemFiles)>,
    stdin: Option<&[u8]>,
) -> Result<NativeCapture, EngineError> {
    let mut prepared =
        BoundedProcessPrepared::new(command, limits.process, "registered native test").map_err(
            |error| EngineError::Failed(format!("cannot prepare the test: {error}").into()),
        )?;
    let declared = private_root
        .map(|(scratch, files)| {
            prepared.use_private_filesystem(
                scratch,
                files,
                bounded_process::PrivateFilesystemPurpose::NativeTest,
            )
        })
        .transpose()
        .map_err(|reason| {
            EngineError::Failed(format!("cannot prepare declared files: {reason}").into())
        })?;
    let input = stdin.map_or(BoundedProcessInput::Null, |bytes| {
        BoundedProcessInput::Bytes(bytes.to_vec())
    });
    let output = run_bounded_process(
        prepared,
        input,
        limits.capture,
        BoundedCaptureBudget::new(limits.combined_output_bytes),
    )
    .map_err(|error| match error {
        BoundedProcessRunError::Spawn(reason) => {
            EngineError::Unavailable(format!("cannot start the test: {reason}").into())
        }
        BoundedProcessRunError::TimedOut { timeout } => EngineError::Incomplete(
            format!(
                "execution reached its deadline under the {timeout:?} run and cleanup allowance"
            )
            .into(),
        ),
        BoundedProcessRunError::OutputOverflow { stream, limit } => EngineError::Incomplete(
            format!(
                "{} exceeded its {limit}-byte capture allowance",
                stream.name()
            )
            .into(),
        ),
        BoundedProcessRunError::AggregateOutputOverflow { ceiling, .. } => EngineError::Incomplete(
            format!("stdout and stderr exceeded their combined {ceiling}-byte capture allowance")
                .into(),
        ),
        BoundedProcessRunError::InvalidLimits => {
            EngineError::Failed("the test sponsor supplied invalid capture limits".into())
        }
        other @ BoundedProcessRunError::WorkerSpawn { .. }
        | other @ BoundedProcessRunError::StreamCapture { .. }
        | other @ BoundedProcessRunError::InputTransfer(_)
        | other @ BoundedProcessRunError::Wait(_)
        | other @ BoundedProcessRunError::Cleanup(_)
        | other @ BoundedProcessRunError::Finalize(_)
        | other @ BoundedProcessRunError::WorkersEndedEarly => EngineError::Incomplete(
            format!("cannot collect the running test's result: {other}").into(),
        ),
    })?;
    // Check process/job limits before reading files so a guest that hit a resource
    // limit (for example Windows job active-process count) cannot pass by exiting 0.
    if let Some(limit) = output.limits_reached.first() {
        return Err(EngineError::Incomplete(
            format!("test exhausted its {limit} allowance").into(),
        ));
    }
    let files = declared
        .map(|capture| capture.collect(TEST_FILE_CAPTURE_BYTES))
        .transpose()
        .map_err(|reason| {
            EngineError::Incomplete(format!("cannot observe declared files: {reason}").into())
        })?
        .unwrap_or_default();
    Ok(NativeCapture { output, files })
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::time::Duration;

    fn shell(script: &str) -> Command {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", script]);
        command
    }

    #[test]
    fn each_execution_has_its_own_bounded_streams() {
        let mut limits = NativeEntryLimits::INSTALLED;
        limits.capture.stdout_bytes = 3;
        limits.capture.stderr_bytes = 3;
        limits.combined_output_bytes = 6;

        let run = || capture(shell("printf out; printf err >&2"), limits, None, None).unwrap();
        for NativeCapture { output, files } in [run(), run()] {
            assert!(files.is_empty());
            assert!(output.status.success());
            assert_eq!(output.stdout, b"out");
            assert_eq!(output.stderr, b"err");
        }
        let overflow = capture(shell("printf more >&2"), limits, None, None).unwrap_err();
        assert!(
            matches!(&overflow, EngineError::Incomplete(reason) if reason.contains("stderr exceeded its 3-byte capture allowance")),
            "{overflow:?}"
        );
        limits.combined_output_bytes = 5;
        let overflow =
            capture(shell("printf out; printf err >&2"), limits, None, None).unwrap_err();
        assert!(
            matches!(&overflow, EngineError::Incomplete(reason) if reason.contains("combined 5-byte capture allowance")),
            "{overflow:?}"
        );
    }

    #[test]
    fn a_signal_with_no_resource_report_keeps_its_native_status() {
        let output = capture(
            shell("kill -TERM $$"),
            NativeEntryLimits::INSTALLED,
            None,
            None,
        )
        .unwrap();
        assert_eq!(output.output.status.unix_signal(), Some(15));
        assert!(output.output.limits_reached.is_empty());
    }

    #[test]
    fn only_a_test_that_started_can_exhaust_its_deadline() {
        let mut limits = NativeEntryLimits::INSTALLED;
        limits.capture.timeout = Duration::from_secs(1);
        let timeout = capture(shell("exec sleep 20"), limits, None, None).unwrap_err();
        assert!(
            matches!(&timeout, EngineError::Incomplete(reason) if reason.contains("deadline")),
            "{timeout:?}"
        );
        let absent =
            capture(Command::new("/nonexistent/omega-test"), limits, None, None).unwrap_err();
        assert!(matches!(absent, EngineError::Unavailable(_)), "{absent:?}");
    }
}

#[cfg(all(test, windows))]
mod windows_tests {
    use super::*;

    #[test]
    fn a_returning_test_cannot_hide_a_job_limit() {
        let mut command = Command::new("cmd.exe");
        command.args(["/d", "/c", "cmd /d /c exit 0 & exit /b 0"]);
        let result = capture(command, NativeEntryLimits::INSTALLED, None, None).unwrap_err();
        assert!(
            matches!(&result, EngineError::Incomplete(reason) if reason.contains("active process count")),
            "{result:?}"
        );
    }
}
