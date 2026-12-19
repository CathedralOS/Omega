// Prepares and executes registered test products (standalone or shared-cohort) in the Psi interpreter with bounded streams and private filesystem adapters.
use super::observation::{
    EngineError, EngineRun, FileObservation, PsiTermination, TestObservation, TestTermination,
};
use super::{TEST_FILE_CAPTURE_BYTES, standard_input};
use product_publication::{
    CompletedProduct, LoadedPsiProgram, RetainedPsiProgram, SpilledPsiProgram,
};
use source_compiler::registered_tests::{TestExpectations, TestInvocationInputs};
use std::sync::Arc;
use target::TargetProfile;
use terminal_runtime::{
    TerminalDomainExitDelegation, TerminalExecutionResult, TerminalExecutionStatus,
    TerminalFilesystemDelegation, TerminalRuntimeError, TerminalRuntimeRequest,
};

pub(super) enum PsiArtifactSource {
    Owned(Result<Option<SpilledPsiProgram>, EngineError>), // Spilled to disk to bound RSS across many single tests.
    OwnedLoaded(Result<Option<LoadedPsiProgram>, EngineError>), // Kept in memory (first test or direct portable Psi).
    Shared {
        spilled: Arc<SpilledPsiProgram>, // Shared across a cohort; reloaded once per cohort or per entry.
        entry: semantic_vocabulary::MachineId,
    },
    SharedLoaded {
        loaded: Arc<Result<LoadedPsiProgram, String>>, // Shared in-memory cohort artifact.
        entry: semantic_vocabulary::MachineId,
    },
}

pub(super) struct PreparedPsiTest {
    source: PsiArtifactSource,
    layouts: Arc<
        Result<Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>, EngineError>,
    >, // Shared across cohort entries when native image layouts were prepared.
}

pub(super) fn prepare_direct_loaded(loaded: LoadedPsiProgram) -> PreparedPsiTest {
    PreparedPsiTest {
        source: PsiArtifactSource::OwnedLoaded(Ok(Some(loaded))),
        layouts: Arc::new(Ok(None)),
    }
}

impl PreparedPsiTest {
    pub(super) fn shared_spilled(&self) -> Option<&Arc<SpilledPsiProgram>> {
        match &self.source {
            PsiArtifactSource::Shared { spilled, .. } => Some(spilled),
            PsiArtifactSource::Owned(_)
            | PsiArtifactSource::OwnedLoaded(_)
            | PsiArtifactSource::SharedLoaded { .. } => None,
        }
    }

    pub(super) fn shared_loaded(&self) -> Option<&Arc<Result<LoadedPsiProgram, String>>> {
        match &self.source {
            PsiArtifactSource::SharedLoaded { loaded, .. } => Some(loaded),
            PsiArtifactSource::Owned(_)
            | PsiArtifactSource::OwnedLoaded(_)
            | PsiArtifactSource::Shared { .. } => None,
        }
    }

    pub(super) fn cohort_entry(&self) -> Option<semantic_vocabulary::MachineId> {
        match &self.source {
            PsiArtifactSource::Shared { entry, .. }
            | PsiArtifactSource::SharedLoaded { entry, .. } => Some(*entry),
            PsiArtifactSource::Owned(_) | PsiArtifactSource::OwnedLoaded(_) => None,
        }
    }

    pub(super) fn shared_layouts(
        &self,
    ) -> &Arc<
        Result<Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>, EngineError>,
    > {
        &self.layouts
    }
}

pub(super) fn prepare_cohort_host<'program>(
    program: &'program LoadedPsiProgram,
    layouts: Option<&terminal_runtime::retained_image::PreparedNativeImageLayouts>,
    profile: TargetProfile,
    entry_id: semantic_vocabulary::MachineId,
) -> Result<terminal_runtime::retained_image::PreparedCohortHost<'program>, EngineError> {
    let target = profile.target_name();
    let x86_flags = match terminal_runtime::capture_host_x86_flags(target) {
        Ok(flags) => flags,
        Err(error) => return Err(EngineError::Unavailable(error.to_string())),
    };
    let entry =
        terminal_runtime::CohortTestEntry::from_authorized(program.authorized_artifact(), entry_id)
            .map_err(|reason| EngineError::Failed(reason.to_owned()))?;
    terminal_runtime::retained_image::PreparedCohortHost::prepare(
        program.psi_artifact(),
        target,
        program.runtime_provisions(),
        x86_flags,
        terminal_runtime::capture_host_cpu_features(target),
        terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(target),
        layouts,
        entry,
    )
    .map_err(map_runtime_error)
}

pub(super) fn prepare(report: &CompletedProduct, profile: TargetProfile) -> PreparedPsiTest {
    let program = spill_psi_program(report.retain_psi_program());
    let layouts = Arc::new(prepare_layouts(report, profile));
    PreparedPsiTest {
        source: PsiArtifactSource::Owned(program),
        layouts,
    }
}

pub(super) fn prepare_loaded(report: &CompletedProduct, profile: TargetProfile) -> PreparedPsiTest {
    let program = load_psi_program(report.retain_psi_program());
    let layouts = Arc::new(prepare_layouts(report, profile));
    PreparedPsiTest {
        source: PsiArtifactSource::OwnedLoaded(program),
        layouts,
    }
}

pub(super) fn prepare_owned(report: CompletedProduct, profile: TargetProfile) -> PreparedPsiTest {
    let layouts = Arc::new(prepare_layouts(&report, profile));
    let program = spill_psi_program(report.into_retained_psi_program());
    PreparedPsiTest {
        source: PsiArtifactSource::Owned(program),
        layouts,
    }
}

pub(super) fn prepare_owned_loaded(
    report: CompletedProduct,
    profile: TargetProfile,
) -> PreparedPsiTest {
    let layouts = Arc::new(prepare_layouts(&report, profile));
    let program = load_psi_program(report.into_retained_psi_program());
    PreparedPsiTest {
        source: PsiArtifactSource::OwnedLoaded(program),
        layouts,
    }
}

pub(super) fn prepare_layouts(
    report: &CompletedProduct,
    profile: TargetProfile,
) -> Result<Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>, EngineError> {
    report
        .retained_native_artifact()
        .map(|image| terminal_runtime::retained_image::prepare(image, profile.target_name()))
        .transpose()
        .map_err(map_runtime_error)
}

pub(super) fn spill_psi_program(
    program: Option<RetainedPsiProgram>,
) -> Result<Option<SpilledPsiProgram>, EngineError> {
    program
        .map(RetainedPsiProgram::spill)
        .transpose()
        .map_err(EngineError::Failed)
}

pub(super) fn load_psi_program(
    program: Option<RetainedPsiProgram>,
) -> Result<Option<LoadedPsiProgram>, EngineError> {
    program
        .map(RetainedPsiProgram::into_loaded)
        .transpose()
        .map_err(EngineError::Failed)
}

pub(super) fn prepare_cohort_entry(
    spilled: Arc<SpilledPsiProgram>,
    layouts: Arc<
        Result<Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>, EngineError>,
    >,
    entry: semantic_vocabulary::MachineId,
) -> PreparedPsiTest {
    PreparedPsiTest {
        source: PsiArtifactSource::Shared { spilled, entry },
        layouts,
    }
}

pub(super) fn prepare_cohort_loaded_entry(
    loaded: Arc<Result<LoadedPsiProgram, String>>,
    layouts: Arc<
        Result<Option<terminal_runtime::retained_image::PreparedNativeImageLayouts>, EngineError>,
    >,
    entry: semantic_vocabulary::MachineId,
) -> PreparedPsiTest {
    PreparedPsiTest {
        source: PsiArtifactSource::SharedLoaded { loaded, entry },
        layouts,
    }
}

fn map_runtime_error(error: TerminalRuntimeError) -> EngineError {
    if let Some(reason) = error.sponsor_exhaustion() {
        EngineError::Incomplete(reason.to_owned())
    } else if matches!(error, TerminalRuntimeError::FileObservation(_)) {
        EngineError::Incomplete(error.to_string())
    } else if error.unavailable_before_guest_effects() {
        EngineError::Unavailable(error.to_string())
    } else {
        EngineError::Failed(error.to_string())
    }
}

#[derive(Clone, Copy)]
pub(super) struct TestInterpreter<'run, 'host, 'program> {
    pub shared_loaded: Option<&'run Result<LoadedPsiProgram, String>>, // Preloaded cohort program reused across entries.
    pub cohort_session:
        Option<&'run terminal_runtime::retained_image::PreparedCohortSession<'host, 'program>>, // Reusable cohort host session when running multiple entries.
    pub work_budget: u64,
}

pub(super) fn execute(
    prepared: Option<PreparedPsiTest>,
    interpreter: TestInterpreter<'_, '_, '_>,
    profile: TargetProfile,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
) -> EngineRun {
    let TestInterpreter {
        shared_loaded,
        cohort_session,
        work_budget,
    } = interpreter;
    let Some(prepared) = prepared else {
        return Err(EngineError::Failed(
            "the test report lost its Psi artifact".to_owned(),
        ));
    };
    let layouts = prepared.layouts.as_ref().as_ref().map_err(Clone::clone)?;
    let (owned_program, shared_loaded_owner, cohort_entry);
    let program: &LoadedPsiProgram = match prepared.source {
        PsiArtifactSource::Owned(program) => {
            let Some(spilled) = program? else {
                return Err(EngineError::Failed(
                    "the test report lost its Psi artifact".to_owned(),
                ));
            };
            owned_program = spilled.reload().map_err(EngineError::Failed)?;
            cohort_entry = None;
            &owned_program
        }
        PsiArtifactSource::OwnedLoaded(program) => {
            let Some(loaded) = program? else {
                return Err(EngineError::Failed(
                    "the test report lost its Psi artifact".to_owned(),
                ));
            };
            owned_program = loaded;
            cohort_entry = None;
            &owned_program
        }
        PsiArtifactSource::Shared { spilled, entry } => {
            cohort_entry = Some(entry);
            if let Some(preloaded) = shared_loaded {
                preloaded
                    .as_ref()
                    .map_err(|error| EngineError::Failed(error.clone()))?
            } else {
                owned_program = spilled.reload().map_err(EngineError::Failed)?;
                &owned_program
            }
        }
        PsiArtifactSource::SharedLoaded { loaded, entry } => {
            cohort_entry = Some(entry);
            if let Some(preloaded) = shared_loaded {
                preloaded
                    .as_ref()
                    .map_err(|error| EngineError::Failed(error.clone()))?
            } else {
                shared_loaded_owner = loaded;
                shared_loaded_owner
                    .as_ref()
                    .as_ref()
                    .map_err(|error| EngineError::Failed(error.clone()))?
            }
        }
    };
    let artifact = program.psi_artifact();
    let limits = crate::NativeEntryLimits::INSTALLED;
    let target = profile.target_name();
    let x86_flags = match terminal_runtime::capture_host_x86_flags(target) {
        Ok(flags) => flags,
        Err(error) => return Err(EngineError::Unavailable(error.to_string())),
    };
    let (filesystem, windows_private_root) = prepare_filesystem(profile, inputs, expected)?;
    let request = TerminalRuntimeRequest {
        entry: None,
        native_provider: None,
        native_services: terminal_runtime::TerminalNativeServiceDelegation::Unprovided,
        filesystem,
        x86_flags,
        cpu_features: terminal_runtime::capture_host_cpu_features(target),
        memory_ordering: terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(
            target,
        ),
        artifact,
        target: Some(target),
        provisions: program.runtime_provisions(),
        provider_proposal: None,
        work_budget,
        domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
        output_limits: Some(terminal_runtime::TerminalOutputLimits {
            stdout_bytes: limits.capture.stdout_bytes,
            stderr_bytes: limits.capture.stderr_bytes,
            combined_bytes: usize::try_from(limits.combined_output_bytes).unwrap_or(usize::MAX),
        }),
        standard_input: standard_input(inputs, profile)
            .map(|bytes| Box::new(std::io::Cursor::new(bytes)) as Box<dyn std::io::Read + Send>),
        clock: None,
        program_launch: Default::default(),
        guest_arguments: Vec::new(),
        containment: None,
    };
    let observation = match cohort_entry {
        Some(entry_id) => {
            let entry = terminal_runtime::CohortTestEntry::from_authorized(
                program.authorized_artifact(),
                entry_id,
            )
            .map_err(|reason| EngineError::Failed(reason.to_owned()))?;
            if let Some(session) = cohort_session {
                session.execute_entry(request, entry)
            } else {
                terminal_runtime::retained_image::execute_prepared_cohort_entry(
                    request,
                    layouts.as_ref(),
                    entry,
                )
            }
        }
        None => terminal_runtime::retained_image::execute_prepared(request, layouts.as_ref()),
    }
    .map_err(map_runtime_error)?;
    let termination = match observation.status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
            PsiTermination::Returned
        }
        TerminalExecutionStatus::Crashed(crash) => PsiTermination::Crashed(crash.cause),
        TerminalExecutionStatus::ExternalCompletion(completion) => {
            PsiTermination::Exited(completion.return_code)
        }
        TerminalExecutionStatus::SponsorExhausted(exhaustion) => {
            return Err(EngineError::Incomplete(exhaustion.to_string()));
        }
        status @ TerminalExecutionStatus::Complete(_)
        | status @ TerminalExecutionStatus::AwaitingEffect(_)
        | status @ TerminalExecutionStatus::HostComputationPending(_) => {
            return Err(EngineError::Failed(format!(
                "did not return normally: {status:?}"
            )));
        }
    };
    let files = match windows_private_root {
        Some(private_root) => collect_windows_private_files(private_root, expected)?,
        None => observation
            .files
            .into_iter()
            .map(|(path, bytes)| (path, FileObservation::from_option(bytes)))
            .collect(),
    };
    Ok(TestObservation {
        termination: TestTermination::Psi(termination),
        stdout: observation.stdout,
        stderr: observation.stderr,
        files,
    })
}

/// Executes a standalone side-table-published Psi test artifact (`PSITERM\0`)
/// directly on `terminal_runtime::execute` without constructing `TypedTrees` or
/// a native `CompletedProduct`.
#[cfg(test)]
pub(super) fn execute_side_table_artifact(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    profile: TargetProfile,
    work_budget: u64,
) -> EngineRun {
    let limits = crate::NativeEntryLimits::INSTALLED;
    let target = profile.target_name();
    let x86_flags = match terminal_runtime::capture_host_x86_flags(target) {
        Ok(flags) => flags,
        Err(error) => return Err(EngineError::Unavailable(error.to_string())),
    };
    let request = TerminalRuntimeRequest {
        entry: None,
        native_provider: None,
        native_services: terminal_runtime::TerminalNativeServiceDelegation::Unprovided,
        filesystem: TerminalFilesystemDelegation::StandardStreamsOnly,
        x86_flags,
        cpu_features: terminal_runtime::capture_host_cpu_features(target),
        memory_ordering: terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(
            target,
        ),
        artifact,
        target: Some(target),
        provisions: None,
        provider_proposal: None,
        work_budget,
        domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
        output_limits: Some(terminal_runtime::TerminalOutputLimits {
            stdout_bytes: limits.capture.stdout_bytes,
            stderr_bytes: limits.capture.stderr_bytes,
            combined_bytes: usize::try_from(limits.combined_output_bytes).unwrap_or(usize::MAX),
        }),
        standard_input: None,
        clock: None,
        program_launch: Default::default(),
        guest_arguments: Vec::new(),
        containment: None,
    };
    let observation = terminal_runtime::execute(request).map_err(map_runtime_error)?;
    let termination = match observation.status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
            PsiTermination::Returned
        }
        TerminalExecutionStatus::Crashed(crash) => PsiTermination::Crashed(crash.cause),
        TerminalExecutionStatus::ExternalCompletion(completion) => {
            PsiTermination::Exited(completion.return_code)
        }
        TerminalExecutionStatus::SponsorExhausted(exhaustion) => {
            return Err(EngineError::Incomplete(exhaustion.to_string()));
        }
        status @ TerminalExecutionStatus::Complete(_)
        | status @ TerminalExecutionStatus::AwaitingEffect(_)
        | status @ TerminalExecutionStatus::HostComputationPending(_) => {
            return Err(EngineError::Failed(format!(
                "did not return normally: {status:?}"
            )));
        }
    };
    Ok(TestObservation {
        termination: TestTermination::Psi(termination),
        stdout: observation.stdout,
        stderr: observation.stderr,
        files: Vec::new(),
    })
}

fn prepare_filesystem(
    profile: TargetProfile,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
) -> Result<
    (
        TerminalFilesystemDelegation,
        Option<platform_custody::temporary_directory::TemporaryDirectory>,
    ),
    EngineError,
> {
    if !inputs.private_filesystem {
        return Ok((TerminalFilesystemDelegation::StandardStreamsOnly, None));
    }
    // Unix and Wasm targets use the in-memory virtual private filesystem; Windows hosts
    // back the private root with a seeded temporary directory mapped at `/`.
    if matches!(
        profile,
        TargetProfile::LinuxX64
            | TargetProfile::LinuxArm64
            | TargetProfile::MacosArm64
            | TargetProfile::MacosX64
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm32WasiP2
    ) {
        return Ok((
            TerminalFilesystemDelegation::Private {
                initial_files: inputs.files.iter().cloned().collect(),
                output_paths: expected
                    .files
                    .iter()
                    .map(|(path, _)| path.clone())
                    .collect(),
                capture_bytes: TEST_FILE_CAPTURE_BYTES,
            },
            None,
        ));
    }
    #[cfg(windows)]
    if matches!(
        profile,
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
    ) && TargetProfile::host_if_supported() == Some(profile)
    {
        return prepare_windows_private_filesystem(inputs);
    }
    Err(EngineError::Unavailable(
        "the target has no private filesystem adapter".into(),
    ))
}

#[cfg(windows)]
fn contains_sorted_file_path<T>(files: &[(Vec<u8>, T)], path: &[u8]) -> bool {
    let Some(first) = files.first() else {
        return false;
    };
    match first.0.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = files.len() - 1;
    if last_index == 0 {
        return false;
    }
    match files[last_index].0.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    files[1..last_index]
        .binary_search_by(|(existing, _)| existing.as_slice().cmp(path))
        .is_ok()
}

#[cfg(windows)]
fn prepare_windows_private_filesystem(
    inputs: &TestInvocationInputs,
) -> Result<
    (
        TerminalFilesystemDelegation,
        Option<platform_custody::temporary_directory::TemporaryDirectory>,
    ),
    EngineError,
> {
    use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
    use std::io::Write;

    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "test-psi-private",
        false,
    )
    .map_err(|error| {
        EngineError::Unavailable(format!("cannot create a private test directory: {error}"))
    })?;
    let mut total = 0usize;
    for (path, bytes) in &inputs.files {
        let relative = validate_windows_private_path(path)?;
        total = total.checked_add(bytes.len()).ok_or_else(|| {
            EngineError::Failed("initial files exceed the private filesystem's capacity".into())
        })?;
        if total > TEST_FILE_CAPTURE_BYTES {
            return Err(EngineError::Failed(
                "initial files exceed the private filesystem's capacity".into(),
            ));
        }
        for (index, &byte) in path.iter().enumerate() {
            if byte == b'/' && contains_sorted_file_path(&inputs.files, &path[..index]) {
                return Err(EngineError::Failed(
                    "an initial file is also a parent directory".into(),
                ));
            }
        }
        let target_path = directory.path().join(&relative);
        if let Some(parent) = target_path.parent() {
            std::fs::create_dir_all(parent).map_err(|error| {
                EngineError::Failed(format!("cannot create seeded parent directory: {error}"))
            })?;
        }
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&target_path)
            .map_err(|error| EngineError::Failed(format!("cannot seed private file: {error}")))?;
        file.write_all(bytes)
            .map_err(|error| EngineError::Failed(format!("cannot write seeded file: {error}")))?;
    }
    let mut mappings = DirectoryMappings::default();
    mappings
        .grant(directory.path(), "/", DirectoryAccess::ReadWrite)
        .map_err(|error| {
            EngineError::Unavailable(format!("cannot bind private test directory: {error}"))
        })?;
    Ok((
        TerminalFilesystemDelegation::Mapped(mappings),
        Some(directory),
    ))
}

#[cfg(windows)]
fn validate_windows_private_path(path: &[u8]) -> Result<std::path::PathBuf, EngineError> {
    if path.len() >= 4096
        || path.contains(&0)
        || !path
            .split(|&byte| byte == b'/')
            .all(|part| !part.is_empty() && part.len() <= 255 && part != b"." && part != b"..")
    {
        return Err(EngineError::Failed(
            "private file needs a canonical relative byte path".into(),
        ));
    }
    let text = std::str::from_utf8(path)
        .map_err(|_| EngineError::Failed("Windows private file path must be valid UTF-8".into()))?;
    if text.contains('\\') || text.contains(':') {
        return Err(EngineError::Failed(
            "Windows private file path cannot contain separators or drive qualifiers".into(),
        ));
    }
    let mut relative = std::path::PathBuf::new();
    for segment in text.split('/') {
        relative.push(segment);
    }
    Ok(relative)
}

#[cfg(windows)]
fn collect_windows_private_files(
    directory: platform_custody::temporary_directory::TemporaryDirectory,
    expected: &TestExpectations,
) -> Result<Vec<(Vec<u8>, FileObservation)>, EngineError> {
    use std::io::Read;
    use std::os::windows::fs::MetadataExt;

    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
    let mut remaining = TEST_FILE_CAPTURE_BYTES;
    let mut observed = Vec::with_capacity(expected.files.len());
    for (path, _) in &expected.files {
        let relative = validate_windows_private_path(path).map_err(|err| match err {
            EngineError::Failed(reason)
            | EngineError::Incomplete(reason)
            | EngineError::Unavailable(reason) => {
                EngineError::Incomplete(format!("cannot observe declared files: {reason}"))
            }
        })?;
        // Walk each component under the private root so a guest-created reparse
        // point or non-directory ancestor cannot redirect observation outside it.
        let mut current = directory.path().to_path_buf();
        let components: Vec<_> = relative.components().collect();
        let mut absent = false;
        for (index, component) in components.iter().enumerate() {
            current.push(component);
            let is_last = index + 1 == components.len();
            let metadata = match std::fs::symlink_metadata(&current) {
                Ok(metadata) => metadata,
                Err(error)
                    if matches!(
                        error.kind(),
                        std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                    ) =>
                {
                    absent = true;
                    break;
                }
                Err(error) => {
                    return Err(EngineError::Incomplete(format!(
                        "cannot observe declared files: {error}"
                    )));
                }
            };
            if metadata.file_type().is_symlink()
                || (metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
            {
                return Err(EngineError::Incomplete(
                    "cannot observe declared files: declared output is not a regular file".into(),
                ));
            }
            if !is_last && !metadata.is_dir() {
                absent = true;
                break;
            }
            if is_last && !metadata.is_file() {
                return Err(EngineError::Incomplete(
                    "cannot observe declared files: declared output is not a regular file".into(),
                ));
            }
        }
        if absent {
            observed.push((path.clone(), FileObservation::Absent));
            continue;
        }
        let file = std::fs::File::open(&current).map_err(|error| {
            EngineError::Incomplete(format!("cannot observe declared files: {error}"))
        })?;
        let metadata = file.metadata().map_err(|error| {
            EngineError::Incomplete(format!("cannot observe declared files: {error}"))
        })?;
        if !metadata.is_file() {
            return Err(EngineError::Incomplete(
                "cannot observe declared files: declared output is not a regular file".into(),
            ));
        }
        if metadata.len() > remaining as u64 {
            return Err(EngineError::Incomplete(
                "cannot observe declared files: declared files exceed their capture allowance"
                    .into(),
            ));
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(metadata.len() as usize)
            .map_err(|error| {
                EngineError::Incomplete(format!("cannot observe declared files: {error}"))
            })?;
        // Read up to `remaining + 1` bytes so a file that grew past `metadata.len()`
        // after the metadata check is still caught by `checked_sub` below.
        file.take((remaining as u64).saturating_add(1))
            .read_to_end(&mut bytes)
            .map_err(|error| {
                EngineError::Incomplete(format!("cannot observe declared files: {error}"))
            })?;
        remaining = remaining.checked_sub(bytes.len()).ok_or_else(|| {
            EngineError::Incomplete(
                "cannot observe declared files: declared files exceed their capture allowance"
                    .into(),
            )
        })?;
        observed.push((path.clone(), FileObservation::Present(bytes)));
    }
    Ok(observed)
}

#[cfg(not(windows))]
fn collect_windows_private_files(
    _directory: platform_custody::temporary_directory::TemporaryDirectory,
    _expected: &TestExpectations,
) -> Result<Vec<(Vec<u8>, FileObservation)>, EngineError> {
    unreachable!("Windows private test directory is only created on Windows hosts")
}
