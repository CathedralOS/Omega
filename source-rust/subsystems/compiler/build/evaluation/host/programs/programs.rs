//! Manage one Build activation's path-based launch table and runtime dispatch.
use build_program_launch::RunStatus;
use package_compilation::ProgramOutputSink;
use package_compilation::build_execution::{
    ProgramGrant, ProgramLaunchTable, RestrictedBuildBounds, RestrictedBuildRequest,
    remap_logical_program_path, validate_logical_program_path,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, IntegerValue,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use std::{path::PathBuf, sync::Mutex, time::Duration};
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageBuffer, TerminalEffectResult,
    TerminalScalarValue, TerminalStorageContents,
};

mod admission;
mod files;

#[derive(Default)]
pub(crate) struct ProgramInstallation {
    entry_name: String,
    worker: Option<PathBuf>,
    table: ProgramLaunchTable,
    runtime_cases: Option<ResultShape>,
    launched: Mutex<ProgramLaunchTable>,
    reaches_launch: bool,
    delegates_programs: bool,
}

impl ProgramInstallation {
    /// Grants that were actually launched during this activation, or all
    /// held grants if the Build reached ProgramLaunch/delegation (for reuse validation).
    pub(crate) fn used_table(&self) -> ProgramLaunchTable {
        if let Ok(launched) = self.launched.lock()
            && !launched.is_empty()
        {
            return launched.clone();
        }
        if self.reaches_launch || self.delegates_programs {
            self.table.clone()
        } else {
            ProgramLaunchTable::new()
        }
    }

    pub(crate) fn requests(
        &self,
        bounds: &RestrictedBuildBounds,
        profile: Option<target::TargetProfile>,
    ) -> impl Iterator<Item = RestrictedBuildRequest> {
        let emit = self.reaches_launch || self.delegates_programs;
        let grants: Vec<_> = if emit {
            self.table.values().cloned().collect()
        } else {
            Vec::new()
        };
        let bounds = bounds.clone();
        grants.into_iter().map(move |grant| {
            RestrictedBuildRequest::for_program(grant.meaning, bounds.clone(), profile)
        })
    }

    /// Attenuate this activation's launch table for one child registration:
    /// keep only explicitly delegated paths, verify the parent holds each one,
    /// apply child directory remaps, and forward the parent's file bindings.
    pub(crate) fn delegate(
        &self,
        requested_paths: &[String],
        remaps: &[(String, String)],
        filesystem: &std::sync::Arc<super::filesystem::TerminalBuildFilesystemHost>,
    ) -> Result<ProgramLaunchTable, String> {
        if requested_paths.is_empty() {
            return Ok(ProgramLaunchTable::new());
        }
        let mut child_table = ProgramLaunchTable::new();
        for path in requested_paths {
            validate_logical_program_path(path)?;
            let parent_grant = self.table.get(path).ok_or_else(|| {
                format!(
                    "Build `{}` cannot delegate ungranted program `{path}`",
                    self.entry_name
                )
            })?;
            let child_path = remap_logical_program_path(path, remaps)?;
            let forwarded = if let Some(files) = &parent_grant.files {
                Some(std::sync::Arc::clone(files))
            } else if !parent_grant.meaning.readable.is_empty()
                || !parent_grant.meaning.writable.is_empty()
            {
                Some(filesystem.forward_program_files(&parent_grant.meaning)?)
            } else {
                None
            };
            let child_grant = parent_grant.remapped(child_path, forwarded)?;
            child_table.insert(child_grant)?;
        }
        Ok(child_table)
    }

    pub(crate) fn uses_files(&self) -> bool {
        self.table.values().any(|grant| {
            grant.files.is_none()
                && (!grant.meaning.readable.is_empty() || !grant.meaning.writable.is_empty())
        })
    }

    fn record_launch(&self, grant: &ProgramGrant) {
        if let Ok(mut launched) = self.launched.lock()
            && launched.get(grant.logical_path()).is_none()
        {
            let _ = launched.insert(grant.clone());
        }
    }
}

#[derive(PartialEq, Eq)]
struct ResultShape {
    id: StructuralTypeId,
    exited: StructuralCaseId,
    status: StructuralFieldId,
    failed: StructuralCaseId,
    abnormal: StructuralCaseId,
    timeout: StructuralCaseId,
}

impl ResultShape {
    fn new(module: &terminal_psi::TerminalModule, id: StructuralTypeId) -> Result<Self, String> {
        let decl = module
            .types
            .structural_types
            .iter()
            .find(|r| r.id == id)
            .ok_or("lost program result type")?;
        let terminal_psi::StructuralTypeShape::Sum { cases } = &decl.shape else {
            return Err("launcher result must be a sum".into());
        };
        let case = |name: &str| {
            cases
                .iter()
                .find(|c| module.identities.text(c.identity) == Some(name))
                .ok_or_else(|| format!("missing launcher result case `{name}`"))
        };
        let exited = case("Exited")?;
        let [status] = exited.fields.as_slice() else {
            return Err("missing launcher status field".into());
        };
        Ok(Self {
            id,
            exited: exited.id,
            status: status.id,
            failed: case("StartFailed")?.id,
            abnormal: case("AbnormalExit")?.id,
            timeout: case("TimedOut")?.id,
        })
    }

    fn finish(&self, outcome: RunStatus) -> Result<TerminalEffectResult, String> {
        let (case, fields) = match outcome {
            RunStatus::StartFailed => (self.failed, vec![]),
            RunStatus::AbnormalExit => (self.abnormal, vec![]),
            RunStatus::TimedOut => (self.timeout, vec![]),
            RunStatus::Exited(code) => (
                self.exited,
                vec![(
                    vec![Path::Field(self.status)],
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32)
                            .map_err(|e| format!("{e:?}"))?,
                        value: IntegerValue::Unsigned(u128::from(code)),
                    },
                )],
            ),
        };
        Ok(TerminalEffectResult::Aggregate(
            TerminalAggregateValue::from_scalars(self.id, Some(case), fields),
        ))
    }
}

pub(super) fn read_borrowed_byte_views(
    storage: &[TerminalBoundaryStorageBuffer],
    expected_argument_index: usize,
    max_items: usize,
    max_total_bytes: usize,
    label: &str,
) -> Result<Option<Vec<Vec<u8>>>, String> {
    let [TerminalBoundaryStorageBuffer::Structural(argument)] = storage else {
        return Err(format!("{label} requires one shared byte-view array"));
    };
    if argument.argument_index() != expected_argument_index
        || argument.access() != terminal_psi::StructuralAccess::SharedBorrow
    {
        return Err(format!("{label} array lost its borrowed access"));
    }
    let [outer] = argument.values() else {
        return Err(format!("{label} array has no retained backing"));
    };
    let TerminalStorageContents::Elements { length, values } = &outer.contents else {
        return Err(format!("{label} array has no element view"));
    };
    if !outer.path.is_empty() || *length != values.len() {
        return Err(format!("{label} array lost its checked extent"));
    }
    if *length > max_items {
        return Ok(None);
    }
    let mut items = Vec::with_capacity(*length);
    let mut bytes_left = max_total_bytes;
    for (index, value) in values.iter().enumerate() {
        let TerminalStorageContents::Bytes(bytes) = &value.contents else {
            return Err(format!("{label} element requires a byte view"));
        };
        if value.path.as_slice() != [Path::FixedIndex(index as u64)] {
            return Err(format!("{label} element lost its array position"));
        }
        let Some(remaining) = usize::checked_sub(bytes_left, bytes.len()) else {
            return Ok(None);
        };
        bytes_left = remaining;
        items.push(bytes.to_vec());
    }
    Ok(Some(items))
}

impl ProgramInstallation {
    pub(super) fn run(
        &self,
        path_bytes: &[u8],
        storage: &[TerminalBoundaryStorageBuffer],
        filesystem: &super::filesystem::TerminalBuildFilesystemHost,
    ) -> Result<TerminalEffectResult, String> {
        let logical_path = std::str::from_utf8(path_bytes).map_err(|_| {
            format!(
                "Build `{}` has no ProgramLaunch grant for non-UTF-8 logical path",
                self.entry_name
            )
        })?;
        let grant = self.table.get(logical_path).ok_or_else(|| {
            format!(
                "Build `{}` has no ProgramLaunch grant for logical path `{logical_path}`",
                self.entry_name
            )
        })?;
        let worker = self
            .worker
            .as_deref()
            .ok_or("the program supervisor is unavailable")?;
        let shape = self
            .runtime_cases
            .as_ref()
            .ok_or("internal compiler error: missing launcher result type")?;
        let Some(arguments) =
            read_borrowed_byte_views(storage, 1, 4096, 4 << 20, "launcher argument")?
        else {
            return shape.finish(RunStatus::StartFailed);
        };
        let initial: Vec<_> = match &grant.files {
            Some(files) => files
                .initial
                .iter()
                .map(|(path, bytes)| (path.clone(), std::sync::Arc::clone(bytes)))
                .collect(),
            None => filesystem
                .initial_program_files(&grant.meaning.readable)?
                .into_iter()
                .collect(),
        };
        let files = bounded_process::PrivateFilesystemFiles {
            initial,
            outputs: grant.meaning.writable.clone(),
        };
        let timeout = Duration::from_millis(grant.meaning.timeout_ms);
        self.record_launch(grant);
        let output = grant
            .image
            .run(worker, &arguments, files, timeout)
            .map_err(|e| e.to_string())?;
        if !output.outputs.is_empty() {
            match &grant.files {
                Some(files) => files
                    .output
                    .as_ref()
                    .ok_or("program returned outputs without a staging grant")?
                    .write(output.outputs)?,
                None => filesystem.write(&grant.meaning.writable, output.outputs)?,
            }
        }
        shape.finish(output.status)
    }
}
