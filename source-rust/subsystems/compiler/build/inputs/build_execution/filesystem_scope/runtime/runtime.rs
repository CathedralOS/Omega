// We own the Terminal Psi build filesystem runtime (`BuildFilesystemRuntime`)
// and its recorded effect bundle (`BuildFilesystemEffects`).
//
// Interpreter adapters supply evaluated scalar/slice operands while retaining
// their own opaque language markers. We execute reads against captured source
// snapshots, live `BoundDirectory` sources, caller-mapped directories, or
// parent-delegated filesystems, and execute append-and-seal writes against
// sponsored private `Output` staging. Every operation charges the caller's
// `EvaluationInvocationAccount` (attempt count plus storage leases) before
// mutating state and opens an attempt slot tracked by `incomplete_attempt` so
// no partial or overlapping operation can escape `finish`.

// Provenance:
// - Low-level `open`/`read`/`close` descriptor lifecycle and output sealing: `descriptors.rs`.
// - High-level `open_file`/`read_handle`/`close_handle` routing: `readers.rs`.
// - Sponsored private/staged file and directory writes: `staging.rs`.
// - Absolute guest directory mount resolution: `mapped.rs`.
// - Required-output obligations, receipts, and `finish` custody charging: `obligations.rs`.
// - Unit tests: `tests.rs` and `live_source_tests.rs`.

mod descriptors;
mod mapped;
mod obligations;
mod readers;
mod staging;
pub use readers::BuildFileError;

use super::runtime_directory::FileReader;
use super::{BUILD_OUTPUT_ROOT_IDENTITY, BUILD_SOURCE_ROOT_IDENTITY, BuildMachineFilesystemScope};
use crate::build_execution::message;
use crate::build_execution::observations::{
    BuildFilesystemAuthorizedPath, BuildFilesystemOperationAttempt, BuildFilesystemRoot,
};
use build_consent::filesystem_authority::{
    BuildOutputObligation, BuildOutputObligationState, BuildOutputReceipt, FilesystemGrantAccess,
    FilesystemGrantRootIdentity, FilesystemHostOperation, FilesystemLogicalHandleIdentity,
    FilesystemLogicalHandleInput, FilesystemLogicalHandleInputResolution,
    FilesystemLogicalHandleKind, FilesystemLogicalHandleOutput,
    FilesystemLogicalHandleOutputSource, FilesystemObservationProvider, FilesystemOpenDescriptor,
    FilesystemOperationResult, filesystem_root_relative_path_is_canonical,
};
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};

pub struct BuildFilesystemEffects {
    pub(crate) scope: BuildMachineFilesystemScope, // Admitted scope that issued this runtime.
    pub(crate) attempts: Vec<BuildFilesystemOperationAttempt>, // Ordered filesystem operation attempts.
    pub(crate) obligations: Vec<BuildOutputObligation>, // Issued required-output obligations.
    pub(crate) receipts: Vec<BuildOutputReceipt>,       // Completed required-output receipts.
    pub(crate) storage: Vec<EvaluationStorageLease>, // Metered memory leases held for the activation.
}

struct OpenFile {
    root: BuildFilesystemRoot,
    provider: FilesystemObservationProvider,
    path: Vec<u8>,
    storage: FileStorage,
    _handle: EvaluationStorageLease, // Keeps the descriptor's storage reservation alive until close.
}

enum FileStorage {
    Reader(FileReader),
    Output {
        file: std::fs::File,
        writer: FilesystemOpenDescriptor,
        extent: u64, // Bytes committed through the sponsor so far; passed to `prepare_write`.
    },
}

// :DescriptorOffset
// Logical Build file descriptors start at 3 (`slot + 3`), leaving 0/1/2
// reserved like standard POSIX stdio handles. Closed slots become `None`
// without shifting indices so existing descriptors keep stable identities.
pub struct BuildFilesystemRuntime {
    staging: super::bound_directory::BoundDirectory, // Capability-bound handle to private `build_dir`.
    account: EvaluationInvocationAccount,            // Work and storage budget charged per attempt.
    descriptors: Vec<Option<OpenFile>>, // Indexed by `descriptor - 3` (:DescriptorOffset).
    effects: BuildFilesystemEffects,
    sealed: Vec<(Vec<u8>, usize)>, // `(path, close_ordinal + 1)` for closed staging outputs.
    incomplete_attempt: Option<usize>, // Non-`None` while an attempt is in flight; blocks re-entry and `finish`.
    refused: Option<Box<str>>, // Latched fatal refusal (e.g. failed required output); poisons subsequent operations.
}

fn grant_root(root: FilesystemGrantRootIdentity) -> Result<BuildFilesystemRoot, String> {
    if root == BUILD_SOURCE_ROOT_IDENTITY {
        Ok(BuildFilesystemRoot::Source)
    } else if root == BUILD_OUTPUT_ROOT_IDENTITY {
        Ok(BuildFilesystemRoot::Output)
    } else {
        Err("unknown Build filesystem root".into())
    }
}

impl BuildMachineFilesystemScope {
    pub fn begin_filesystem_runtime(
        &self,
        account: EvaluationInvocationAccount,
    ) -> Result<BuildFilesystemRuntime, String> {
        if self.captured_source_input.is_none() && self.live_source.is_none() {
            return Err(
                "internal compiler error: Build execution is missing its source backing".into(),
            );
        }
        if !self.has_private_staging() {
            return Err("Build output is not owned by its private staging area".into());
        }
        self.ensure_write_roots()
            .map_err(|diagnostics| diagnostics::join_messages(&diagnostics))?;
        let staging = super::bound_directory::BoundDirectory::bind(&self.build_dir)
            .map_err(|error| error.to_string())?;
        Ok(self.runtime_at(staging, account))
    }

    pub(super) fn runtime_at(
        &self,
        staging: super::bound_directory::BoundDirectory,
        account: EvaluationInvocationAccount,
    ) -> BuildFilesystemRuntime {
        BuildFilesystemRuntime {
            staging,
            account,
            descriptors: Vec::new(),
            effects: BuildFilesystemEffects {
                scope: self.clone(),
                attempts: Vec::new(),
                obligations: Vec::new(),
                receipts: Vec::new(),
                storage: Vec::new(),
            },
            sealed: Vec::new(),
            incomplete_attempt: None,
            refused: None,
        }
    }
}

impl BuildFilesystemRuntime {
    pub fn resolve(
        &self,
        root: FilesystemGrantRootIdentity,
        relative: &[u8],
    ) -> Result<(), String> {
        let host_backed = root == BUILD_OUTPUT_ROOT_IDENTITY
            || (root == BUILD_SOURCE_ROOT_IDENTITY && self.effects.scope.live_source.is_some());
        let canonical = if host_backed {
            filesystem_root_relative_path_is_canonical(relative, false)
        } else {
            self.snapshot(root)?;
            build_consent::filesystem_authority::source_snapshot_path_is_canonical(relative, false)
        };
        if !canonical {
            return Err("Build path must be a normalized relative path".into());
        }
        Ok(())
    }

    /// An empty path denotes the root directory; ordinary file operations retain their own checks.
    pub fn resolve_view(
        &self,
        root: FilesystemGrantRootIdentity,
        relative: &[u8],
    ) -> Result<(), String> {
        if !relative.is_empty() {
            return self.resolve(root, relative);
        }
        if root != BUILD_OUTPUT_ROOT_IDENTITY && root != BUILD_SOURCE_ROOT_IDENTITY {
            self.snapshot(root)?;
        }
        Ok(())
    }

    pub fn successor_directory(
        &self,
        root: FilesystemGrantRootIdentity,
        relative: &[u8],
    ) -> Result<super::successor_directory::SuccessorDirectory, String> {
        self.resolve_view(root, relative)?;
        Ok(super::successor_directory::SuccessorDirectory {
            relative: relative.into(),
            captured: if root == BUILD_OUTPUT_ROOT_IDENTITY {
                None
            } else {
                Some(self.snapshot(root)?.clone())
            },
        })
    }

    pub fn runtime_directory(
        &self,
        root: FilesystemGrantRootIdentity,
        relative: &[u8],
        access: platform_custody::directory_mappings::DirectoryAccess,
    ) -> Result<super::runtime_directory::BuildDirectory, String> {
        use super::runtime_directory::BuildDirectory;
        self.resolve_view(root, relative)?;
        if root == BUILD_OUTPUT_ROOT_IDENTITY {
            let selected = self
                .staging
                .subtree(relative)
                .map_err(|error| error.to_string())?;
            let mut scope = self.effects.scope.clone();
            scope.build_dir = scope
                .build_dir
                .join(std::str::from_utf8(relative).map_err(|_| "staging path must be UTF-8")?)
                .into_boxed_path();
            scope.directories = Default::default();
            return Ok(BuildDirectory::output(selected, scope));
        }
        if access == platform_custody::directory_mappings::DirectoryAccess::ReadWrite {
            return Err("a captured Build directory cannot be delegated read-write".into());
        }
        BuildDirectory::captured(self.snapshot(root)?, relative).map_err(|error| error.to_string())
    }

    pub fn forward_directory(
        &self,
        from: &str,
        guest: &str,
        access: platform_custody::directory_mappings::DirectoryAccess,
    ) -> Result<
        (
            super::runtime_directory::BuildDirectoryMappings,
            EvaluationStorageLease,
        ),
        String,
    > {
        use super::runtime_directory::BuildDirectory;
        let incoming = &self.effects.scope.directories;
        // Charge the remapped names before joining prefixes or cloning any backing.
        let row = std::mem::size_of::<BuildDirectory>()
            .checked_add(guest.len())
            .ok_or("directory mapping size overflowed")?;
        let (rows, bytes) = incoming
            .descendants(from)
            .try_fold(
                (
                    1u64,
                    row.checked_add(from.len())
                        .ok_or("directory mapping size overflowed")?,
                ),
                |(rows, bytes), (suffix, _)| {
                    Some((
                        rows.checked_add(1)?,
                        bytes
                            .checked_add(row)?
                            .checked_add(1)?
                            .checked_add(suffix.len())?,
                    ))
                },
            )
            .ok_or("directory mapping size overflowed")?;
        let storage = self
            .account
            .reserve_storage(
                rows,
                u64::try_from(bytes).map_err(|_| "directory mapping size overflowed")?,
            )
            .map_err(|error| error.to_string())?;
        let grants = incoming
            .remount(from, guest, access, BuildDirectory::subtree)
            .map_err(|error| format!("cannot forward directory {from} to {guest}: {error}"))?;
        Ok((grants, storage))
    }

    fn snapshot(
        &self,
        root: FilesystemGrantRootIdentity,
    ) -> Result<&build_consent::build_output::CapturedBuildSourceInput, String> {
        if root == BUILD_SOURCE_ROOT_IDENTITY {
            return self
                .effects
                .scope
                .captured_source_input
                .as_ref()
                .ok_or_else(|| "Source capture is absent".into());
        }
        Err("unknown Build input root".into())
    }

    fn begin_attempt(
        &mut self,
        operation: FilesystemHostOperation,
        root: FilesystemGrantRootIdentity,
        path: &[u8],
        access: FilesystemGrantAccess,
        descriptor: Option<i32>,
    ) -> Result<usize, String> {
        let meaning = grant_root(root)?;
        let provider = if root == BUILD_OUTPUT_ROOT_IDENTITY
            || (root == BUILD_SOURCE_ROOT_IDENTITY && self.effects.scope.live_source.is_some())
        {
            FilesystemObservationProvider::RealScoped
        } else {
            FilesystemObservationProvider::Captured
        };
        self.begin_path_attempt(operation, meaning, provider, path, access, descriptor)
    }

    fn begin_path_attempt(
        &mut self,
        operation: FilesystemHostOperation,
        meaning: BuildFilesystemRoot,
        provider: FilesystemObservationProvider,
        path: &[u8],
        access: FilesystemGrantAccess,
        descriptor: Option<i32>,
    ) -> Result<usize, String> {
        let handle = descriptor
            .map(logical_handle)
            .transpose()?
            .map(FilesystemLogicalHandleInputResolution::Resolved);
        self.begin_observation(operation, provider, Some((meaning, path, access)), handle)
    }

    fn begin_observation(
        &mut self,
        operation: FilesystemHostOperation,
        provider: FilesystemObservationProvider,
        authorized: Option<(BuildFilesystemRoot, &[u8], FilesystemGrantAccess)>,
        handle: Option<FilesystemLogicalHandleInputResolution>,
    ) -> Result<usize, String> {
        if self.incomplete_attempt.is_some() || self.refused.is_some() {
            return Err("Build filesystem activation has already failed".into());
        }
        message(self.account.charge_filesystem_operation_attempt())?;
        let storage = self
            .account
            .reserve_site(
                0,
                3 + 2 * u64::from(handle.is_some()),
                authorized.map_or(0, |(_, path, _)| path.len() as u64),
            )
            .map_err(|error| error.to_string())?;
        let mut input = Vec::new();
        let mut retired_logical_handles = Vec::new();
        if let Some(resolution) = handle {
            input
                .try_reserve(1)
                .map_err(|_| "cannot retain filesystem handle operand")?;
            retired_logical_handles
                .try_reserve(1)
                .map_err(|_| "cannot retain filesystem handle retirement")?;
            input.push(FilesystemLogicalHandleInput::new(
                0,
                FilesystemLogicalHandleKind::Descriptor,
                resolution,
            ));
        }
        let mut authorized_paths = Vec::new();
        let mut grant_refusals = Vec::new();
        grant_refusals
            .try_reserve(1)
            .map_err(|_| "cannot retain filesystem grant refusal")?;
        if let Some((root, path, access)) = authorized {
            authorized_paths
                .try_reserve(1)
                .map_err(|_| "cannot retain authorized filesystem path")?;
            authorized_paths.push(BuildFilesystemAuthorizedPath {
                operand_ordinal: 0,
                access,
                root,
                relative_path: copy_bytes(path)?,
            });
        }
        let ordinal = self.effects.attempts.len();
        self.effects
            .attempts
            .try_reserve(1)
            .map_err(|_| "cannot retain filesystem attempt")?;
        self.effects
            .storage
            .try_reserve(1)
            .map_err(|_| "cannot retain filesystem reservation")?;
        self.effects.attempts.push(BuildFilesystemOperationAttempt {
            operation_tag: operation.operation_tag(),
            provider,
            result: FilesystemOperationResult::Scalar(-1),
            post_error: 0,
            authorized_paths,
            logical_handle_inputs: input,
            logical_handle_output: None,
            retired_logical_handles,
            grant_refusals,
        });
        self.effects.storage.push(storage);
        self.incomplete_attempt = Some(ordinal);
        Ok(ordinal)
    }

    fn complete_attempt(&mut self, ordinal: usize, result: i64, error: i32) -> i64 {
        self.effects.attempts[ordinal].result = FilesystemOperationResult::Scalar(result);
        self.effects.attempts[ordinal].post_error = error;
        self.incomplete_attempt = None;
        result
    }

    fn refuse_write(&mut self, ordinal: usize) -> i64 {
        self.refuse_access(ordinal, FilesystemGrantAccess::Write)
    }

    fn refuse_access(&mut self, ordinal: usize, access: FilesystemGrantAccess) -> i64 {
        let attempt = &mut self.effects.attempts[ordinal];
        attempt.authorized_paths.clear();
        attempt
            .grant_refusals
            .push(build_consent::filesystem_authority::FilesystemGrantRefusal::new(
                0,
                access,
                build_consent::filesystem_authority::FilesystemGrantRefusalReason::OutsideGrantedRoots,
            ));
        self.complete_attempt(ordinal, -1, 13)
    }

    fn complete_logical_handle(&mut self, ordinal: usize, descriptor: i32) -> Result<i32, String> {
        let handle = logical_handle(descriptor)?;
        self.effects.attempts[ordinal].logical_handle_output =
            Some(FilesystemLogicalHandleOutput::new(
                FilesystemLogicalHandleKind::Descriptor,
                handle,
                FilesystemLogicalHandleOutputSource::Created,
            ));
        self.effects.attempts[ordinal].result = FilesystemOperationResult::LogicalHandle(handle);
        self.incomplete_attempt = None;
        Ok(descriptor)
    }
}

fn logical_handle(descriptor: i32) -> Result<FilesystemLogicalHandleIdentity, String> {
    let identity = u64::try_from(descriptor)
        .map_err(|_| "negative Build descriptor")?
        .checked_add(1)
        .ok_or("Build descriptor identity overflowed")?;
    FilesystemLogicalHandleIdentity::new(identity)
        .ok_or_else(|| "zero Build descriptor identity".into())
}

fn copy_bytes(bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut retained = Vec::new();
    retained
        .try_reserve_exact(bytes.len())
        .map_err(|_| "filesystem byte allocation was refused")?;
    retained.extend_from_slice(bytes);
    Ok(retained)
}

#[cfg(test)]
mod live_source_tests;
#[cfg(test)]
mod tests;
