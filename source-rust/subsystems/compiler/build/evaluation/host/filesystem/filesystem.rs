// Evaluated Build filesystem calls over one admitted captured-input scope.
//
// Guest structural shapes carry no filesystem authority on their own. We
// authenticate the activation's original `BuildPlan` and `directories` facets
// along with activation-minted opaque markers (`Path`, `Directory`, `Obligation`,
// `Receipt`, `MemoryTree`, and `DelegatedView`) before delegating any read,
// write, directory mapping, or required-output settlement to
// `BuildFilesystemRuntime`.
//
// Each minted marker receives a descending opaque identity (`u64::MAX - 1` down
// to `2`) corresponding 1:1 to its slot in `FilesystemActivation::markers`, so
// authentication is an O(1) slot lookup checked against the full
// `TerminalStructuralValue` (type + identity). `Directory` markers form an
// immutable backward-linked chain (`previous: Option<usize>`) that
// `successor_directories` walks when settling child directory mappings.
//
// When inspecting a `RequiredOutput` path (`Operation::RequiredPath`), the
// marker supplies activation custody while `TerminalByteSequenceValue::copy`
// returns an independent read-only byte snapshot whose storage lease follows
// the guest value through suspension without holding the host's obligation
// table or filesystem lock.

mod file_result;

use build_consent::filesystem_authority::FilesystemGrantRootIdentity;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use package_compilation::build_execution::{
    BUILD_OUTPUT_ROOT_IDENTITY, BUILD_SOURCE_ROOT_IDENTITY, BuildDirectoryMappings, BuildFileError,
    BuildFilesystemEffects, BuildFilesystemRuntime, BuildMachineFilesystemScope,
    DelegatedFilesystem, DirectoryAccess, MemoryFilesystemTree,
};
use semantic_vocabulary::IntegerValue;
use source_compiler::publication::{
    TerminalBuildFilesystemCall, TerminalBuildFilesystemOperation as Operation,
};
use std::sync::{Arc, Mutex};
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalByteSequenceValue, TerminalEffect, TerminalEffectHandler,
    TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature,
    TerminalScalarValue, TerminalStructuralValue,
};

struct Marker {
    value: TerminalStructuralValue, // Exact minted structural value; checked on lookup to prevent type confusion.
    kind: MarkerKind,
    _storage: EvaluationStorageLease,
}

enum MarkerKind {
    Path(FilesystemGrantRootIdentity, Vec<u8>),
    Directory {
        previous: Option<usize>, // Earlier `Directory` marker slot in this activation's chained grant list.
        grants: BuildDirectoryMappings,
        _rows: Option<EvaluationStorageLease>,
    },
    Obligation(usize),
    Receipt,
    MemoryTree(Arc<Mutex<MemoryFilesystemTree>>),
    DelegatedView(DelegatedFilesystem),
}

struct FilesystemActivation {
    runtime: BuildFilesystemRuntime,
    markers: Vec<Marker>,
}

pub(crate) fn installed_operation(action: Operation) -> bool {
    matches!(
        action,
        Operation::OpenFile
            | Operation::ReadFile
            | Operation::CloseFile
            | Operation::ReadAll
            | Operation::WriteAll
            | Operation::CreateDirectory
    )
}

struct FilesystemFacets {
    directories: TerminalStructuralValue,
}

pub(crate) struct TerminalBuildFilesystemHost {
    artifact: terminal_codec::TerminalExecutionIdentity,
    calls: Arc<[TerminalBuildFilesystemCall]>,
    original: TerminalStructuralValue,
    facets: Option<FilesystemFacets>,
    file_results: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        file_result::FileResult,
    )>, // Sorted ascending by `BoundaryMachineId` for binary search on dispatch.
    incoming_directories: BuildDirectoryMappings,
    account: EvaluationInvocationAccount,
    machine_name: Arc<str>,
    activation: Mutex<Option<FilesystemActivation>>, // `None` if no filesystem ops exist or after `take_effects` settles.
}

impl TerminalBuildFilesystemHost {
    pub(crate) fn new(
        produced: &source_compiler::publication::ProducedTerminalProgram,
        original: &TerminalStructuralValue,
        imports: &[semantic_vocabulary::BoundaryMachineId],
        account: &EvaluationInvocationAccount,
        scope: &BuildMachineFilesystemScope,
        machine_name: &str,
        program_files: bool,
    ) -> Result<Arc<Self>, String> {
        let artifact = produced.view();
        let calls = produced
            .build_filesystem()
            .calls_for(artifact)
            .ok_or("Build filesystem calls lost their invocation custody")?;
        let mut file_results = Vec::new();
        for &id in imports {
            let Some(call) = calls.iter().find(|call| call.site.boundary == id) else {
                continue;
            };
            if !installed_operation(call.action)
                && !matches!(call.action, Operation::MemoryRead | Operation::MemoryWrite)
            {
                continue;
            }
            let boundary = artifact
                .module()
                .boundary_machine(id)
                .ok_or("missing installed filesystem boundary")?;
            let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result else {
                return Err("filesystem operation lost its declared result".into());
            };
            let shape = file_result::FileResult::admit(
                artifact.module(),
                result.structural_type,
                call.action,
                boundary,
            )?;
            file_results.push((id, shape));
        }
        if file_results.len() > 1 && !file_results.is_sorted_by_key(|(id, _)| *id) {
            file_results.sort_unstable_by_key(|(id, _)| *id);
        }
        let (needs_facets, has_memory_ops) = classify_filesystem_calls(calls);
        let activation =
            if needs_facets || !file_results.is_empty() || has_memory_ops || program_files {
                Some(FilesystemActivation {
                    runtime: scope.begin_filesystem_runtime(account.clone())?,
                    markers: Vec::new(),
                })
            } else {
                None
            };
        Ok(Arc::new(Self {
            file_results,
            artifact: artifact.custody_identity(),
            calls: Arc::clone(calls),
            original: original.clone(),
            facets: if !needs_facets {
                None
            } else {
                Some(FilesystemFacets {
                    directories: crate::build_execution::host::requests::build_facet(
                        artifact,
                        original,
                        "directories",
                    )?,
                })
            },
            incoming_directories: scope.directories().clone(),
            account: account.clone(),
            machine_name: Arc::from(machine_name),
            activation: Mutex::new(activation),
        }))
    }

    pub(super) fn resolve_delegated_filesystem(
        &self,
        value: &TerminalStructuralValue,
    ) -> Result<Option<DelegatedFilesystem>, String> {
        // Guest-constructed `ChildFilesystem {}` carries a guest allocation
        // identity below the host marker bands (`1 << 59` and above) and
        // selects the child's default filesystem view.
        if value.opaque_identity < (1 << 59) {
            return Ok(None);
        }
        let guard = self
            .activation
            .lock()
            .map_err(|_| "Build filesystem lock was poisoned")?;
        let activation = guard
            .as_ref()
            .ok_or("Build dependency filesystem view was not issued by this activation")?;
        match &marker(&activation.markers, value)?.kind {
            MarkerKind::DelegatedView(filesystem) => Ok(Some(filesystem.clone())),
            MarkerKind::Path(..)
            | MarkerKind::Directory { .. }
            | MarkerKind::Obligation(_)
            | MarkerKind::Receipt
            | MarkerKind::MemoryTree(_) => {
                Err("Build dependency filesystem view was not issued by this activation".into())
            }
        }
    }

    pub(super) fn program_file_account(&self) -> &EvaluationInvocationAccount {
        &self.account
    }

    /// Forward an incoming directory mapping read-only under a child's remapped
    /// guest path when this activation holds a mount covering `from`.
    pub(super) fn try_forward_readonly_directory(
        &self,
        from: &str,
        to: &str,
    ) -> Result<Option<BuildDirectoryMappings>, String> {
        if self
            .incoming_directories
            .resolve_entry(from.as_bytes())
            .is_err()
        {
            return Ok(None);
        }
        let remounted = self
            .incoming_directories
            .remount(from, to, DirectoryAccess::ReadOnly, |dir, rel| {
                dir.subtree(rel)
            })
            .map_err(|error| format!("cannot remap directory `{from}` to `{to}`: {error}"))?;
        Ok(Some(remounted))
    }

    pub(super) fn with_program_files<T>(
        &self,
        operation: impl FnOnce(&mut BuildFilesystemRuntime) -> Result<T, String>,
    ) -> Result<T, String> {
        let mut shared = self
            .activation
            .lock()
            .map_err(|_| "Build filesystem activation lock was poisoned")?;
        let activation = shared
            .as_mut()
            .ok_or("this activation has no program filesystem backing")?;
        operation(&mut activation.runtime)
    }

    pub(crate) fn successor_directory(
        &self,
        value: &TerminalStructuralValue,
    ) -> Result<package_compilation::build_execution::SuccessorDirectory, String> {
        let shared = self
            .activation
            .lock()
            .map_err(|_| "Build filesystem activation lock was poisoned")?;
        let activation = shared
            .as_ref()
            .ok_or("no filesystem view was issued by this Build")?;
        let MarkerKind::Path(root, relative) = &marker(&activation.markers, value)?.kind else {
            return Err(
                "successor package_root requires a directory path issued by this Build".into(),
            );
        };
        activation.runtime.successor_directory(*root, relative)
    }

    pub(crate) fn successor_directories(
        &self,
        selected: Option<&TerminalStructuralValue>,
    ) -> Result<BuildDirectoryMappings, String> {
        let mut mappings = BuildDirectoryMappings::default();
        let Some(value) = selected else {
            return Ok(mappings);
        };
        let guard = self
            .activation
            .lock()
            .map_err(|_| "Build filesystem lock was poisoned")?;
        let Some(activation) = guard.as_ref() else {
            return Ok(mappings);
        };
        if self
            .facets
            .as_ref()
            .is_none_or(|facets| &facets.directories == value)
        {
            return Ok(mappings);
        }
        let mut item = marker(&activation.markers, value)?;
        loop {
            let MarkerKind::Directory {
                previous, grants, ..
            } = &item.kind
            else {
                return Err(
                    "returned Build directories require a list issued by this activation".into(),
                );
            };
            for (guest, mapping) in grants.entries() {
                mappings
                    .insert(guest, mapping.backing().clone(), mapping.access())
                    .map_err(|error| {
                        format!("invalid successor directory mapping {guest}: {error}")
                    })?;
            }
            let Some(index) = previous else { break };
            item = &activation.markers[*index];
        }
        Ok(mappings)
    }

    pub(crate) fn adapter(
        self: &Arc<Self>,
        signature: TerminalImportSignature,
    ) -> FilesystemAdapter {
        FilesystemAdapter {
            host: Arc::clone(self),
            signature,
        }
    }

    pub(crate) fn take_effects(&self) -> Result<Option<BuildFilesystemEffects>, String> {
        let mut activation = self
            .activation
            .lock()
            .map_err(|_| "Build filesystem lock was poisoned")?;
        activation
            .take()
            .map(|activation| activation.runtime.finish())
            .transpose()
    }
}

pub(crate) struct FilesystemAdapter {
    host: Arc<TerminalBuildFilesystemHost>,
    signature: TerminalImportSignature,
}

impl TerminalImportAdapter for FilesystemAdapter {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }
}

impl TerminalEffectHandler for FilesystemAdapter {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        let needs_file = lookup_sorted_by_key(&self.host.file_results, &boundary, |(id, _)| *id)
            .is_some_and(|result_index| self.host.file_results[result_index].1.needs_file());
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if needs_file { &[0] } else { &[] },
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (buffers, storage) = memory.into_buffers()?;
        self.dispatch(effect, buffers, storage)
            .map_err(TerminalEffectRejection::new)
    }
}

impl FilesystemAdapter {
    fn dispatch(
        &self,
        effect: &TerminalEffect,
        buffers: &mut [TerminalBoundaryByteBuffer],
        storage: &[terminal_interpreter::TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, String> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)
            .map_err(|error| error.reason.to_string())?;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err("not a Build filesystem boundary call".into());
        };
        let call = self
            .host
            .calls
            .iter()
            .find(|call| crate::build_execution::host::is_call_at(effect, call.site))
            .ok_or("filesystem call has no source-issued protocol custody")?;
        let action = call.action;
        let file_result = || {
            lookup_sorted_by_key(&self.host.file_results, &call.site.boundary, |(id, _)| *id)
                .map(|result_index| &self.host.file_results[result_index].1)
                .ok_or("internal compiler error: missing filesystem result")
        };
        if !buffers.is_empty()
            && !matches!(
                action,
                Operation::ReadAll | Operation::ReadFile | Operation::MemoryRead
            )
        {
            return Err("unexpected mutable filesystem operand".into());
        }
        if !storage.is_empty() && !matches!(action, Operation::ReadFile | Operation::CloseFile) {
            return Err("unexpected File storage operand".into());
        }
        let structural = |position: usize| {
            structural_arguments
                .get(position)
                .ok_or_else(|| "missing structural filesystem operand".to_string())
        };
        let bytes = |position: usize| {
            byte_sequence_arguments
                .get(position)
                .and_then(Option::as_deref)
                .ok_or_else(|| "missing filesystem byte operand".to_string())
        };
        let integer = |position: usize| match arguments.get(position) {
            Some(TerminalScalarValue::Integer { value, .. }) => Ok(*value),
            _ => Err("missing filesystem integer operand".to_string()),
        };
        let mut guard = self
            .host
            .activation
            .lock()
            .map_err(|_| "Build filesystem lock was poisoned")?;
        let activation = guard
            .as_mut()
            .ok_or("Build filesystem activation is absent or already settled")?;
        let FilesystemActivation { runtime, markers } = activation;
        let require_plan = || -> Result<(), String> {
            let receiver = structural(0)?;
            if receiver == &self.host.original {
                Ok(())
            } else {
                Err(
                    "Build filesystem operation requires the original compiler-issued BuildPlan"
                        .into(),
                )
            }
        };
        let path = |position| -> Result<(FilesystemGrantRootIdentity, &[u8]), String> {
            match &marker(markers, structural(position)?)?.kind {
                MarkerKind::Path(root, path) => Ok((*root, path)),
                MarkerKind::Directory { .. }
                | MarkerKind::Obligation(_)
                | MarkerKind::Receipt
                | MarkerKind::MemoryTree(_)
                | MarkerKind::DelegatedView(_) => {
                    Err("filesystem operation requires an issued BuildPath".into())
                }
            }
        };
        let obligation = |position| -> Result<usize, String> {
            match marker(markers, structural(position)?)?.kind {
                MarkerKind::Obligation(obligation) => Ok(obligation),
                MarkerKind::Path(..)
                | MarkerKind::Directory { .. }
                | MarkerKind::Receipt
                | MarkerKind::MemoryTree(_)
                | MarkerKind::DelegatedView(_) => {
                    Err("filesystem operation requires an issued RequiredOutput".into())
                }
            }
        };
        match action {
            Operation::ResolveSource | Operation::ResolveOutput => {
                require_plan()?;
                let root = if action == Operation::ResolveSource {
                    BUILD_SOURCE_ROOT_IDENTITY
                } else {
                    BUILD_OUTPUT_ROOT_IDENTITY
                };
                let path = bytes(1)?;
                runtime.resolve_view(root, path)?;
                mint(markers, &self.host.account, result, path.len(), || {
                    let mut retained = Vec::new();
                    retained
                        .try_reserve_exact(path.len())
                        .map_err(|_| "filesystem marker allocation was refused")?;
                    retained.extend_from_slice(path);
                    Ok(MarkerKind::Path(root, retained))
                })
            }
            Operation::MapDirectory | Operation::ForwardDirectory => {
                let prefix = structural(0)?;
                let previous =
                    resolve_directory_prefix(markers, self.host.facets.as_ref(), prefix)?;
                let guest =
                    std::str::from_utf8(bytes(2)?).map_err(|_| "guest directory is not UTF-8")?;
                let Some(TerminalScalarValue::BooleanBits(writable, _)) = arguments.first() else {
                    return Err("directory mapping requires a Boolean access choice".into());
                };
                let access = if *writable {
                    DirectoryAccess::ReadWrite
                } else {
                    DirectoryAccess::ReadOnly
                };
                let (grants, storage, retained) = if action == Operation::ForwardDirectory {
                    let from = std::str::from_utf8(bytes(1)?)
                        .map_err(|_| "current guest directory is not UTF-8")?;
                    let (grants, storage) = runtime.forward_directory(from, guest, access)?;
                    (grants, Some(storage), 0)
                } else {
                    let (root, relative) = path(1)?;
                    let view = runtime.runtime_directory(root, relative, access)?;
                    let mut grants = BuildDirectoryMappings::default();
                    grants.insert(guest, view, access).map_err(|error| {
                        format!("invalid successor directory mapping {guest}: {error}")
                    })?;
                    (grants, None, guest.len() + relative.len())
                };
                mint(markers, &self.host.account, result, retained, || {
                    Ok(MarkerKind::Directory {
                        previous,
                        grants,
                        _rows: storage,
                    })
                })
            }
            Operation::WriteAll | Operation::CreateDirectory => {
                let path = bytes(0)?;
                let written = if action == Operation::WriteAll {
                    runtime.write_private_file(path, bytes(1)?)?
                } else {
                    runtime.create_directory(path)?
                };
                file_result()?.finish(written.map(|()| None).map_err(BuildFileError::Io))
            }
            Operation::OpenFile => file_result()?.finish(
                runtime
                    .open_file(bytes(0)?)?
                    .map(Some)
                    .map_err(BuildFileError::Io),
            ),
            Operation::CloseFile => {
                let schema = file_result()?;
                let handle = schema.handle(structural_arguments, storage)?;
                schema.finish(runtime.close_handle(handle)?.map(|()| None))
            }
            Operation::ReadFile | Operation::ReadAll => {
                let [buffer] = buffers else {
                    return Err("filesystem read requires one mutable byte view".into());
                };
                if buffer.argument_index() != 1 {
                    return Err("filesystem read buffer has the wrong argument position".into());
                }
                let count = unsigned(integer(0)?)?;
                let schema = file_result()?;
                let read = if action == Operation::ReadFile {
                    let handle = schema.handle(structural_arguments, storage)?;
                    runtime.read_handle(handle, buffer.bytes_mut(), count)?
                } else {
                    runtime
                        .read_file(bytes(0)?, buffer.bytes_mut(), count)?
                        .map_err(BuildFileError::Io)
                };
                schema.finish(read.map(Some))
            }
            Operation::Require => {
                require_plan()?;
                let obligation = runtime.require(bytes(1)?)?;
                mint(markers, &self.host.account, result, 0, || {
                    Ok(MarkerKind::Obligation(obligation))
                })
            }
            Operation::CanComplete | Operation::Complete => {
                require_plan()?;
                let obligation = obligation(1)?;
                let (root, relative) = path(2)?;
                if root != BUILD_OUTPUT_ROOT_IDENTITY {
                    return Err("required output settlement needs an Output path".into());
                }
                if action == Operation::CanComplete {
                    Ok(TerminalEffectResult::Scalar(
                        TerminalScalarValue::BooleanBits(
                            runtime.can_complete(obligation, relative)?,
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    ))
                } else {
                    runtime.complete_output(obligation, relative)?;
                    mint(markers, &self.host.account, result, 0, || {
                        Ok(MarkerKind::Receipt)
                    })
                }
            }
            Operation::Fail => {
                require_plan()?;
                runtime.fail_output(obligation(1)?, bytes(2)?, &self.host.machine_name)?;
                Ok(TerminalEffectResult::Unit)
            }
            Operation::RequiredPath => TerminalByteSequenceValue::copy(
                runtime.required_path(obligation(0)?)?,
                Some(&self.host.account),
            )
            .map(TerminalEffectResult::ByteSequence)
            .map_err(|error| error.to_string()),
            Operation::MemoryCreate => {
                if structural(0)? != &self.host.original {
                    return Err("MemoryFilesystem::create requires the original BuildPlan".into());
                }
                mint(markers, &self.host.account, result, 0, || {
                    Ok(MarkerKind::MemoryTree(Arc::new(Mutex::new(
                        MemoryFilesystemTree::new(),
                    ))))
                })
            }
            Operation::MemoryWrite => {
                let tree = match &marker(markers, structural(0)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    MarkerKind::Path(..)
                    | MarkerKind::Directory { .. }
                    | MarkerKind::Obligation(_)
                    | MarkerKind::Receipt
                    | MarkerKind::DelegatedView(_) => {
                        return Err("write_memory requires an issued MemoryFilesystem".into());
                    }
                };
                let mut guard = tree
                    .lock()
                    .map_err(|_| "memory filesystem lock was poisoned")?;
                let written = guard.write_file(bytes(1)?, bytes(2)?);
                file_result()?.finish(written.map(|()| None).map_err(BuildFileError::Io))
            }
            Operation::MemoryRead => {
                let tree = match &marker(markers, structural(0)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    MarkerKind::Path(..)
                    | MarkerKind::Directory { .. }
                    | MarkerKind::Obligation(_)
                    | MarkerKind::Receipt
                    | MarkerKind::DelegatedView(_) => {
                        return Err("read_memory requires an issued MemoryFilesystem".into());
                    }
                };
                let [buffer] = buffers else {
                    return Err("read_memory requires one mutable byte view".into());
                };
                if buffer.argument_index() != 2 {
                    return Err("read_memory buffer has the wrong argument position".into());
                }
                let count = unsigned(integer(0)?)?;
                let out = buffer.bytes_mut();
                let read = if count > out.len() as u64 {
                    Err(std::io::ErrorKind::InvalidInput)
                } else {
                    let guard = tree
                        .lock()
                        .map_err(|_| "memory filesystem lock was poisoned")?;
                    guard.read_file(bytes(1)?).map(|data| {
                        let to_copy = data.len().min(count as usize);
                        out[..to_copy].copy_from_slice(&data[..to_copy]);
                        to_copy as u64
                    })
                };
                file_result()?.finish(read.map(Some).map_err(BuildFileError::Io))
            }
            Operation::MemoryIntoView => {
                if structural(0)? != &self.host.original {
                    return Err("into_view requires the original BuildPlan".into());
                }
                let Some(TerminalScalarValue::BooleanBits(writable, _)) = arguments.first() else {
                    return Err("into_view requires a Boolean access choice".into());
                };
                let tree = match &marker(markers, structural(1)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    MarkerKind::Path(..)
                    | MarkerKind::Directory { .. }
                    | MarkerKind::Obligation(_)
                    | MarkerKind::Receipt
                    | MarkerKind::DelegatedView(_) => {
                        return Err("into_view requires an issued MemoryFilesystem".into());
                    }
                };
                let delegated = DelegatedFilesystem::from_memory(tree, *writable);
                mint(markers, &self.host.account, result, 0, || {
                    Ok(MarkerKind::DelegatedView(delegated))
                })
            }
            Operation::MemoryBorrowView | Operation::MemoryBorrowMutableView => {
                let writable = if action == Operation::MemoryBorrowMutableView {
                    true
                } else {
                    match arguments.first() {
                        Some(TerminalScalarValue::BooleanBits(value, _)) => *value,
                        _ => return Err("borrow_view requires a Boolean access choice".into()),
                    }
                };
                let tree = match &marker(markers, structural(0)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    MarkerKind::Path(..)
                    | MarkerKind::Directory { .. }
                    | MarkerKind::Obligation(_)
                    | MarkerKind::Receipt
                    | MarkerKind::DelegatedView(_) => {
                        return Err("borrow_view requires an issued MemoryFilesystem".into());
                    }
                };
                let delegated = DelegatedFilesystem::from_memory(tree, writable);
                mint(markers, &self.host.account, result, 0, || {
                    Ok(MarkerKind::DelegatedView(delegated))
                })
            }
            Operation::DirectoryView => {
                if structural(0)? != &self.host.original {
                    return Err("directory_view requires the original BuildPlan".into());
                }
                let Some(TerminalScalarValue::BooleanBits(writable, _)) = arguments.first() else {
                    return Err("directory_view requires a Boolean access choice".into());
                };
                let access = if *writable {
                    DirectoryAccess::ReadWrite
                } else {
                    DirectoryAccess::ReadOnly
                };
                let path = bytes(1)?;
                let directory = if path.starts_with(b"/") {
                    let (mapping, suffix) = self
                        .host
                        .incoming_directories
                        .resolve_entry(path)
                        .map_err(|_| "directory_view path is not granted to this Build")?;
                    if access == DirectoryAccess::ReadWrite
                        && mapping.access() != DirectoryAccess::ReadWrite
                    {
                        return Err(
                            "directory_view cannot grant write access to a read-only directory"
                                .into(),
                        );
                    }
                    mapping
                        .backing()
                        .subtree(suffix)
                        .map_err(|error| format!("directory_view subtree error: {error}"))?
                } else {
                    let root = if *writable {
                        BUILD_OUTPUT_ROOT_IDENTITY
                    } else {
                        BUILD_SOURCE_ROOT_IDENTITY
                    };
                    runtime.runtime_directory(root, path, access)?
                };
                let delegated = DelegatedFilesystem::from_directory(directory, access);
                mint(markers, &self.host.account, result, path.len(), || {
                    Ok(MarkerKind::DelegatedView(delegated))
                })
            }
        }
    }
}

fn is_memory_or_directory_view_operation(action: Operation) -> bool {
    matches!(
        action,
        Operation::MemoryCreate
            | Operation::MemoryWrite
            | Operation::MemoryRead
            | Operation::MemoryIntoView
            | Operation::MemoryBorrowView
            | Operation::MemoryBorrowMutableView
            | Operation::DirectoryView
    )
}

fn classify_filesystem_calls(calls: &[TerminalBuildFilesystemCall]) -> (bool, bool) {
    let mut needs_facets = false;
    let mut has_memory_ops = false;
    for call in calls {
        if is_memory_or_directory_view_operation(call.action) {
            has_memory_ops = true;
        } else if !installed_operation(call.action) {
            needs_facets = true;
        }
        if needs_facets && has_memory_ops {
            break;
        }
    }
    (needs_facets, has_memory_ops)
}

fn marker_index(markers: &[Marker], value: &TerminalStructuralValue) -> Option<usize> {
    let slot =
        crate::build_execution::host::descending_host_marker_position(value.opaque_identity)?;
    markers
        .get(slot)
        .filter(|entry| &entry.value == value)
        .map(|_| slot)
}

fn marker<'marker>(
    markers: &'marker [Marker],
    value: &TerminalStructuralValue,
) -> Result<&'marker Marker, String> {
    marker_index(markers, value)
        .map(|slot| &markers[slot])
        .ok_or_else(|| "Build filesystem value was not issued by this activation".into())
}

fn resolve_directory_prefix(
    markers: &[Marker],
    facets: Option<&FilesystemFacets>,
    prefix: &TerminalStructuralValue,
) -> Result<Option<usize>, String> {
    const HOST_MARKER_BAND_START: u64 = 1 << 59;
    if let Some(slot) = marker_index(markers, prefix) {
        return match markers[slot].kind {
            MarkerKind::Directory { .. } => Ok(Some(slot)),
            MarkerKind::Path(..)
            | MarkerKind::Obligation(_)
            | MarkerKind::Receipt
            | MarkerKind::MemoryTree(_)
            | MarkerKind::DelegatedView(_) => Err(
                "directory mapping requires the original BuildDirectories or a list issued by this activation"
                    .into(),
            ),
        };
    }
    let Some(facets) = facets else {
        return Err(
            "directory mapping requires the original BuildDirectories or a list issued by this activation"
                .into(),
        );
    };
    if &facets.directories == prefix {
        return Ok(None);
    }
    // `BuildDirectories` is a `[copy]` empty record passed by value into
    // `Build::map_*` / `Build::forward_*`. Reading `plan.directories` or
    // passing an authored empty `BuildDirectories {}` produces a guest
    // allocation strictly below the host marker bands (`1 << 59`) with the
    // exact `BuildDirectories` structural type, matching `ChildFilesystem`
    // and `DependencyOptions`.
    if prefix.opaque_identity > 0
        && prefix.opaque_identity < HOST_MARKER_BAND_START
        && prefix.structural_type == facets.directories.structural_type
        && prefix.path.is_empty()
    {
        return Ok(None);
    }
    Err(
        "directory mapping requires the original BuildDirectories or a list issued by this activation"
            .into(),
    )
}

fn mint(
    markers: &mut Vec<Marker>,
    account: &EvaluationInvocationAccount,
    result: &terminal_psi::BoundaryMachineResult,
    bytes: usize,
    kind: impl FnOnce() -> Result<MarkerKind, String>,
) -> Result<TerminalEffectResult, String> {
    let terminal_psi::BoundaryMachineResult::Structural(result) = result else {
        return Err("filesystem marker result is not structural".into());
    };
    let storage = account
        .reserve_site(
            0,
            1,
            u64::try_from(bytes).map_err(|_| "filesystem marker size overflowed")?,
        )
        .map_err(|error| error.to_string())?;
    markers
        .try_reserve(1)
        .map_err(|_| "cannot retain issued filesystem marker")?;
    let identity = crate::build_execution::host::descending_host_marker_identity(
        u64::try_from(markers.len()).map_err(|_| "filesystem marker space exhausted")?,
    )
    .ok_or("filesystem marker space exhausted")?;
    let value = TerminalStructuralValue::minted(identity, result.structural_type, Vec::new());
    markers.push(Marker {
        value: value.clone(),
        kind: kind()?,
        _storage: storage,
    });
    Ok(TerminalEffectResult::Structural(value))
}

fn unsigned(value: IntegerValue) -> Result<u64, String> {
    match value {
        IntegerValue::Unsigned(value) => {
            u64::try_from(value).map_err(|_| "filesystem count exceeds u64".into())
        }
        _ => Err("filesystem count is not unsigned".into()),
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Option<usize> {
    let first = slice.first()?;
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by_key(target, key)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::StructuralTypeId;

    #[test]
    fn marker_index_binary_searches_descending_marker_identities() {
        let sponsor = build_model::accounting::BuildEvaluationSponsor::new(
            build_model::contracts::BuildEvaluationSponsorLimits::new(
                100, 100, 8, 8, 100, 100, 100, 100,
            )
            .unwrap(),
        );
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let first_type = StructuralTypeId::new(1).expect("non-zero");
        let second_type = StructuralTypeId::new(2).expect("non-zero");
        let first_marker_id =
            crate::build_execution::host::descending_host_marker_identity(0).unwrap();
        let second_marker_id =
            crate::build_execution::host::descending_host_marker_identity(1).unwrap();
        let third_marker_id =
            crate::build_execution::host::descending_host_marker_identity(2).unwrap();
        let first_marker_value =
            TerminalStructuralValue::minted(first_marker_id, first_type, Vec::new());
        let second_marker_value =
            TerminalStructuralValue::minted(second_marker_id, second_type, Vec::new());
        let third_marker_value =
            TerminalStructuralValue::minted(third_marker_id, first_type, Vec::new());
        let markers = vec![
            Marker {
                value: first_marker_value.clone(),
                kind: MarkerKind::Receipt,
                _storage: account.reserve_site(0, 1, 0).unwrap(),
            },
            Marker {
                value: second_marker_value.clone(),
                kind: MarkerKind::Receipt,
                _storage: account.reserve_site(0, 1, 0).unwrap(),
            },
            Marker {
                value: third_marker_value.clone(),
                kind: MarkerKind::Receipt,
                _storage: account.reserve_site(0, 1, 0).unwrap(),
            },
        ];
        assert_eq!(marker_index(&markers, &first_marker_value), Some(0));
        assert_eq!(marker_index(&markers, &second_marker_value), Some(1));
        assert_eq!(marker_index(&markers, &third_marker_value), Some(2));
        let wrong_type = TerminalStructuralValue::minted(second_marker_id, first_type, Vec::new());
        assert_eq!(marker_index(&markers, &wrong_type), None);
        let fabricated =
            TerminalStructuralValue::minted(third_marker_id - 1, first_type, Vec::new());
        assert_eq!(marker_index(&markers, &fabricated), None);
    }

    #[test]
    fn directory_prefix_requires_original_facet_or_issued_directory_marker() {
        let sponsor = build_model::accounting::BuildEvaluationSponsor::new(
            build_model::contracts::BuildEvaluationSponsorLimits::new(
                100, 100, 8, 8, 100, 100, 100, 100,
            )
            .unwrap(),
        );
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let dir_type = StructuralTypeId::new(7).expect("non-zero");
        let other_type = StructuralTypeId::new(8).expect("non-zero");
        let original_directories = TerminalStructuralValue::minted(42, dir_type, Vec::new());
        let facets = FilesystemFacets {
            directories: original_directories.clone(),
        };
        let first_marker_id =
            crate::build_execution::host::descending_host_marker_identity(0).unwrap();
        let second_marker_id =
            crate::build_execution::host::descending_host_marker_identity(1).unwrap();
        let issued_dir = TerminalStructuralValue::minted(first_marker_id, dir_type, Vec::new());
        let issued_receipt =
            TerminalStructuralValue::minted(second_marker_id, other_type, Vec::new());
        let markers = vec![
            Marker {
                value: issued_dir.clone(),
                kind: MarkerKind::Directory {
                    previous: None,
                    grants: BuildDirectoryMappings::default(),
                    _rows: None,
                },
                _storage: account.reserve_site(0, 1, 0).unwrap(),
            },
            Marker {
                value: issued_receipt.clone(),
                kind: MarkerKind::Receipt,
                _storage: account.reserve_site(0, 1, 0).unwrap(),
            },
        ];

        assert_eq!(
            resolve_directory_prefix(&markers, Some(&facets), &original_directories).unwrap(),
            None
        );
        assert_eq!(
            resolve_directory_prefix(&markers, Some(&facets), &issued_dir).unwrap(),
            Some(0)
        );
        assert!(resolve_directory_prefix(&markers, Some(&facets), &issued_receipt).is_err());
        let copied_guest_directories = TerminalStructuralValue::minted(92, dir_type, Vec::new());
        assert_eq!(
            resolve_directory_prefix(&markers, Some(&facets), &copied_guest_directories).unwrap(),
            None
        );
        let wrong_type_guest = TerminalStructuralValue::minted(92, other_type, Vec::new());
        assert!(resolve_directory_prefix(&markers, Some(&facets), &wrong_type_guest).is_err());
        let forged_guest = TerminalStructuralValue::minted(0, dir_type, Vec::new());
        assert!(resolve_directory_prefix(&markers, Some(&facets), &forged_guest).is_err());
        let foreign_host = TerminalStructuralValue::minted(1 << 61, dir_type, Vec::new());
        assert!(resolve_directory_prefix(&markers, Some(&facets), &foreign_host).is_err());
        assert!(resolve_directory_prefix(&markers, None, &original_directories).is_err());
    }
}
