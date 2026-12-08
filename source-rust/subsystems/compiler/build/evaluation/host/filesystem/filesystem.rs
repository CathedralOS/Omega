/*
Evaluated Build filesystem calls over one admitted captured-input scope.

Guest structural shapes carry no filesystem authority on their own. We
authenticate the activation's original `source` and `output` facets
along with activation-minted opaque markers (`BuildPath`, `RequiredOutput`, and
completion receipts) before delegating any read, write, generated-source
inclusion, or required-output settlement to `BuildFilesystemRuntime`.

When inspecting a `RequiredOutput` path (`Operation::RequiredPath`), the marker
supplies activation custody while `TerminalByteSequenceValue::copy` returns an
independent read-only byte snapshot whose storage lease follows the guest value
through suspension without holding the host's obligation table or filesystem
lock.
*/

mod file_result;

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use build_consent::filesystem_authority::FilesystemGrantRootIdentity;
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
    value: TerminalStructuralValue,
    kind: MarkerKind,
    _storage: EvaluationStorageLease,
}

enum MarkerKind {
    Path(FilesystemGrantRootIdentity, Vec<u8>),
    Directory {
        previous: Option<usize>,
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
    )>,
    incoming_directories: BuildDirectoryMappings,
    account: EvaluationInvocationAccount,
    machine_name: String,
    activation: Mutex<Option<FilesystemActivation>>,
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
        let needs_facets = calls.iter().any(|call| {
            !installed_operation(call.action)
                && !matches!(
                    call.action,
                    Operation::MemoryCreate
                        | Operation::MemoryWrite
                        | Operation::MemoryRead
                        | Operation::MemoryIntoView
                        | Operation::MemoryBorrowView
                        | Operation::MemoryBorrowMutableView
                        | Operation::DirectoryView
                )
        });
        let has_memory_ops = calls.iter().any(|call| {
            matches!(
                call.action,
                Operation::MemoryCreate
                    | Operation::MemoryWrite
                    | Operation::MemoryRead
                    | Operation::MemoryIntoView
                    | Operation::MemoryBorrowView
                    | Operation::MemoryBorrowMutableView
                    | Operation::DirectoryView
            )
        });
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
            machine_name: machine_name.to_owned(),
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
            _ => Err("Build dependency filesystem view was not issued by this activation".into()),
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
        let needs_file = self
            .host
            .file_results
            .iter()
            .any(|(id, shape)| *id == boundary && shape.needs_file());
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if needs_file { &[0] } else { &[] },
        }
    }

    fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "Build filesystem requires result-aware dispatch",
        ))
    }

    fn handle_effect_result(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        self.dispatch(effect, &mut [], &[])
            .map_err(TerminalEffectRejection::new)
    }

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        buffers: &mut [TerminalBoundaryByteBuffer],
        storage: &mut [terminal_interpreter::TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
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
            .map_err(|error| error.reason)?;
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
            self.host
                .file_results
                .iter()
                .find(|(id, _)| *id == call.site.boundary)
                .map(|(_, shape)| shape)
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
                _ => Err("filesystem operation requires an issued BuildPath".into()),
            }
        };
        let obligation = |position| -> Result<usize, String> {
            match marker(markers, structural(position)?)?.kind {
                MarkerKind::Obligation(obligation) => Ok(obligation),
                _ => Err("filesystem operation requires an issued RequiredOutput".into()),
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
                let previous = markers.iter().position(|marker| {
                    marker.value == *prefix && matches!(marker.kind, MarkerKind::Directory { .. })
                });
                let guest =
                    std::str::from_utf8(bytes(2)?).map_err(|_| "guest directory is not UTF-8")?;
                let Some(TerminalScalarValue::Boolean(writable)) = arguments.first() else {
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
                    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Boolean(
                        runtime.can_complete(obligation, relative)?,
                    )))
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
                    _ => return Err("write_memory requires an issued MemoryFilesystem".into()),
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
                    _ => return Err("read_memory requires an issued MemoryFilesystem".into()),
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
                let Some(TerminalScalarValue::Boolean(writable)) = arguments.first() else {
                    return Err("into_view requires a Boolean access choice".into());
                };
                let tree = match &marker(markers, structural(1)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    _ => return Err("into_view requires an issued MemoryFilesystem".into()),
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
                        Some(TerminalScalarValue::Boolean(w)) => *w,
                        _ => return Err("borrow_view requires a Boolean access choice".into()),
                    }
                };
                let tree = match &marker(markers, structural(0)?)?.kind {
                    MarkerKind::MemoryTree(tree) => Arc::clone(tree),
                    _ => return Err("borrow_view requires an issued MemoryFilesystem".into()),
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
                let Some(TerminalScalarValue::Boolean(writable)) = arguments.first() else {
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

fn marker<'marker>(
    markers: &'marker [Marker],
    value: &TerminalStructuralValue,
) -> Result<&'marker Marker, String> {
    markers
        .iter()
        .find(|marker| &marker.value == value)
        .ok_or_else(|| "Build filesystem value was not issued by this activation".into())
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
