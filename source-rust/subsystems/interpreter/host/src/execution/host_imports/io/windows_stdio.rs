// We adapt Windows standard-stream host imports (`GetStdHandle`, `ReadFile`,
// `WriteFile`, `GetLastError`) over finite replay input and private buffered
// output (`BufferedStreams`).

use language_core::bundled_files::BundledFile;
use language_core::core_vocabulary::CoreVocabulary::{
    self, StandardErrorService, StandardInputService, StandardOutputService,
};
use std::io::Read;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex};

use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::{ForeignLocatorCandidate, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, ByteSequenceCarrier,
    StructuralAccess, StructuralMultiplicity, StructuralTypeShape,
};

use super::super::TerminalRuntimeError;
use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::buffered_output::BufferedStreams;

const STD_INPUT_HANDLE: i64 = -10;
const STD_OUTPUT_HANDLE: i64 = -11;
const STD_ERROR_HANDLE: i64 = -12;

// Private sentinel IDs returned by `GetStdHandle` so `ReadFile` and `WriteFile`
// never pass real host OS handles.
const HANDLE_STDIN: i64 = 100;
const HANDLE_STDOUT: i64 = 101;
const HANDLE_STDERR: i64 = 102;

const ERROR_ACCESS_DENIED: u32 = 5;
const ERROR_INVALID_HANDLE: u32 = 6;
const ERROR_INVALID_PARAMETER: u32 = 87;
const ERROR_BROKEN_PIPE: u32 = 109;

// The modeled provider declares each export once, together with the Core
// authorities it implements. GetLastError only reads invocation-local state.
macro_rules! standard_streams {
    ($library:literal { $($operation:ident => [$($service:ident),*]),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        enum WindowsStdIoOperation { $($operation),+ }

        impl WindowsStdIoOperation {
            fn resolve(library: &[u8], export: &[u8]) -> Option<Self> {
                if library != $library { return None; }
                $(if export == stringify!($operation).as_bytes() {
                    return Some(Self::$operation);
                })+
                None
            }

            fn services(self) -> &'static [CoreVocabulary] {
                match self { $(Self::$operation => &[$($service),*]),+ }
            }
        }
    };
}

standard_streams! {
    b"kernel32.dll" {
        GetStdHandle => [StandardInputService, StandardOutputService, StandardErrorService],
        GetLastError => [],
        ReadFile => [StandardInputService],
        WriteFile => [StandardOutputService, StandardErrorService],
    }
}

impl WindowsStdIoOperation {
    fn uses_host_descriptor(self, output: &BufferedStreams) -> bool {
        match self {
            Self::GetStdHandle | Self::GetLastError => false,
            // Input may be a live reader. Only the output sink can prove capture.
            Self::ReadFile => true,
            Self::WriteFile => output.writes_host_descriptor(),
        }
    }

    fn from_binding(binding: &NormalizedForeignCallBinding) -> Option<Self> {
        let locator = binding.foreign_import_locator()?;
        if !matches!(
            locator.target(),
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return None;
        }
        let ForeignLocatorCandidate::PeByName { library, export } = locator.locator() else {
            return None;
        };
        Self::resolve(library, export)
    }
}

fn service_is_allowed_stdio(
    module: &terminal_psi::TerminalModule,
    service: semantic_vocabulary::ServiceId,
    allowed: &[CoreVocabulary],
) -> bool {
    super::super::host_services::core_role(module, service, BundledFile::CoreProcessAuthority)
        .is_some_and(|role| allowed.contains(&role))
}

fn reaches_only_stdio(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    allowed: &[CoreVocabulary],
) -> bool {
    let mut saw_any = false;
    for service in declaration.reach_beyond_owning_supply() {
        if !service_is_allowed_stdio(program.module(), service, allowed) {
            return false;
        }
        saw_any = true;
    }
    saw_any
}

fn invalid_operands() -> TerminalEffectRejection {
    TerminalEffectRejection::new("Windows stdio operands differ from the installed contract")
}

fn capture_u32_slot(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument: usize,
) -> Result<(usize, CapturedStorage<'static>), TerminalEffectRejection> {
    let mut matching = buffers
        .iter()
        .enumerate()
        .filter(|(_, buffer)| match buffer {
            TerminalBoundaryStorageBuffer::Scalar(s) => s.argument_index() == argument,
            TerminalBoundaryStorageBuffer::Structural(s) => s.argument_index() == argument,
            TerminalBoundaryStorageBuffer::ByteView(s) => s.argument_index() == argument,
        });
    let (slot, _) = matching.next().ok_or_else(invalid_operands)?;
    if matching.next().is_some() {
        return Err(invalid_operands());
    }
    let storage = CapturedStorage::capture(
        argument,
        &buffers[slot..=slot],
        StructuralAccess::MutableBorrow,
        None,
        4,
        StorageTransfer::ReplacePrefix,
    )?;
    Ok((slot, storage))
}

fn commit_u32_slot(
    buffers: &mut [TerminalBoundaryStorageBuffer],
    slot: usize,
    mut storage: CapturedStorage<'static>,
    value: u32,
) -> Result<(), TerminalEffectRejection> {
    storage.bytes[..4].copy_from_slice(&value.to_le_bytes());
    storage.stage(&mut buffers[slot..=slot], 4)
}

pub(in crate::execution::host_imports) struct WindowsStdIoImport<'input> {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: WindowsStdIoOperation,
    i64_type: IntegerType,
    u64_type: IntegerType,
    i32_type: IntegerType,
    u32_type: IntegerType,
    input: Option<Arc<Mutex<Box<dyn Read + Send + 'input>>>>, // Finite replay stdin; None refuses ReadFile.
    output: BufferedStreams,    // Private buffered stdout/stderr sink.
    last_error: Arc<AtomicU32>, // Shared per-invocation Win32 error code read by GetLastError.
}

impl<'input> WindowsStdIoImport<'input> {
    pub(in crate::execution::host_imports) fn uses_host_descriptor(&self) -> bool {
        self.operation.uses_host_descriptor(&self.output)
    }

    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        _storage_layouts: &[NativeBorrowedStorageLayout],
        input: Option<Arc<Mutex<Box<dyn Read + Send + 'input>>>>,
        output: BufferedStreams,
        last_error: Arc<AtomicU32>,
        allow_get_last_error: bool,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = WindowsStdIoOperation::from_binding(binding) else {
            return Ok(None);
        };
        let services = operation.services();
        if services.is_empty() {
            if !allow_get_last_error || declaration.reach_beyond_owning_supply().next().is_some() {
                return Ok(None);
            }
        } else if !reaches_only_stdio(program, declaration, services) {
            return Ok(None);
        }
        if !declaration.published_synchronous_entries.is_empty() {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Windows stdio cannot invoke guest entries",
            ));
        }

        let invalid = super::super::unprovisioned(
            "Windows stdio import differs from its exact declaration/ABI",
        );
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).map_err(|_| invalid())?;
        let i64_scalar = ScalarType::Integer(i64_type);
        let u64_scalar = ScalarType::Integer(u64_type);
        let i32_scalar = ScalarType::Integer(i32_type);
        let u32_scalar = ScalarType::Integer(u32_type);

        let native_signature = match operation {
            WindowsStdIoOperation::GetStdHandle => {
                if declaration.scalar_parameters != [i32_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.parameter_order != [BoundaryParameterKind::Scalar]
                    || declaration.result != BoundaryMachineResult::Scalar(i64_scalar.into())
                {
                    return Err(invalid());
                }
                CallSignature {
                    parameters: vec![ValueShape::integer(4, 4)],
                    result: Some(ValueShape::integer(8, 8)),
                }
            }
            // Only declarations reaching StandardInput/Output/Error (never
            // Filesystem*) are admitted here; GetLastError is a fallback when
            // WindowsFilesystemImport did not claim it.
            WindowsStdIoOperation::GetLastError => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || !declaration.parameter_order.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u32_scalar.into())
                {
                    return Err(invalid());
                }
                CallSignature {
                    parameters: Vec::new(),
                    result: Some(ValueShape::integer(4, 4)),
                }
            }
            WindowsStdIoOperation::ReadFile | WindowsStdIoOperation::WriteFile => {
                let expected_buf_access = match operation {
                    WindowsStdIoOperation::ReadFile => StructuralAccess::MutableBorrow,
                    WindowsStdIoOperation::WriteFile => StructuralAccess::SharedBorrow,
                    WindowsStdIoOperation::GetStdHandle | WindowsStdIoOperation::GetLastError => {
                        unreachable!()
                    }
                };
                let [buf_formal, count_formal] = declaration.structural_parameters.as_slice()
                else {
                    return Err(invalid());
                };
                let buf_shape = program
                    .structural_type(buf_formal.structural_type)
                    .map(|row| &row.shape);
                let count_shape = program
                    .structural_type(count_formal.structural_type)
                    .map(|row| &row.shape);
                let buf_valid = matches!(
                    buf_shape,
                    Some(StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }))
                    if access.is_none_or(|access| access == expected_buf_access)
                ) && buf_formal.access == expected_buf_access
                    && buf_formal.multiplicity == StructuralMultiplicity::Unrestricted
                    && buf_formal.qualifications.is_empty()
                    && buf_formal.projected_qualifications.is_empty();
                let count_valid = matches!(
                    count_shape,
                    Some(StructuralTypeShape::PrimitiveScalar(scalar)) if *scalar == u32_scalar
                ) && count_formal.access == StructuralAccess::MutableBorrow
                    && count_formal.multiplicity == StructuralMultiplicity::Unrestricted
                    && count_formal.qualifications.is_empty()
                    && count_formal.projected_qualifications.is_empty();
                if declaration.scalar_parameters != [i64_scalar, u64_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ]
                    || !buf_valid
                    || !count_valid
                    || declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                {
                    return Err(invalid());
                }
                CallSignature {
                    parameters: vec![
                        ValueShape::integer(8, 8),
                        ValueShape::integer(16, 8),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                    ],
                    result: Some(ValueShape::integer(4, 4)),
                }
            }
        };
        let signature = TerminalImportSignature::from(declaration);

        super::super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &native_signature,
        )?;

        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            i64_type,
            u64_type,
            i32_type,
            u32_type,
            input,
            output,
            last_error,
        }))
    }

    fn i64_result(&self, value: i64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let integer = IntegerValue::Signed(i128::from(value));
        if !self.i64_type.admits(integer) {
            return Err(invalid_operands());
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.i64_type,
            value: integer,
        }))
    }

    fn i32_result(&self, value: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let integer = IntegerValue::Signed(i128::from(value));
        if !self.i32_type.admits(integer) {
            return Err(invalid_operands());
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.i32_type,
            value: integer,
        }))
    }

    fn u32_result(&self, value: u32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let integer = IntegerValue::Unsigned(u128::from(value));
        if !self.u32_type.admits(integer) {
            return Err(invalid_operands());
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.u32_type,
            value: integer,
        }))
    }
}

impl TerminalImportAdapter for WindowsStdIoImport<'_> {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.output.limits.is_some()
    }
}

impl TerminalEffectHandler for WindowsStdIoImport<'_> {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    WindowsStdIoOperation::ReadFile | WindowsStdIoOperation::WriteFile => &[1],
                    WindowsStdIoOperation::GetStdHandle | WindowsStdIoOperation::GetLastError => {
                        &[]
                    }
                }
            },
        }
    }

    handle_effect_requires_dispatch!("Windows stdio import requires authenticated buffer dispatch");

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::super::refusal("Windows stdio operands differ from the installed contract");
        let call = super::super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || call.arguments.len() != self.signature.scalar_parameters.len()
            || call.structural_arguments.len() != self.signature.structural_parameters.len()
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
            || call
                .structural_arguments
                .iter()
                .zip(&self.signature.structural_parameters)
                .any(|(actual, formal)| actual.structural_type != formal.structural_type)
        {
            return Err(invalid());
        }
        match self.operation {
            WindowsStdIoOperation::GetStdHandle => {
                if !byte_buffers.is_empty() || !storage_buffers.is_empty() {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: code_type,
                        value: IntegerValue::Signed(code),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *code_type != self.i32_type || !self.i32_type.admits(IntegerValue::Signed(*code))
                {
                    return Err(invalid());
                }
                let handle = match i64::try_from(*code).map_err(|_| invalid())? {
                    STD_INPUT_HANDLE => HANDLE_STDIN,
                    STD_OUTPUT_HANDLE => HANDLE_STDOUT,
                    STD_ERROR_HANDLE => HANDLE_STDERR,
                    _ => {
                        self.last_error
                            .store(ERROR_INVALID_PARAMETER, Ordering::Relaxed);
                        0
                    }
                };
                self.i64_result(handle)
            }
            // Only declarations reaching StandardInput/Output/Error (never
            // Filesystem*) are admitted here; GetLastError is a fallback when
            // WindowsFilesystemImport did not claim it.
            WindowsStdIoOperation::GetLastError => {
                if !byte_buffers.is_empty()
                    || !storage_buffers.is_empty()
                    || !call.arguments.is_empty()
                {
                    return Err(invalid());
                }
                self.u32_result(self.last_error.load(Ordering::Relaxed))
            }
            WindowsStdIoOperation::ReadFile => {
                if storage_buffers.len() != 1 {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: handle_type,
                        value: IntegerValue::Signed(handle),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: overlapped_type,
                        value: IntegerValue::Unsigned(overlapped),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *handle_type != self.i64_type
                    || *overlapped_type != self.u64_type
                    || !self.i64_type.admits(IntegerValue::Signed(*handle))
                    || !self.u64_type.admits(IntegerValue::Unsigned(*overlapped))
                {
                    return Err(invalid());
                }
                if *overlapped != 0 {
                    return Err(TerminalEffectRejection::new(
                        "Windows stdio ReadFile requires synchronous null overlapped",
                    ));
                }
                let [Some(presented), None] = call.byte_sequence_arguments else {
                    return Err(invalid());
                };
                let [byte_buffer] = byte_buffers else {
                    return Err(invalid());
                };
                if byte_buffer.argument_index() != 0
                    || byte_buffer.bytes() != presented.as_slice()
                    || u128::from(byte_buffer.capacity()) != presented.len() as u128
                {
                    return Err(invalid());
                }
                // Validate and capture the `u32` byte-count storage before any
                // stream read so malformed storage never consumes stdin bytes.
                let (count_slot, count_storage) = capture_u32_slot(storage_buffers, 1)?;
                let handle = i64::try_from(*handle).map_err(|_| invalid())?;
                if handle != HANDLE_STDIN {
                    commit_u32_slot(storage_buffers, count_slot, count_storage, 0)?;
                    self.last_error
                        .store(ERROR_INVALID_HANDLE, Ordering::Relaxed);
                    return self.i32_result(0);
                }
                let max_len = byte_buffer.bytes().len();
                if u32::try_from(max_len).is_err() {
                    return Err(invalid());
                }
                if max_len == 0 {
                    commit_u32_slot(storage_buffers, count_slot, count_storage, 0)?;
                    self.last_error.store(0, Ordering::Relaxed);
                    return self.i32_result(1);
                }
                let input = self.input.as_ref().ok_or_else(|| {
                    TerminalEffectRejection::new("no finite replay stream was supplied")
                })?;
                let mut reader = input
                    .lock()
                    .map_err(|_| TerminalEffectRejection::new("stdin snapshot lock is poisoned"))?;
                match reader.read(byte_buffer.bytes_mut()) {
                    Ok(moved) if moved <= max_len => {
                        let moved_u32 = u32::try_from(moved).map_err(|_| invalid())?;
                        drop(reader);
                        commit_u32_slot(storage_buffers, count_slot, count_storage, moved_u32)?;
                        self.last_error.store(0, Ordering::Relaxed);
                        self.i32_result(1)
                    }
                    Ok(_) => Err(TerminalEffectRejection::new(
                        "input reader exceeded the requested byte extent",
                    )),
                    Err(error) => {
                        let code = if error.kind() == std::io::ErrorKind::BrokenPipe {
                            ERROR_BROKEN_PIPE
                        } else {
                            ERROR_ACCESS_DENIED
                        };
                        drop(reader);
                        commit_u32_slot(storage_buffers, count_slot, count_storage, 0)?;
                        self.last_error.store(code, Ordering::Relaxed);
                        self.i32_result(0)
                    }
                }
            }
            WindowsStdIoOperation::WriteFile => {
                if !byte_buffers.is_empty() || storage_buffers.len() != 1 {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: handle_type,
                        value: IntegerValue::Signed(handle),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: overlapped_type,
                        value: IntegerValue::Unsigned(overlapped),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *handle_type != self.i64_type
                    || *overlapped_type != self.u64_type
                    || !self.i64_type.admits(IntegerValue::Signed(*handle))
                    || !self.u64_type.admits(IntegerValue::Unsigned(*overlapped))
                {
                    return Err(invalid());
                }
                if *overlapped != 0 {
                    return Err(TerminalEffectRejection::new(
                        "Windows stdio WriteFile requires synchronous null overlapped",
                    ));
                }
                let [Some(bytes), None] = call.byte_sequence_arguments else {
                    return Err(invalid());
                };
                // Validate and capture the `u32` byte-count storage before
                // appending to buffered stdout/stderr so malformed storage
                // leaves output untouched.
                let (count_slot, count_storage) = capture_u32_slot(storage_buffers, 1)?;
                let descriptor = match i64::try_from(*handle).map_err(|_| invalid())? {
                    HANDLE_STDOUT => 1,
                    HANDLE_STDERR => 2,
                    _ => {
                        commit_u32_slot(storage_buffers, count_slot, count_storage, 0)?;
                        self.last_error
                            .store(ERROR_INVALID_HANDLE, Ordering::Relaxed);
                        return self.i32_result(0);
                    }
                };
                let count_u32 = u32::try_from(bytes.len()).map_err(|_| invalid())?;
                self.output.append(descriptor, &[bytes.as_slice()])?;
                commit_u32_slot(storage_buffers, count_slot, count_storage, count_u32)?;
                self.last_error.store(0, Ordering::Relaxed);
                self.i32_result(1)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BufferedStreams, StandardErrorService, StandardInputService, StandardOutputService,
        WindowsStdIoOperation, service_is_allowed_stdio,
    };
    use semantic_vocabulary::ServiceId;
    use terminal_psi::{
        ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule,
        core_marker_service_application,
    };

    #[test]
    fn windows_stdio_requires_provider_export_and_matching_service() {
        use WindowsStdIoOperation as Operation;
        assert_eq!(
            Operation::resolve(b"kernel32.dll", b"ReadFile"),
            Some(Operation::ReadFile)
        );
        assert_eq!(Operation::resolve(b"other.dll", b"ReadFile"), None);
        assert_eq!(Operation::resolve(b"kernel32.dll", b"MyReadFile"), None);
        assert_eq!(Operation::ReadFile.services(), &[StandardInputService]);
        assert!(
            !Operation::WriteFile
                .services()
                .contains(&StandardInputService)
        );
    }

    #[test]
    fn windows_stdio_distinguishes_private_state_from_descriptor_io() {
        use WindowsStdIoOperation::*;
        let mut output = BufferedStreams::new(None);
        assert!(!WriteFile.uses_host_descriptor(&output));
        assert!(ReadFile.uses_host_descriptor(&output));
        output.set_stream_to_host_stdio(true);
        assert!(WriteFile.uses_host_descriptor(&output));
        assert!(!GetStdHandle.uses_host_descriptor(&output));
        assert!(!GetLastError.uses_host_descriptor(&output));
    }

    fn service_id(raw: u64) -> ServiceId {
        ServiceId::new(raw).unwrap()
    }

    fn module_with_service(identity: &str) -> TerminalModule {
        let mut identities = TerminalIdentityTableBuilder::default();
        let service_identity = identities.intern(identity);
        let mut module = TerminalModule::declarations();
        module.interfaces.services.push(ServiceDeclaration {
            id: service_id(1),
            identity: service_identity,
            parents: Vec::new(),
        });
        module.identities = identities.build();
        module
    }

    #[test]
    fn stdio_requires_the_authenticated_process_role_in_the_requested_direction() {
        use application_identity::type_identity::encoding::{
            CoordinateTag, atom, byte_atom, compound,
        };
        use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
        use language_core::bundled_files::core_revision;
        use language_core::core_vocabulary::CoreVocabularyCatalog;
        use service_surface::{ServiceReceiverApplication, ServiceSurface};

        for role in [
            StandardInputService,
            StandardOutputService,
            StandardErrorService,
        ] {
            let name = CoreVocabularyCatalog::declaration(role)
                .unwrap()
                .declaration;
            let application = core_marker_service_application(name);
            let mut module = module_with_service(&application);
            let mut identities = module.identities.into_builder();
            let declaration = identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(
                        OwnerForm::ToolchainSource,
                        &core_revision::PROCESS_AUTHORITY,
                    ),
                    atom(CoordinateTag::Path, name),
                ],
            ));
            module.identities = identities.build();
            let mut surface = ServiceSurface::default();
            surface.trait_name = surface.identities.intern(name);
            surface
                .receiver_applications
                .push(ServiceReceiverApplication {
                    application: surface.identities.intern(&application),
                    trait_name: surface.trait_name,
                    trait_package_identity: None,
                    argument_identities: Vec::new(),
                    lifetime_argument_identities: Vec::new(),
                    requirement_identities: Vec::new(),
                });
            module
                .interfaces
                .service_schemas
                .push(terminal_psi::TerminalServiceSchema {
                    declaration,
                    application: module.interfaces.services[0].identity,
                    surface: surface.into(),
                });
            assert!(service_is_allowed_stdio(&module, service_id(1), &[role]));
            assert_eq!(
                service_is_allowed_stdio(&module, service_id(1), &[StandardInputService]),
                role == StandardInputService
            );
        }
    }

    #[test]
    fn stdio_refuses_missing_schemas_spoofed_owners_and_non_stdio() {
        let allowed = [
            StandardInputService,
            StandardOutputService,
            StandardErrorService,
        ];
        for canonical in ["StandardInput", "StandardOutput", "StandardError"] {
            let module = module_with_service(&core_marker_service_application(canonical));
            assert!(!service_is_allowed_stdio(&module, service_id(1), &allowed));
        }

        let spoofed = module_with_service(
            "trait-application(declaration(nominal\\(package-owner\\(32:00\\)\\,path\\(StandardOutput\\)\\)),arguments(),lifetimes())",
        );
        assert!(
            !service_is_allowed_stdio(&spoofed, service_id(1), &[StandardOutputService]),
            "package-owned StandardOutput must be refused"
        );

        let other_core = module_with_service(&core_marker_service_application("ProcessArguments"));
        assert!(
            !service_is_allowed_stdio(&other_core, service_id(1), &allowed),
            "non-stdio Core service must be refused"
        );
    }

    #[test]
    fn write_file_rejects_missing_count_buffer_without_mutating_output() {
        use super::{HANDLE_STDOUT, WindowsStdIoImport, WindowsStdIoOperation::WriteFile};
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, IntegerSign, IntegerType, MachineId, OperationId,
            ScalarType, StructuralTypeId,
        };
        use std::sync::Arc;
        use std::sync::atomic::AtomicU32;
        use terminal_interpreter::{
            TerminalEffect, TerminalEffectHandler, TerminalEffectWait, TerminalImportSignature,
            TerminalImportStructuralParameter, TerminalScalarValue, TerminalStructuralValue,
        };
        use terminal_psi::{
            BoundaryCompletion, BoundaryMachineResult, SemanticFingerprint, StructuralAccess,
            StructuralMultiplicity, TerminalPsiIdentity,
        };

        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let buf_ty = StructuralTypeId::new(1).unwrap();
        let count_ty = StructuralTypeId::new(2).unwrap();
        let result = BoundaryMachineResult::Scalar(ScalarType::Integer(i32_type).into());
        let output = BufferedStreams::new(None);
        let mut adapter = WindowsStdIoImport {
            signature: TerminalImportSignature {
                scalar_parameters: vec![
                    ScalarType::Integer(i64_type),
                    ScalarType::Integer(u64_type),
                ],
                structural_parameters: vec![
                    TerminalImportStructuralParameter {
                        structural_type: buf_ty,
                        access: StructuralAccess::SharedBorrow,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    },
                    TerminalImportStructuralParameter {
                        structural_type: count_ty,
                        access: StructuralAccess::MutableBorrow,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    },
                ],
                result: result.clone(),
                completion: BoundaryCompletion::NormalReturn,
                normal_qualifications: Vec::new(),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
            },
            boundary,
            operation: WriteFile,
            i64_type,
            u64_type,
            i32_type,
            u32_type,
            input: None,
            output: output.clone(),
            last_error: Arc::new(AtomicU32::new(0)),
        };
        let effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: TerminalEffectWait {
                program: terminal_codec::TerminalExecutionIdentity::portable(TerminalPsiIdentity {
                    vocabulary_marker: TerminalModule::for_entry(MachineId::new(1).unwrap())
                        .vocabulary_marker,
                    program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                }),
                machine: MachineId::new(1).unwrap(),
                block: BlockId::new(1).unwrap(),
                operation: OperationId::new(1).unwrap(),
                boundary,
            },
            arguments: vec![
                TerminalScalarValue::Integer {
                    scalar_type: i64_type,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(HANDLE_STDOUT)),
                },
                TerminalScalarValue::Integer {
                    scalar_type: u64_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(0),
                },
            ],
            structural_arguments: vec![
                TerminalStructuralValue::minted(1, buf_ty, Vec::new()),
                TerminalStructuralValue::minted(2, count_ty, Vec::new()),
            ],
            byte_sequence_arguments: vec![Some(b"never-written".to_vec()), None],
            completion_receipts: Vec::new(),
            result,
        };
        assert!(
            adapter
                .handle_effect_with_buffers(&effect, &mut [], &mut [])
                .is_err()
        );
        let (stdout, stderr) = output.snapshot().unwrap();
        assert!(stdout.is_empty());
        assert!(stderr.is_empty());
    }
}
