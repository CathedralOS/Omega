// Trusted Windows standard-stream host import adapter (`GetStdHandle`,
// `ReadFile`, `WriteFile`, `GetLastError`) over the interpreter's finite
// replay input and private buffered output (`BufferedStreams`).
//
// Only declarations that reach `StandardInput`, `StandardOutput`, or
// `StandardError` (never `Filesystem*`) are admitted for `GetStdHandle`,
// `ReadFile`, and `WriteFile`; `GetLastError` is admitted as a fallback after
// `WindowsFilesystemImport` when no confined mapped Windows filesystem claimed
// it. Standard stream handles are mapped onto private sentinel IDs (`100` for
// stdin, `101` for stdout, `102` for stderr) so `ReadFile`/`WriteFile` never
// touch real host OS handles.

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

const HANDLE_STDIN: i64 = 100;
const HANDLE_STDOUT: i64 = 101;
const HANDLE_STDERR: i64 = 102;

const ERROR_ACCESS_DENIED: u32 = 5;
const ERROR_INVALID_HANDLE: u32 = 6;
const ERROR_INVALID_PARAMETER: u32 = 87;
const ERROR_BROKEN_PIPE: u32 = 109;

#[derive(Clone, Copy)]
enum WindowsStdIoOperation {
    GetStdHandle,
    GetLastError,
    ReadFile,
    WriteFile,
}

impl WindowsStdIoOperation {
    fn from_binding(
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let target = locator.target();
        if !matches!(
            target,
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return Ok(None);
        }
        for (export, operation) in [
            (b"GetStdHandle".as_slice(), Self::GetStdHandle),
            (b"GetLastError".as_slice(), Self::GetLastError),
            (b"ReadFile".as_slice(), Self::ReadFile),
            (b"WriteFile".as_slice(), Self::WriteFile),
        ] {
            let offered = target::normalize_foreign_locator(
                ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.to_vec(),
                },
                target,
            )
            .map_err(|_| {
                TerminalRuntimeError::InvalidProvision(
                    "Windows stdio import has an invalid locator",
                )
            })?;
            if offered == *locator {
                return Ok(Some(operation));
            }
        }
        Ok(None)
    }
}

fn reaches_only_stdio(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    allowed_paths: &[&str],
) -> bool {
    let mut saw_any = false;
    for service in declaration.reach_beyond_owning_supply() {
        if program.module().core_filesystem_service(service).is_ok() {
            return false;
        }
        let Some(identity) = program
            .module()
            .service(service)
            .and_then(|row| program.module().identities.text(row.identity))
        else {
            return false;
        };
        let short = identity.split_once("::").map_or(identity, |(_, path)| path);
        if !allowed_paths.contains(&short) {
            return false;
        }
        saw_any = true;
    }
    saw_any
}

fn invalid_operands() -> TerminalEffectRejection {
    TerminalEffectRejection::new("Windows stdio operands differ from the installed contract")
}

fn stage_u32(
    buffers: &mut [TerminalBoundaryStorageBuffer],
    argument: usize,
    value: u32,
) -> Result<(), TerminalEffectRejection> {
    let slot = buffers
        .iter()
        .position(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Scalar(s) => s.argument_index() == argument,
            TerminalBoundaryStorageBuffer::Structural(s) => s.argument_index() == argument,
            TerminalBoundaryStorageBuffer::ByteView(s) => s.argument_index() == argument,
        })
        .ok_or_else(invalid_operands)?;
    let mut storage = CapturedStorage::capture(
        argument,
        &buffers[slot..=slot],
        StructuralAccess::MutableBorrow,
        None,
        4,
        StorageTransfer::ReplacePrefix,
    )?;
    storage.bytes[..4].copy_from_slice(&value.to_le_bytes());
    storage.stage(&mut buffers[slot..=slot], 4)
}

pub(in crate::execution::host_imports) struct WindowsStdIoImport<'input> {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: WindowsStdIoOperation,
    i64_type: IntegerType,
    i32_type: IntegerType,
    u32_type: IntegerType,
    input: Option<Arc<Mutex<Box<dyn Read + Send + 'input>>>>,
    output: BufferedStreams,
    last_error: Arc<AtomicU32>,
}

impl<'input> WindowsStdIoImport<'input> {
    #[allow(clippy::too_many_arguments)]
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
        let Some(operation) = WindowsStdIoOperation::from_binding(binding)? else {
            return Ok(None);
        };
        match operation {
            WindowsStdIoOperation::GetStdHandle => {
                if !reaches_only_stdio(
                    program,
                    declaration,
                    &["StandardInput", "StandardOutput", "StandardError"],
                ) {
                    return Ok(None);
                }
            }
            WindowsStdIoOperation::ReadFile => {
                if !reaches_only_stdio(program, declaration, &["StandardInput"]) {
                    return Ok(None);
                }
            }
            WindowsStdIoOperation::WriteFile => {
                if !reaches_only_stdio(program, declaration, &["StandardOutput", "StandardError"]) {
                    return Ok(None);
                }
            }
            WindowsStdIoOperation::GetLastError => {
                if !allow_get_last_error || !declaration.fixed_service_reach.is_empty() {
                    return Ok(None);
                }
            }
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
        let signature = TerminalImportSignature::from(declaration);

        let native_signature = match operation {
            WindowsStdIoOperation::GetStdHandle => {
                if signature.scalar_parameters != [i32_scalar]
                    || !signature.structural_parameters.is_empty()
                    || declaration.parameter_order != [BoundaryParameterKind::Scalar]
                    || signature.result != BoundaryMachineResult::Scalar(i64_scalar.into())
                {
                    return Err(invalid());
                }
                CallSignature {
                    parameters: vec![ValueShape::integer(4, 4)],
                    result: Some(ValueShape::integer(8, 8)),
                }
            }
            WindowsStdIoOperation::GetLastError => {
                if !signature.scalar_parameters.is_empty()
                    || !signature.structural_parameters.is_empty()
                    || !declaration.parameter_order.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(u32_scalar.into())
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
                    _ => unreachable!(),
                };
                let [buf_formal, count_formal] = signature.structural_parameters.as_slice() else {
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
                    if *access == Some(expected_buf_access)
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
                if signature.scalar_parameters != [i64_scalar, u64_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ]
                    || !buf_valid
                    || !count_valid
                    || signature.result != BoundaryMachineResult::Scalar(i32_scalar.into())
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
        _boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: match self.operation {
                WindowsStdIoOperation::ReadFile | WindowsStdIoOperation::WriteFile => &[1],
                WindowsStdIoOperation::GetStdHandle | WindowsStdIoOperation::GetLastError => &[],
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
        if *call.boundary != self.boundary || *call.result != self.signature.result {
            return Err(invalid());
        }
        match self.operation {
            WindowsStdIoOperation::GetStdHandle => {
                if !byte_buffers.is_empty()
                    || !storage_buffers.is_empty()
                    || !call.structural_arguments.is_empty()
                {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(code),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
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
            WindowsStdIoOperation::GetLastError => {
                if !byte_buffers.is_empty()
                    || !storage_buffers.is_empty()
                    || !call.arguments.is_empty()
                    || !call.structural_arguments.is_empty()
                {
                    return Err(invalid());
                }
                self.u32_result(self.last_error.load(Ordering::Relaxed))
            }
            WindowsStdIoOperation::ReadFile => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(handle),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(overlapped),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *overlapped != 0 {
                    return Err(TerminalEffectRejection::new(
                        "Windows stdio ReadFile requires synchronous null overlapped",
                    ));
                }
                let [byte_buffer] = byte_buffers else {
                    return Err(invalid());
                };
                if byte_buffer.argument_index() != 0 {
                    return Err(invalid());
                }
                let handle = i64::try_from(*handle).map_err(|_| invalid())?;
                if handle != HANDLE_STDIN {
                    stage_u32(storage_buffers, 1, 0)?;
                    self.last_error
                        .store(ERROR_INVALID_HANDLE, Ordering::Relaxed);
                    return self.i32_result(0);
                }
                let max_len = byte_buffer.bytes().len();
                if u32::try_from(max_len).is_err() {
                    return Err(invalid());
                }
                if max_len == 0 {
                    stage_u32(storage_buffers, 1, 0)?;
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
                        stage_u32(storage_buffers, 1, moved_u32)?;
                        self.last_error.store(0, Ordering::Relaxed);
                        self.i32_result(1)
                    }
                    Ok(_) => Err(TerminalEffectRejection::new(
                        "input reader exceeded the requested byte extent",
                    )),
                    Err(error) => {
                        let code = match error.kind() {
                            std::io::ErrorKind::BrokenPipe => ERROR_BROKEN_PIPE,
                            _ => ERROR_ACCESS_DENIED,
                        };
                        drop(reader);
                        stage_u32(storage_buffers, 1, 0)?;
                        self.last_error.store(code, Ordering::Relaxed);
                        self.i32_result(0)
                    }
                }
            }
            WindowsStdIoOperation::WriteFile => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(handle),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(overlapped),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *overlapped != 0 {
                    return Err(TerminalEffectRejection::new(
                        "Windows stdio WriteFile requires synchronous null overlapped",
                    ));
                }
                let [byte_buffer] = byte_buffers else {
                    return Err(invalid());
                };
                if byte_buffer.argument_index() != 0 {
                    return Err(invalid());
                }
                let descriptor = match i64::try_from(*handle).map_err(|_| invalid())? {
                    HANDLE_STDOUT => 1,
                    HANDLE_STDERR => 2,
                    _ => {
                        stage_u32(storage_buffers, 1, 0)?;
                        self.last_error
                            .store(ERROR_INVALID_HANDLE, Ordering::Relaxed);
                        return self.i32_result(0);
                    }
                };
                let bytes = byte_buffer.bytes();
                let count_u32 = u32::try_from(bytes.len()).map_err(|_| invalid())?;
                self.output.append(descriptor, &[bytes])?;
                stage_u32(storage_buffers, 1, count_u32)?;
                self.last_error.store(0, Ordering::Relaxed);
                self.i32_result(1)
            }
        }
    }
}
