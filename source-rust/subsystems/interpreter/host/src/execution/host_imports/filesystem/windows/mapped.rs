//! Confined in-host Windows filesystem adapter (`WindowsFilesystemImport`).
//!
//! When a Windows host runs a Windows-targeted program under
//! `TerminalFilesystemDelegation::Mapped`, this adapter executes admitted
//! `kernel32.dll` and `ntdll.dll` filesystem operations directly against the
//! instance's confined `WindowsFilesystem` (`DirectoryMappings`), enforcing
//! read-only mounts, symlink/escape confinement, and private handle tables
//! without starting a native worker or touching the raw host namespace.

#[cfg(windows)]
use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(windows)]
use semantic_vocabulary::{IntegerSign, IntegerValue, ScalarType};
#[cfg(windows)]
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::BoundaryMachineDeclaration;
#[cfg(windows)]
use terminal_psi::StructuralAccess;

#[cfg(windows)]
use super::super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::super::{FilesystemContext, TerminalRuntimeError};
#[cfg(windows)]
use super::super::{Formal, rejection};
#[cfg(windows)]
use super::{Effect, contracts};

#[cfg(windows)]
fn matching_windows_host(binding: &NormalizedForeignCallBinding) -> bool {
    binding.foreign_import_locator().is_some_and(|locator| {
        Some(locator.target()) == TargetProfile::host_if_supported()
            && matches!(
                locator.target(),
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
            )
    })
}

#[cfg(windows)]
fn buffer_argument_index(buffer: &TerminalBoundaryStorageBuffer) -> usize {
    match buffer {
        TerminalBoundaryStorageBuffer::Scalar(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::Structural(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::ByteView(buffer) => buffer.argument_index(),
    }
}

#[cfg(windows)]
fn find_storage_slot(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument: usize,
) -> Result<usize, TerminalEffectRejection> {
    let mut matching = buffers
        .iter()
        .enumerate()
        .filter(|(_, buffer)| buffer_argument_index(buffer) == argument);
    let (slot, _) = matching
        .next()
        .ok_or_else(|| rejection("Windows filesystem argument lost its captured storage"))?;
    if matching.next().is_some() {
        return Err(rejection(
            "Windows filesystem argument has repeated storage captures",
        ));
    }
    Ok(slot)
}

#[cfg(windows)]
fn capture_wide_path(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument: usize,
    layout: &NativeBorrowedStorageLayout,
) -> Result<Vec<u16>, TerminalEffectRejection> {
    let slot = find_storage_slot(buffers, argument)?;
    let byte_size = usize::try_from(layout.byte_size)
        .map_err(|_| rejection("Windows path layout exceeds host memory extent"))?;
    let captured = CapturedStorage::capture(
        argument,
        &buffers[slot..=slot],
        StructuralAccess::SharedBorrow,
        Some(layout),
        byte_size,
        StorageTransfer::Observe,
    )?;
    let (chunks, remainder) = captured.bytes.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(rejection(
            "Windows path buffer is not a whole number of UTF-16 units",
        ));
    }
    let units: Vec<u16> = chunks
        .iter()
        .map(|&pair| u16::from_le_bytes(pair))
        .collect();
    if !units.contains(&0) {
        return Err(rejection(
            "Windows path has no WCHAR terminator inside its complete captured array",
        ));
    }
    Ok(units)
}

#[cfg(windows)]
fn scalar_i64(value: &TerminalScalarValue) -> Result<i64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => i64::try_from(value)
            .map_err(|_| rejection("Windows signed operand exceeds i64 carrier")),
        _ => Err(rejection("Windows operand lost its signed scalar carrier")),
    }
}

#[cfg(windows)]
fn scalar_i32(value: &TerminalScalarValue) -> Result<i32, TerminalEffectRejection> {
    i32::try_from(scalar_i64(value)?)
        .map_err(|_| rejection("Windows signed operand exceeds i32 carrier"))
}

#[cfg(windows)]
fn scalar_u64(value: &TerminalScalarValue) -> Result<u64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => u64::try_from(value)
            .map_err(|_| rejection("Windows unsigned operand exceeds u64 carrier")),
        _ => Err(rejection(
            "Windows operand lost its unsigned scalar carrier",
        )),
    }
}

#[cfg(windows)]
fn scalar_u32(value: &TerminalScalarValue) -> Result<u32, TerminalEffectRejection> {
    u32::try_from(scalar_u64(value)?)
        .map_err(|_| rejection("Windows unsigned operand exceeds u32 carrier"))
}

#[cfg(windows)]
fn scalar_u8(value: &TerminalScalarValue) -> Result<u8, TerminalEffectRejection> {
    u8::try_from(scalar_u64(value)?)
        .map_err(|_| rejection("Windows unsigned operand exceeds u8 carrier"))
}

pub(in super::super::super) struct WindowsFilesystemImport {
    signature: TerminalImportSignature,
    #[cfg(windows)]
    boundary: semantic_vocabulary::BoundaryMachineId,
    #[cfg(windows)]
    symbol: &'static [u8],
    #[cfg(windows)]
    effect: Effect,
    #[cfg(windows)]
    layouts: Vec<Option<NativeBorrowedStorageLayout>>,
    #[cfg(windows)]
    aggregate_arguments: Vec<usize>,
    context: FilesystemContext,
}

impl WindowsFilesystemImport {
    pub(in super::super::super) fn admit(
        context: &FilesystemContext,
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        #[cfg(not(windows))]
        {
            let _ = (context, program, declaration, binding, layouts);
            Ok(None)
        }
        #[cfg(windows)]
        {
            if !context.mapped || !matching_windows_host(binding) {
                return Ok(None);
            }
            let Some(contract) = contracts::select(program, declaration, binding, layouts, true)?
            else {
                return Ok(None);
            };
            if matches!(contract.effect, Effect::Pipe) {
                return Err(TerminalRuntimeError::missing(
                    "runtime-filesystem",
                    "Windows CreatePipe cannot be honored under confined directory mappings",
                ));
            }
            if matches!(contract.effect, Effect::OpenRelative) {
                return Err(TerminalRuntimeError::missing(
                    "runtime-filesystem",
                    "Windows NtOpenFile relative traversal is not supported under confined directory mappings",
                ));
            }
            context
                .admit_services(program, declaration)
                .map_err(|reason| TerminalRuntimeError::missing("runtime-filesystem", reason))?;

            let signature = TerminalImportSignature::from(declaration);
            let mut structural_layouts = Vec::with_capacity(signature.structural_parameters.len());
            let mut aggregate_arguments = Vec::new();
            let mut structural_index = 0usize;
            for formal in contract.parameters {
                match formal {
                    Formal::Signed(_) | Formal::Unsigned(_) => {}
                    Formal::ByteView(_) => {
                        structural_layouts.push(None);
                        structural_index += 1;
                    }
                    Formal::IntegerReference(_, _, _) => {
                        structural_layouts.push(None);
                        structural_index += 1;
                    }
                    Formal::UnsignedArray(_, _, _)
                    | Formal::UnsignedWindow { .. }
                    | Formal::IntegerRecord { .. }
                    | Formal::SignedRecordArray { .. } => {
                        let param = &signature.structural_parameters[structural_index];
                        let layout = layouts
                            .iter()
                            .find(|layout| layout.structural_type == param.structural_type)
                            .ok_or_else(|| {
                                TerminalRuntimeError::missing(
                                    "runtime-filesystem",
                                    "Windows filesystem buffer lost its exact produced storage layout",
                                )
                            })?
                            .clone();
                        structural_layouts.push(Some(layout));
                        aggregate_arguments.push(structural_index);
                        structural_index += 1;
                    }
                }
            }
            Ok(Some(Self {
                signature,
                boundary: declaration.id,
                symbol: contract.symbol,
                effect: contract.effect,
                layouts: structural_layouts,
                aggregate_arguments,
                context: context.clone(),
            }))
        }
    }

    #[cfg(windows)]
    fn signed_result(&self, value: i64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Some(ScalarType::Integer(carrier)) = self.signature.result.scalar() else {
            return Err(rejection(
                "Windows filesystem result lost its signed scalar carrier",
            ));
        };
        let wrapped = IntegerValue::Signed(i128::from(value));
        if carrier.sign() != IntegerSign::Signed || !carrier.admits(wrapped) {
            return Err(rejection(
                "Windows filesystem signed result exceeds its declared carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: wrapped,
        }))
    }

    #[cfg(windows)]
    fn unsigned_result(&self, value: u64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Some(ScalarType::Integer(carrier)) = self.signature.result.scalar() else {
            return Err(rejection(
                "Windows filesystem result lost its unsigned scalar carrier",
            ));
        };
        let wrapped = IntegerValue::Unsigned(u128::from(value));
        if carrier.sign() != IntegerSign::Unsigned || !carrier.admits(wrapped) {
            return Err(rejection(
                "Windows filesystem unsigned result exceeds its declared carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: wrapped,
        }))
    }
}

impl TerminalImportAdapter for WindowsFilesystemImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.context.confined()
    }
}

impl TerminalEffectHandler for WindowsFilesystemImport {
    handle_effect_requires_dispatch!(
        "Windows filesystem entry requires authenticated buffer dispatch"
    );

    fn storage_requirements(
        &self,
        _: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        #[cfg(windows)]
        {
            terminal_interpreter::TerminalCallStorageRequirements {
                original: false,
                arguments: &self.aggregate_arguments,
            }
        }
        #[cfg(not(windows))]
        {
            terminal_interpreter::TerminalCallStorageRequirements {
                original: false,
                arguments: &[],
            }
        }
    }

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        bytes: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        #[cfg(not(windows))]
        {
            let _ = (effect, bytes, buffers);
            Err(TerminalEffectRejection::new(
                "Windows confined filesystem adapter requires a Windows host",
            ))
        }
        #[cfg(windows)]
        {
            let invalid =
                || rejection("Windows filesystem invocation differs from its admitted signature");
            let call = super::super::super::call_operands(effect, invalid)?;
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
            let fs_cell = self.context.windows_mapped.as_ref().ok_or_else(|| {
                rejection("Windows confined filesystem has no mapped directory state")
            })?;
            let mut fs = fs_cell.borrow_mut();

            let layout_at =
                |index: usize| -> Result<&NativeBorrowedStorageLayout, TerminalEffectRejection> {
                    self.layouts
                        .get(index)
                        .and_then(Option::as_ref)
                        .ok_or_else(invalid)
                };

            let stage_scalar = |buffers: &mut [TerminalBoundaryStorageBuffer],
                                argument: usize,
                                encoded: &[u8]|
             -> Result<(), TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let mut storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    encoded.len(),
                    StorageTransfer::ReplacePrefix,
                )?;
                storage.bytes[..encoded.len()].copy_from_slice(encoded);
                storage.stage(&mut buffers[slot..=slot], encoded.len())
            };

            let stage_record = |buffers: &mut [TerminalBoundaryStorageBuffer],
                                argument: usize,
                                layout: &NativeBorrowedStorageLayout,
                                encoded: &[u8]|
             -> Result<(), TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let mut storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::MutableBorrow,
                    Some(layout),
                    encoded.len(),
                    StorageTransfer::ReplacePrefix,
                )?;
                storage.bytes[..encoded.len()].copy_from_slice(encoded);
                storage.stage(&mut buffers[slot..=slot], encoded.len())
            };

            let observe_record = |buffers: &[TerminalBoundaryStorageBuffer],
                                  argument: usize,
                                  layout: &NativeBorrowedStorageLayout,
                                  extent: usize|
             -> Result<Vec<u8>, TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::SharedBorrow,
                    Some(layout),
                    extent,
                    StorageTransfer::Observe,
                )?;
                Ok(storage.bytes[..extent].to_vec())
            };

            match self.symbol {
                b"GetLastError" => self.unsigned_result(u64::from(fs.last_error())),
                b"SetLastError" => {
                    let code = scalar_u32(&call.arguments[0])?;
                    fs.set_last_error(code);
                    Ok(TerminalEffectResult::Unit)
                }
                b"GetCurrentProcess" => self.signed_result(fs.current_process()),
                b"RtlNtStatusToDosError" => {
                    let status = scalar_i32(&call.arguments[0])?;
                    self.unsigned_result(u64::from(fs.nt_status_to_dos_error(status)))
                }
                b"CreateFileW" => {
                    let desired_access = scalar_u32(&call.arguments[0])?;
                    let share_mode = scalar_u32(&call.arguments[1])?;
                    let security = scalar_u64(&call.arguments[2])?;
                    let disposition = scalar_u32(&call.arguments[3])?;
                    let flags = scalar_u32(&call.arguments[4])?;
                    let template = scalar_u64(&call.arguments[5])?;
                    if security != 0 || template != 0 || flags & 0x4000_0000 != 0 {
                        return Err(rejection(
                            "Windows CreateFileW requires null security/template and synchronous flags",
                        ));
                    }
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let handle =
                        fs.create_file(&path, desired_access, share_mode, disposition, flags);
                    self.signed_result(handle)
                }
                b"CloseHandle" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.signed_result(i64::from(fs.close_handle(handle)))
                }
                b"DuplicateHandle" => {
                    let src_proc = scalar_i64(&call.arguments[0])?;
                    let src_handle = scalar_i64(&call.arguments[1])?;
                    let dst_proc = scalar_i64(&call.arguments[2])?;
                    let access = scalar_u32(&call.arguments[3])?;
                    let inherit = scalar_i32(&call.arguments[4])?;
                    let options = scalar_u32(&call.arguments[5])?;
                    if src_proc != -1
                        || dst_proc != -1
                        || access != 0
                        || inherit != 0
                        || options != 2
                    {
                        return Err(rejection(
                            "Windows DuplicateHandle requires current-process same-access inputs",
                        ));
                    }
                    match fs
                        .duplicate_handle(src_proc, src_handle, dst_proc, access, inherit, options)
                    {
                        Some(dup) => {
                            stage_scalar(buffers, 0, &dup.to_le_bytes())?;
                            self.signed_result(1)
                        }
                        None => self.signed_result(0),
                    }
                }
                b"ReOpenFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let access = scalar_u32(&call.arguments[1])?;
                    let share = scalar_u32(&call.arguments[2])?;
                    let flags = scalar_u32(&call.arguments[3])?;
                    if (access != 1048577 && access != 1048578) || share != 7 || flags != 0 {
                        return Err(rejection(
                            "Windows ReOpenFile requires exact read/write ceiling and full sharing",
                        ));
                    }
                    self.signed_result(fs.reopen_file(handle, access, share, flags))
                }
                b"ReadFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let overlapped = scalar_u64(&call.arguments[1])?;
                    if overlapped != 0 {
                        return Err(rejection("Windows ReadFile requires null OVERLAPPED"));
                    }
                    let [byte_buffer] = bytes else {
                        return Err(invalid());
                    };
                    if byte_buffer.argument_index() != 0 {
                        return Err(invalid());
                    }
                    let (ok, transferred) = fs.read_file(handle, byte_buffer.bytes_mut());
                    stage_scalar(buffers, 1, &transferred.to_le_bytes())?;
                    self.signed_result(i64::from(ok))
                }
                b"WriteFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let overlapped = scalar_u64(&call.arguments[1])?;
                    if overlapped != 0 {
                        return Err(rejection("Windows WriteFile requires null OVERLAPPED"));
                    }
                    let input = call.byte_sequence_arguments[0]
                        .as_deref()
                        .ok_or_else(invalid)?;
                    let (ok, transferred) = fs.write_file(handle, input);
                    stage_scalar(buffers, 1, &transferred.to_le_bytes())?;
                    self.signed_result(i64::from(ok))
                }
                b"FlushFileBuffers" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.signed_result(i64::from(fs.flush_file_buffers(handle)))
                }
                b"SetFilePointerEx" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let distance = scalar_i64(&call.arguments[1])?;
                    let method = scalar_u32(&call.arguments[2])?;
                    if method > 2 {
                        return Err(rejection("Windows SetFilePointerEx invalid move method"));
                    }
                    let (ok, position) = fs.set_file_pointer_ex(handle, distance, method);
                    if ok != 0 {
                        stage_scalar(buffers, 0, &position.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"GetFileType" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.unsigned_result(u64::from(fs.get_file_type(handle)))
                }
                b"GetFileTime" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let creation = scalar_u64(&call.arguments[1])?;
                    if creation != 0 {
                        return Err(rejection("Windows GetFileTime requires null creation_time"));
                    }
                    let (ok, access, write) = fs.get_file_time(handle);
                    if ok != 0 {
                        stage_scalar(buffers, 0, &access.to_le_bytes())?;
                        stage_scalar(buffers, 1, &write.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"SetFileTime" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let creation = scalar_u64(&call.arguments[1])?;
                    if creation != 0 {
                        return Err(rejection("Windows SetFileTime requires null creation_time"));
                    }
                    let access_bytes = observe_record(buffers, 0, layout_at(0)?, 8)?;
                    let write_bytes = observe_record(buffers, 1, layout_at(1)?, 8)?;
                    let access = [
                        u32::from_le_bytes(access_bytes[0..4].try_into().unwrap()),
                        u32::from_le_bytes(access_bytes[4..8].try_into().unwrap()),
                    ];
                    let write = [
                        u32::from_le_bytes(write_bytes[0..4].try_into().unwrap()),
                        u32::from_le_bytes(write_bytes[4..8].try_into().unwrap()),
                    ];
                    self.signed_result(i64::from(fs.set_file_time(handle, access, write)))
                }
                b"GetFileInformationByHandleEx" => {
                    let Effect::Query {
                        class,
                        bytes: expected_bytes,
                    } = self.effect
                    else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let req_class = scalar_u32(&call.arguments[1])?;
                    let req_bytes = scalar_u32(&call.arguments[2])?;
                    if req_class != class || req_bytes != expected_bytes {
                        return Err(rejection(
                            "Windows GetFileInformationByHandleEx differs from admitted class/size",
                        ));
                    }
                    let mut out = vec![0u8; expected_bytes as usize];
                    let ok = fs.get_file_information_by_handle_ex(handle, class, &mut out);
                    if ok != 0 {
                        stage_record(buffers, 0, layout_at(0)?, &out)?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"SetFileInformationByHandle" => {
                    let (class, expected_bytes) = match self.effect {
                        Effect::Disposition => (4u32, 1u32),
                        Effect::SetInformation { class, bytes } => (class, bytes),
                        _ => return Err(invalid()),
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let req_class = scalar_u32(&call.arguments[1])?;
                    let req_bytes = scalar_u32(&call.arguments[2])?;
                    if req_class != class || req_bytes != expected_bytes {
                        return Err(rejection(
                            "Windows SetFileInformationByHandle differs from admitted class/size",
                        ));
                    }
                    let input = observe_record(buffers, 0, layout_at(0)?, expected_bytes as usize)?;
                    if matches!(self.effect, Effect::Disposition) && input != [1] {
                        return Err(rejection("Windows disposition request requires delete=1"));
                    }
                    self.signed_result(i64::from(
                        fs.set_file_information_by_handle(handle, class, &input),
                    ))
                }
                b"NtQueryInformationFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let length = scalar_u32(&call.arguments[1])?;
                    let class = scalar_u32(&call.arguments[2])?;
                    if length != 4 || class != 16 {
                        return Err(rejection(
                            "Windows NtQueryInformationFile requires FileModeInformation (class 16, 4 bytes)",
                        ));
                    }
                    let (status, iosb_status, iosb_info, mode) =
                        fs.nt_query_information_file_mode(handle);
                    let mut iosb = [0u8; 16];
                    iosb[0..8].copy_from_slice(&iosb_status.to_le_bytes());
                    iosb[8..16].copy_from_slice(&iosb_info.to_le_bytes());
                    stage_record(buffers, 0, layout_at(0)?, &iosb)?;
                    if status == 0 {
                        stage_scalar(buffers, 1, &mode.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(status))
                }
                b"NtQueryObject" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let class = scalar_u32(&call.arguments[1])?;
                    let size = scalar_u32(&call.arguments[2])?;
                    if class != 0 || size != 56 {
                        return Err(rejection(
                            "Windows NtQueryObject requires ObjectBasicInformation (class 0, 56 bytes)",
                        ));
                    }
                    let mut out = [0u8; 56];
                    let (status, returned) = fs.nt_query_object_basic(handle, &mut out);
                    if status == 0 {
                        stage_record(buffers, 0, layout_at(0)?, &out)?;
                    }
                    stage_scalar(buffers, 1, &returned.to_le_bytes())?;
                    self.signed_result(i64::from(status))
                }
                b"NtQueryDirectoryFile" => {
                    let Effect::Directory {
                        class,
                        bytes: expected_bytes,
                    } = self.effect
                    else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let event = scalar_u64(&call.arguments[1])?;
                    let apc = scalar_u64(&call.arguments[2])?;
                    let apc_ctx = scalar_u64(&call.arguments[3])?;
                    let capacity = scalar_u32(&call.arguments[4])?;
                    let req_class = scalar_u32(&call.arguments[5])?;
                    let single_entry = scalar_u8(&call.arguments[6])?;
                    let filter = scalar_u64(&call.arguments[7])?;
                    let restart = scalar_u8(&call.arguments[8])?;
                    if event != 0
                        || apc != 0
                        || apc_ctx != 0
                        || capacity != expected_bytes
                        || req_class != class
                        || single_entry != 1
                        || filter != 0
                        || (restart != 0 && !(class == 1 && restart == 1))
                    {
                        return Err(rejection(
                            "Windows NtQueryDirectoryFile differs from its exact synchronous single-entry contract",
                        ));
                    }
                    let mut out = vec![0u8; expected_bytes as usize];
                    let (status, iosb_status, iosb_info) =
                        fs.nt_query_directory_file(handle, class, &mut out, single_entry, restart);
                    let mut iosb = [0u8; 16];
                    iosb[0..8].copy_from_slice(&iosb_status.to_le_bytes());
                    iosb[8..16].copy_from_slice(&iosb_info.to_le_bytes());
                    stage_record(buffers, 0, layout_at(0)?, &iosb)?;
                    if status == 0 {
                        stage_record(buffers, 1, layout_at(1)?, &out)?;
                    }
                    self.signed_result(i64::from(status))
                }
                b"CreateDirectoryW" => {
                    let security = scalar_u64(&call.arguments[0])?;
                    if security != 0 {
                        return Err(rejection(
                            "Windows CreateDirectoryW requires null security attributes",
                        ));
                    }
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.create_directory(&path)))
                }
                b"RemoveDirectoryW" => {
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.remove_directory(&path)))
                }
                b"DeleteFileW" => {
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.delete_file(&path)))
                }
                b"SetFileAttributesW" => {
                    let attributes = scalar_u32(&call.arguments[0])?;
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.set_file_attributes(&path, attributes)))
                }
                b"MoveFileExW" => {
                    let flags = scalar_u32(&call.arguments[0])?;
                    if flags & !0x2b != 0 {
                        return Err(rejection("Windows MoveFileExW unsupported flags"));
                    }
                    let from = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let to = capture_wide_path(buffers, 1, layout_at(1)?)?;
                    self.signed_result(i64::from(fs.move_file_ex(&from, &to, flags)))
                }
                b"CreateHardLinkW" => {
                    let security = scalar_u64(&call.arguments[0])?;
                    if security != 0 {
                        return Err(rejection(
                            "Windows CreateHardLinkW requires null security attributes",
                        ));
                    }
                    let link = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let original = capture_wide_path(buffers, 1, layout_at(1)?)?;
                    self.signed_result(i64::from(fs.create_hard_link(&link, &original)))
                }
                b"GetFinalPathNameByHandleW" => {
                    let Effect::FinalPath { units } = self.effect else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let capacity = scalar_u32(&call.arguments[1])?;
                    let flags = scalar_u32(&call.arguments[2])?;
                    if capacity == 0 || capacity > units || flags != 0 {
                        return Err(rejection(
                            "Windows GetFinalPathNameByHandleW capacity exceeds borrowed array or flags nonzero",
                        ));
                    }
                    let mut wide_out = vec![0u16; capacity as usize];
                    let count = fs.get_final_path_name_by_handle(handle, &mut wide_out);
                    if count > 0 && count < capacity {
                        let written_bytes = (count as usize + 1) * 2;
                        let mut raw = Vec::with_capacity(written_bytes);
                        for unit in &wide_out[..=count as usize] {
                            raw.extend_from_slice(&unit.to_le_bytes());
                        }
                        stage_record(buffers, 0, layout_at(0)?, &raw)?;
                    }
                    self.unsigned_result(u64::from(count))
                }
                b"WideCharToMultiByte" => {
                    let code_page = scalar_u32(&call.arguments[0])?;
                    let flags = scalar_u32(&call.arguments[1])?;
                    let characters = scalar_i32(&call.arguments[2])?;
                    let capacity = scalar_i32(&call.arguments[3])?;
                    let default_char = scalar_u64(&call.arguments[4])?;
                    let used_default = scalar_u64(&call.arguments[5])?;
                    if code_page != 65001
                        || flags != 128
                        || characters <= 0
                        || capacity <= 0
                        || default_char != 0
                        || used_default != 0
                    {
                        return Err(rejection(
                            "Windows WideCharToMultiByte requires strict UTF-8 conversion contract",
                        ));
                    }
                    let src_layout = layout_at(0)?;
                    let dst_layout = layout_at(1)?;
                    let src_bytes = usize::try_from(characters)
                        .ok()
                        .and_then(|c| c.checked_mul(2))
                        .ok_or_else(invalid)?;
                    let dst_bytes = usize::try_from(capacity).map_err(|_| invalid())?;
                    if src_bytes > src_layout.byte_size as usize
                        || dst_bytes > dst_layout.byte_size as usize
                    {
                        return Err(rejection(
                            "Windows WideCharToMultiByte extent exceeds borrowed array",
                        ));
                    }
                    let src_raw = observe_record(buffers, 0, src_layout, src_bytes)?;
                    let (chunks, _) = src_raw.as_chunks::<2>();
                    let wide: Vec<u16> = chunks.iter().map(|&p| u16::from_le_bytes(p)).collect();
                    let mut out = vec![0u8; dst_bytes];
                    let written = fs.wide_char_to_utf8(&wide, &mut out);
                    if written > 0 {
                        stage_record(buffers, 1, dst_layout, &out[..written as usize])?;
                    }
                    self.signed_result(i64::from(written))
                }
                b"LockFileEx" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let flags = scalar_u32(&call.arguments[1])?;
                    let reserved = scalar_u32(&call.arguments[2])?;
                    let length_low = scalar_u32(&call.arguments[3])?;
                    let length_high = scalar_u32(&call.arguments[4])?;
                    if flags > 3 || reserved != 0 {
                        return Err(rejection("Windows LockFileEx invalid flags/reserved"));
                    }
                    let slot = find_storage_slot(buffers, 0)?;
                    let storage = CapturedStorage::capture(
                        0,
                        &buffers[slot..=slot],
                        StructuralAccess::MutableBorrow,
                        Some(layout_at(0)?),
                        32,
                        StorageTransfer::Observe,
                    )?;
                    if storage.bytes[..32].iter().any(|&b| b != 0) {
                        return Err(rejection(
                            "Windows LockFileEx requires zeroed synchronous OVERLAPPED",
                        ));
                    }
                    self.signed_result(i64::from(fs.lock_file_ex(
                        handle,
                        flags,
                        length_low,
                        length_high,
                    )))
                }
                b"UnlockFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let offset_low = scalar_u32(&call.arguments[1])?;
                    let offset_high = scalar_u32(&call.arguments[2])?;
                    let length_low = scalar_u32(&call.arguments[3])?;
                    let length_high = scalar_u32(&call.arguments[4])?;
                    if offset_low != 0 || offset_high != 0 {
                        return Err(rejection("Windows UnlockFile requires zero offset"));
                    }
                    self.signed_result(i64::from(fs.unlock_file(handle, length_low, length_high)))
                }
                _ => Err(invalid()),
            }
        }
    }
}
