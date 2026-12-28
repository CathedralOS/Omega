use native_provider_runtime::host_storage::{SOCKET_ADDRESS, SOCKET_INTEGER, WINSOCK_STARTUP};
// We admit and execute Windows Winsock2 (`ws2_32.dll`) boundary imports on
// matching Windows hosts, delegating through `native-provider-runtime` so
// `terminal-runtime` stays `#![forbid(unsafe_code)]`.

use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(any(windows, test))]
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, ScalarType};
use target::{ForeignLocatorCandidate, NormalizedForeignLocator, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
#[cfg(windows)]
use terminal_interpreter::TerminalBoundaryStorageBuffer;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess};

use super::TerminalRuntimeError;
#[cfg(windows)]
use super::borrowed_storage::{CapturedStorage, StorageTransfer};

use native_provider_runtime::WindowsNetworkOp;

fn select(locator: &NormalizedForeignLocator) -> Option<WindowsNetworkOp> {
    if !matches!(
        locator.target(),
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
    ) {
        return None;
    }
    let ForeignLocatorCandidate::PeByName { library, export } = locator.locator() else {
        return None;
    };
    WindowsNetworkOp::resolve(library, export)
}

const STORAGE_ARGUMENT_INDICES: [usize; 3] = [0, 1, 2];

pub(super) struct WindowsNetworkImport {
    signature: TerminalImportSignature,
    #[cfg_attr(not(windows), allow(dead_code))]
    boundary: BoundaryMachineId,
    #[cfg_attr(not(windows), allow(dead_code))]
    operation: WindowsNetworkOp,
    #[cfg_attr(not(windows), allow(dead_code))]
    layouts: Vec<NativeBorrowedStorageLayout>,
    aggregate_arguments: &'static [usize], // Prefix of `STORAGE_ARGUMENT_INDICES` matching `layouts.len()`.
}

fn int_type(sign: IntegerSign, bits: u16) -> Result<ScalarType, TerminalRuntimeError> {
    IntegerType::new(sign, bits)
        .map(ScalarType::Integer)
        .map_err(|_| {
            TerminalRuntimeError::missing(
                "runtime-windows-network",
                "invalid integer carrier in Windows network import contract",
            )
        })
}

fn find_layout(
    storage_layouts: &[NativeBorrowedStorageLayout],
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> Option<NativeBorrowedStorageLayout> {
    storage_layouts
        .iter()
        .find(|layout| layout.structural_type == structural_type)
        .cloned()
}

impl WindowsNetworkImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        delegation: crate::execution::TerminalNativeServiceDelegation,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let Some(operation) = select(locator) else {
            return Ok(None);
        };
        if Some(locator.target()) != TargetProfile::host_if_supported() {
            return Err(TerminalRuntimeError::missing(
                "runtime-windows-network",
                "Windows network boundary import requires a matching Windows host",
            ));
        }
        super::host_services::admit_platform_services(
            program.module(),
            declaration,
            delegation,
            super::host_services::PlatformService::Network,
        )?;

        let u16_t = int_type(IntegerSign::Unsigned, 16)?;
        let i32_t = int_type(IntegerSign::Signed, 32)?;
        let u64_t = int_type(IntegerSign::Unsigned, 64)?;

        let mismatch = || {
            TerminalRuntimeError::missing(
                "runtime-windows-network",
                format!(
                    "Windows network import {operation:?} differs from its exact declaration contract"
                ),
            )
        };

        let mut layouts = Vec::new();
        let require_layout = |parameter_index: usize,
                              access: StructuralAccess,
                              exact_bytes: Option<usize>,
                              layouts: &mut Vec<NativeBorrowedStorageLayout>|
         -> Result<(), TerminalRuntimeError> {
            let formal = declaration
                .structural_parameters
                .get(parameter_index)
                .ok_or_else(mismatch)?;
            if formal.access != access {
                return Err(mismatch());
            }
            let layout =
                find_layout(storage_layouts, formal.structural_type).ok_or_else(mismatch)?;
            if layout.byte_size == 0
                || exact_bytes.is_some_and(|exact| layout.byte_size as usize != exact)
            {
                return Err(mismatch());
            }
            layouts.push(layout);
            Ok(())
        };

        match operation {
            WindowsNetworkOp::WsaStartup => {
                if declaration.scalar_parameters != [u16_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    Some(WINSOCK_STARTUP),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::WsaCleanup | WindowsNetworkOp::WsaGetLastError => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Socket => {
                if declaration.scalar_parameters != [i32_t, i32_t, i32_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Connect | WindowsNetworkOp::Bind => {
                if declaration.scalar_parameters != [u64_t, i32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::SharedBorrow,
                    Some(SOCKET_ADDRESS),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::Listen | WindowsNetworkOp::Shutdown => {
                if declaration.scalar_parameters != [u64_t, i32_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Accept => {
                if declaration.scalar_parameters != [u64_t]
                    || declaration.structural_parameters.len() != 2
                    || declaration.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_ADDRESS),
                    &mut layouts,
                )?;
                require_layout(
                    1,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_INTEGER),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::GetSockName => {
                if declaration.scalar_parameters != [u64_t]
                    || declaration.structural_parameters.len() != 2
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_ADDRESS),
                    &mut layouts,
                )?;
                require_layout(
                    1,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_INTEGER),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::SetSockOpt => {
                if declaration.scalar_parameters != [u64_t, i32_t, i32_t, i32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::SharedBorrow,
                    Some(SOCKET_INTEGER),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::Send => {
                if declaration.scalar_parameters != [u64_t, i32_t, i32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, None, &mut layouts)?;
            }
            WindowsNetworkOp::Recv => {
                if declaration.scalar_parameters != [u64_t, i32_t, i32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, None, &mut layouts)?;
            }
            WindowsNetworkOp::SendTo => {
                if declaration.scalar_parameters != [u64_t, i32_t, i32_t, i32_t]
                    || declaration.structural_parameters.len() != 2
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, None, &mut layouts)?;
                require_layout(
                    1,
                    StructuralAccess::SharedBorrow,
                    Some(SOCKET_ADDRESS),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::RecvFrom => {
                if declaration.scalar_parameters != [u64_t, i32_t, i32_t]
                    || declaration.structural_parameters.len() != 3
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, None, &mut layouts)?;
                require_layout(
                    1,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_ADDRESS),
                    &mut layouts,
                )?;
                require_layout(
                    2,
                    StructuralAccess::MutableBorrow,
                    Some(SOCKET_INTEGER),
                    &mut layouts,
                )?;
            }
            WindowsNetworkOp::CloseSocket => {
                if declaration.scalar_parameters != [u64_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
        }

        let signature = super::host_services::admit_platform_call(program, declaration, binding)?;
        let aggregate_arguments =
            &STORAGE_ARGUMENT_INDICES[..declaration.structural_parameters.len()];
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            layouts,
            aggregate_arguments,
        }))
    }
}

import_signature_via_clone!(WindowsNetworkImport);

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
    let (slot, _) = matching.next().ok_or_else(|| {
        TerminalEffectRejection::new("Windows network argument lost its captured storage")
    })?;
    if matching.next().is_some() {
        return Err(TerminalEffectRejection::new(
            "Windows network argument has repeated storage captures",
        ));
    }
    Ok(slot)
}

#[cfg(any(windows, test))]
fn scalar_u16(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u16, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 16)
        .map_err(|_| TerminalEffectRejection::new("u16 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Unsigned(raw_value),
    }) = arguments.get(argument_index)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows network expected u16 operand",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows network u16 scalar carrier mismatch",
        ));
    }
    u16::try_from(*raw_value)
        .map_err(|_| TerminalEffectRejection::new("Windows network u16 operand out of range"))
}

#[cfg(any(windows, test))]
fn scalar_i32(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<i32, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Signed, 32)
        .map_err(|_| TerminalEffectRejection::new("i32 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Signed(raw_value),
    }) = arguments.get(argument_index)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows network expected i32 operand",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows network i32 scalar carrier mismatch",
        ));
    }
    i32::try_from(*raw_value)
        .map_err(|_| TerminalEffectRejection::new("Windows network i32 operand out of range"))
}

#[cfg(any(windows, test))]
fn scalar_u64(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u64, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("u64 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Unsigned(raw_value),
    }) = arguments.get(argument_index)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows network expected u64 operand",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows network u64 scalar carrier mismatch",
        ));
    }
    u64::try_from(*raw_value)
        .map_err(|_| TerminalEffectRejection::new("Windows network u64 operand out of range"))
}

#[cfg(windows)]
fn result_i32(value: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Signed, 32)
        .map_err(|_| TerminalEffectRejection::new("invalid i32 carrier"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Signed(i128::from(value)),
    }))
}

#[cfg(windows)]
fn result_u64(value: u64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("invalid u64 carrier"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    }))
}

impl TerminalEffectHandler for WindowsNetworkImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary {
                self.aggregate_arguments
            } else {
                &[]
            },
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        #[cfg(not(windows))]
        {
            let _ = (effect, byte_buffers, storage_buffers);
            Err(TerminalEffectRejection::new(
                "Windows network boundary import requires a Windows host",
            ))
        }
        #[cfg(windows)]
        {
            use native_provider_runtime::windows_network;
            let invalid =
                super::refusal("Windows network operands differ from the installed contract");
            let call = super::call_operands(effect, invalid)?;
            if *call.boundary != self.boundary
                || *call.result != self.signature.result
                || call.arguments.len() != self.signature.scalar_parameters.len()
                || call.structural_arguments.len() != self.signature.structural_parameters.len()
                || call.byte_sequence_arguments.len() != call.structural_arguments.len()
                || call.byte_sequence_arguments.iter().any(Option::is_some)
                || call
                    .structural_arguments
                    .iter()
                    .zip(&self.signature.structural_parameters)
                    .any(|(actual, formal)| actual.structural_type != formal.structural_type)
                || !byte_buffers.is_empty()
                || storage_buffers.len() != self.aggregate_arguments.len()
            {
                return Err(invalid());
            }
            let arguments = call.arguments;
            let map_err = |msg: &'static str| TerminalEffectRejection::new(msg);
            match self.operation {
                WindowsNetworkOp::WsaStartup => {
                    let data_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[data_slot..=data_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        WINSOCK_STARTUP,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw: [u8; WINSOCK_STARTUP] = data_buf
                        .bytes
                        .get(..WINSOCK_STARTUP)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::wsa_startup(scalar_u16(arguments, 0)?, &mut raw);
                    data_buf.bytes[..WINSOCK_STARTUP].copy_from_slice(&raw);
                    data_buf.stage(&mut storage_buffers[data_slot..=data_slot], WINSOCK_STARTUP)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::WsaCleanup => result_i32(windows_network::wsa_cleanup()),
                WindowsNetworkOp::WsaGetLastError => {
                    result_i32(windows_network::wsa_get_last_error())
                }
                WindowsNetworkOp::Socket => result_u64(windows_network::open_socket(
                    scalar_i32(arguments, 0)?,
                    scalar_i32(arguments, 1)?,
                    scalar_i32(arguments, 2)?,
                )),
                WindowsNetworkOp::Connect => {
                    let address_slot = find_storage_slot(storage_buffers, 0)?;
                    let address_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        SOCKET_ADDRESS,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::connect_socket(
                        scalar_u64(arguments, 0)?,
                        &raw,
                        scalar_i32(arguments, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Bind => {
                    let address_slot = find_storage_slot(storage_buffers, 0)?;
                    let address_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        SOCKET_ADDRESS,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::bind_socket(
                        scalar_u64(arguments, 0)?,
                        &raw,
                        scalar_i32(arguments, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Listen => {
                    let rc = windows_network::listen_socket(
                        scalar_u64(arguments, 0)?,
                        scalar_i32(arguments, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Accept => {
                    let address_slot = find_storage_slot(storage_buffers, 0)?;
                    let len_slot = find_storage_slot(storage_buffers, 1)?;
                    let mut address_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        SOCKET_ADDRESS,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        SOCKET_INTEGER,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; SOCKET_INTEGER] = len_buf
                        .bytes
                        .get(..SOCKET_INTEGER)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut addrlen = i32::from_le_bytes(raw_len);
                    let accepted = windows_network::accept_socket(
                        scalar_u64(arguments, 0)?,
                        &mut raw_addr,
                        &mut addrlen,
                    )
                    .map_err(map_err)?;
                    address_buffer.bytes[..SOCKET_ADDRESS].copy_from_slice(&raw_addr);
                    address_buffer.stage(
                        &mut storage_buffers[address_slot..=address_slot],
                        SOCKET_ADDRESS,
                    )?;
                    len_buf.bytes[..SOCKET_INTEGER].copy_from_slice(&addrlen.to_le_bytes());
                    len_buf.stage(&mut storage_buffers[len_slot..=len_slot], SOCKET_INTEGER)?;
                    result_u64(accepted)
                }
                WindowsNetworkOp::GetSockName => {
                    let address_slot = find_storage_slot(storage_buffers, 0)?;
                    let len_slot = find_storage_slot(storage_buffers, 1)?;
                    let mut address_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        SOCKET_ADDRESS,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        SOCKET_INTEGER,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; SOCKET_INTEGER] = len_buf
                        .bytes
                        .get(..SOCKET_INTEGER)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut addrlen = i32::from_le_bytes(raw_len);
                    let rc = windows_network::get_sock_name(
                        scalar_u64(arguments, 0)?,
                        &mut raw_addr,
                        &mut addrlen,
                    )
                    .map_err(map_err)?;
                    address_buffer.bytes[..SOCKET_ADDRESS].copy_from_slice(&raw_addr);
                    address_buffer.stage(
                        &mut storage_buffers[address_slot..=address_slot],
                        SOCKET_ADDRESS,
                    )?;
                    len_buf.bytes[..SOCKET_INTEGER].copy_from_slice(&addrlen.to_le_bytes());
                    len_buf.stage(&mut storage_buffers[len_slot..=len_slot], SOCKET_INTEGER)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::SetSockOpt => {
                    let opt_slot = find_storage_slot(storage_buffers, 0)?;
                    let opt_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[opt_slot..=opt_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        SOCKET_INTEGER,
                        StorageTransfer::Observe,
                    )?;
                    let raw_opt: [u8; SOCKET_INTEGER] = opt_buf
                        .bytes
                        .get(..SOCKET_INTEGER)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::set_sock_opt(
                        scalar_u64(arguments, 0)?,
                        scalar_i32(arguments, 1)?,
                        scalar_i32(arguments, 2)?,
                        &raw_opt,
                        scalar_i32(arguments, 3)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Send => {
                    let buffer_slot = find_storage_slot(storage_buffers, 0)?;
                    let data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buffer_slot..=buffer_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::Observe,
                    )?;
                    let rc = windows_network::send_bytes(
                        scalar_u64(arguments, 0)?,
                        &data_buf.bytes,
                        scalar_i32(arguments, 1)?,
                        scalar_i32(arguments, 2)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Recv => {
                    let buffer_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buffer_slot..=buffer_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let rc = windows_network::recv_bytes(
                        scalar_u64(arguments, 0)?,
                        &mut data_buf.bytes,
                        scalar_i32(arguments, 1)?,
                        scalar_i32(arguments, 2)?,
                    )
                    .map_err(map_err)?;
                    if rc > 0 {
                        let staged = usize::try_from(rc)
                            .ok()
                            .filter(|&count| count <= data_buf.bytes.len())
                            .ok_or_else(invalid)?;
                        data_buf.stage(&mut storage_buffers[buffer_slot..=buffer_slot], staged)?;
                    }
                    result_i32(rc)
                }
                WindowsNetworkOp::SendTo => {
                    let buffer_slot = find_storage_slot(storage_buffers, 0)?;
                    let address_slot = find_storage_slot(storage_buffers, 1)?;
                    let data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buffer_slot..=buffer_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::Observe,
                    )?;
                    let address_buffer = CapturedStorage::capture(
                        1,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[1]),
                        SOCKET_ADDRESS,
                        StorageTransfer::Observe,
                    )?;
                    let raw_addr: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::send_to(
                        scalar_u64(arguments, 0)?,
                        &data_buf.bytes,
                        scalar_i32(arguments, 1)?,
                        scalar_i32(arguments, 2)?,
                        &raw_addr,
                        scalar_i32(arguments, 3)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::RecvFrom => {
                    let buffer_slot = find_storage_slot(storage_buffers, 0)?;
                    let address_slot = find_storage_slot(storage_buffers, 1)?;
                    let len_slot = find_storage_slot(storage_buffers, 2)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buffer_slot..=buffer_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut address_buffer = CapturedStorage::capture(
                        1,
                        &storage_buffers[address_slot..=address_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        SOCKET_ADDRESS,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        2,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[2]),
                        SOCKET_INTEGER,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; SOCKET_ADDRESS] = address_buffer
                        .bytes
                        .get(..SOCKET_ADDRESS)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; SOCKET_INTEGER] = len_buf
                        .bytes
                        .get(..SOCKET_INTEGER)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut fromlen = i32::from_le_bytes(raw_len);
                    let rc = windows_network::recv_from(
                        scalar_u64(arguments, 0)?,
                        &mut data_buf.bytes,
                        scalar_i32(arguments, 1)?,
                        scalar_i32(arguments, 2)?,
                        &mut raw_addr,
                        &mut fromlen,
                    )
                    .map_err(map_err)?;
                    if rc >= 0 {
                        let staged = usize::try_from(rc)
                            .ok()
                            .filter(|&count| count <= data_buf.bytes.len())
                            .ok_or_else(invalid)?;
                        if staged > 0 {
                            data_buf
                                .stage(&mut storage_buffers[buffer_slot..=buffer_slot], staged)?;
                        }
                        address_buffer.bytes[..SOCKET_ADDRESS].copy_from_slice(&raw_addr);
                        address_buffer.stage(
                            &mut storage_buffers[address_slot..=address_slot],
                            SOCKET_ADDRESS,
                        )?;
                        len_buf.bytes[..SOCKET_INTEGER].copy_from_slice(&fromlen.to_le_bytes());
                        len_buf.stage(&mut storage_buffers[len_slot..=len_slot], SOCKET_INTEGER)?;
                    }
                    result_i32(rc)
                }
                WindowsNetworkOp::Shutdown => {
                    let rc = windows_network::shutdown_socket(
                        scalar_u64(arguments, 0)?,
                        scalar_i32(arguments, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::CloseSocket => {
                    let rc = windows_network::close_socket(scalar_u64(arguments, 0)?)
                        .map_err(map_err)?;
                    result_i32(rc)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pe_locator(
        library: &[u8],
        export: &[u8],
        target: TargetProfile,
    ) -> NormalizedForeignLocator {
        target::normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: library.to_vec(),
                export: export.to_vec(),
            },
            target,
        )
        .expect("normalize PE locator")
    }

    #[test]
    fn selects_all_windows_winsock_exports() {
        let cases: &[(&[u8], WindowsNetworkOp)] = &[
            (b"WSAStartup", WindowsNetworkOp::WsaStartup),
            (b"WSACleanup", WindowsNetworkOp::WsaCleanup),
            (b"WSAGetLastError", WindowsNetworkOp::WsaGetLastError),
            (b"socket", WindowsNetworkOp::Socket),
            (b"connect", WindowsNetworkOp::Connect),
            (b"bind", WindowsNetworkOp::Bind),
            (b"listen", WindowsNetworkOp::Listen),
            (b"accept", WindowsNetworkOp::Accept),
            (b"getsockname", WindowsNetworkOp::GetSockName),
            (b"setsockopt", WindowsNetworkOp::SetSockOpt),
            (b"send", WindowsNetworkOp::Send),
            (b"recv", WindowsNetworkOp::Recv),
            (b"sendto", WindowsNetworkOp::SendTo),
            (b"recvfrom", WindowsNetworkOp::RecvFrom),
            (b"shutdown", WindowsNetworkOp::Shutdown),
            (b"closesocket", WindowsNetworkOp::CloseSocket),
        ];
        for target in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            for &(export, expected) in cases {
                assert_eq!(
                    select(&pe_locator(b"ws2_32.dll", export, target)),
                    Some(expected)
                );
            }
        }
    }

    #[test]
    fn rejects_unrelated_library_or_export() {
        assert_eq!(
            select(&pe_locator(
                b"kernel32.dll",
                b"WSAStartup",
                TargetProfile::WindowsX64
            )),
            None
        );
        assert_eq!(
            select(&pe_locator(
                b"ws2_32.dll",
                b"UnknownExport",
                TargetProfile::WindowsX64
            )),
            None
        );
    }

    #[test]
    fn windows_network_scalar_extractors_require_exact_carrier_and_bounds() {
        let u16_t = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let arguments = [
            TerminalScalarValue::Integer {
                scalar_type: u16_t,
                value: IntegerValue::Unsigned(0x0202),
            },
            TerminalScalarValue::Integer {
                scalar_type: i32_t,
                value: IntegerValue::Signed(2),
            },
            TerminalScalarValue::Integer {
                scalar_type: u64_t,
                value: IntegerValue::Unsigned(42),
            },
            TerminalScalarValue::Integer {
                scalar_type: u16_t,
                value: IntegerValue::Unsigned(u128::from(u16::MAX) + 1),
            },
        ];
        assert_eq!(scalar_u16(&arguments, 0).unwrap(), 0x0202);
        assert!(scalar_u16(&arguments, 2).is_err());
        assert!(scalar_u16(&arguments, 3).is_err());
        assert_eq!(scalar_i32(&arguments, 1).unwrap(), 2);
        assert!(scalar_i32(&arguments, 0).is_err());
        assert_eq!(scalar_u64(&arguments, 2).unwrap(), 42);
        assert!(scalar_u64(&arguments, 0).is_err());
    }
}
