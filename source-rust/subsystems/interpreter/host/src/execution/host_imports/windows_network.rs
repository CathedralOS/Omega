/*
We admit and execute Windows Winsock2 (`ws2_32.dll`) boundary imports on
matching Windows hosts.

Admission matches the exact PE import locator (`ws2_32.dll` and export name)
for `windows_x86_64` or `windows_arm64`, validates the retained declaration
signature and structural storage layouts, and refuses non-Windows hosts before
guest effects. Execution delegates through `native-provider-runtime`'s
validated Win32 wrappers so `terminal-runtime` remains `#![forbid(unsafe_code)]`.
*/

use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(windows)]
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use target::{ForeignLocatorCandidate, NormalizedForeignLocator, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess};

use super::TerminalRuntimeError;
#[cfg(windows)]
use super::borrowed_storage::{CapturedStorage, StorageTransfer};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WindowsNetworkOp {
    WsaStartup,
    WsaCleanup,
    WsaGetLastError,
    Socket,
    Connect,
    Bind,
    Listen,
    Accept,
    GetSockName,
    SetSockOpt,
    Send,
    Recv,
    SendTo,
    RecvFrom,
    Shutdown,
    CloseSocket,
}

impl WindowsNetworkOp {
    fn select(locator: &NormalizedForeignLocator) -> Option<Self> {
        let target = locator.target();
        if !matches!(
            target,
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return None;
        }
        const TABLE: &[(&[u8], WindowsNetworkOp)] = &[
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
        for &(export, op) in TABLE {
            let offered = target::normalize_foreign_locator(
                ForeignLocatorCandidate::PeByName {
                    library: b"ws2_32.dll".to_vec(),
                    export: export.to_vec(),
                },
                target,
            )
            .ok()?;
            if &offered == locator {
                return Some(op);
            }
        }
        None
    }
}

pub(super) struct WindowsNetworkImport {
    signature: TerminalImportSignature,
    #[cfg_attr(not(windows), allow(dead_code))]
    op: WindowsNetworkOp,
    #[cfg_attr(not(windows), allow(dead_code))]
    layouts: Vec<NativeBorrowedStorageLayout>,
    aggregate_arguments: Vec<usize>,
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
        _program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let Some(op) = WindowsNetworkOp::select(locator) else {
            return Ok(None);
        };
        if Some(locator.target()) != TargetProfile::host_if_supported() {
            return Err(TerminalRuntimeError::missing(
                "runtime-windows-network",
                "Windows network boundary import requires a matching Windows host",
            ));
        }
        if declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn
            || !declaration.program_local_root_introductions.is_empty()
            || !binding.has_valid_entry_mechanism()
        {
            return Err(TerminalRuntimeError::missing(
                "runtime-windows-network",
                "Windows network import requires normal return without introduced roots",
            ));
        }

        let u16_t = int_type(IntegerSign::Unsigned, 16)?;
        let i32_t = int_type(IntegerSign::Signed, 32)?;
        let u64_t = int_type(IntegerSign::Unsigned, 64)?;

        let signature = TerminalImportSignature::from(declaration);
        let mismatch = || {
            TerminalRuntimeError::missing(
                "runtime-windows-network",
                format!("Windows network import {op:?} differs from its exact declaration contract"),
            )
        };

        let mut layouts = Vec::new();
        let require_layout = |idx: usize,
                              access: StructuralAccess,
                              exact_bytes: u64,
                              layouts: &mut Vec<NativeBorrowedStorageLayout>|
         -> Result<(), TerminalRuntimeError> {
            let formal = signature
                .structural_parameters
                .get(idx)
                .ok_or_else(mismatch)?;
            if formal.access != access {
                return Err(mismatch());
            }
            let layout =
                find_layout(storage_layouts, formal.structural_type).ok_or_else(mismatch)?;
            if u64::from(layout.byte_size) != exact_bytes {
                return Err(mismatch());
            }
            layouts.push(layout);
            Ok(())
        };

        match op {
            WindowsNetworkOp::WsaStartup => {
                if signature.scalar_parameters != [u16_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, 512, &mut layouts)?;
            }
            WindowsNetworkOp::WsaCleanup | WindowsNetworkOp::WsaGetLastError => {
                if !signature.scalar_parameters.is_empty()
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Socket => {
                if signature.scalar_parameters != [i32_t, i32_t, i32_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Connect | WindowsNetworkOp::Bind => {
                if signature.scalar_parameters != [u64_t, i32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 28, &mut layouts)?;
            }
            WindowsNetworkOp::Listen | WindowsNetworkOp::Shutdown => {
                if signature.scalar_parameters != [u64_t, i32_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsNetworkOp::Accept => {
                if signature.scalar_parameters != [u64_t]
                    || signature.structural_parameters.len() != 2
                    || signature.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, 28, &mut layouts)?;
                require_layout(1, StructuralAccess::MutableBorrow, 4, &mut layouts)?;
            }
            WindowsNetworkOp::GetSockName => {
                if signature.scalar_parameters != [u64_t]
                    || signature.structural_parameters.len() != 2
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, 28, &mut layouts)?;
                require_layout(1, StructuralAccess::MutableBorrow, 4, &mut layouts)?;
            }
            WindowsNetworkOp::SetSockOpt => {
                if signature.scalar_parameters != [u64_t, i32_t, i32_t, i32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 4, &mut layouts)?;
            }
            WindowsNetworkOp::Send => {
                if signature.scalar_parameters != [u64_t, i32_t, i32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 16384, &mut layouts)?;
            }
            WindowsNetworkOp::Recv => {
                if signature.scalar_parameters != [u64_t, i32_t, i32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, 16384, &mut layouts)?;
            }
            WindowsNetworkOp::SendTo => {
                if signature.scalar_parameters != [u64_t, i32_t, i32_t, i32_t]
                    || signature.structural_parameters.len() != 2
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 65536, &mut layouts)?;
                require_layout(1, StructuralAccess::SharedBorrow, 28, &mut layouts)?;
            }
            WindowsNetworkOp::RecvFrom => {
                if signature.scalar_parameters != [u64_t, i32_t, i32_t]
                    || signature.structural_parameters.len() != 3
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::MutableBorrow, 65536, &mut layouts)?;
                require_layout(1, StructuralAccess::MutableBorrow, 28, &mut layouts)?;
                require_layout(2, StructuralAccess::MutableBorrow, 4, &mut layouts)?;
            }
            WindowsNetworkOp::CloseSocket => {
                if signature.scalar_parameters != [u64_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
        }

        let aggregate_arguments = (0..signature.structural_parameters.len()).collect();
        Ok(Some(Self {
            signature,
            op,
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

#[cfg(windows)]
fn scalar_u16(args: &[TerminalScalarValue], idx: usize) -> Result<u16, TerminalEffectRejection> {
    match args.get(idx) {
        Some(TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(v),
            ..
        }) => u16::try_from(*v)
            .map_err(|_| TerminalEffectRejection::new("Windows network u16 operand out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows network expected u16 operand",
        )),
    }
}

#[cfg(windows)]
fn scalar_i32(args: &[TerminalScalarValue], idx: usize) -> Result<i32, TerminalEffectRejection> {
    match args.get(idx) {
        Some(TerminalScalarValue::Integer {
            value: IntegerValue::Signed(v),
            ..
        }) => i32::try_from(*v)
            .map_err(|_| TerminalEffectRejection::new("Windows network i32 operand out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows network expected i32 operand",
        )),
    }
}

#[cfg(windows)]
fn scalar_u64(args: &[TerminalScalarValue], idx: usize) -> Result<u64, TerminalEffectRejection> {
    match args.get(idx) {
        Some(TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(v),
            ..
        }) => u64::try_from(*v)
            .map_err(|_| TerminalEffectRejection::new("Windows network u64 operand out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows network expected u64 operand",
        )),
    }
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
    handle_effect_requires_dispatch!("Windows network import requires effect dispatch");

    fn storage_requirements(
        &self,
        _: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: &self.aggregate_arguments,
        }
    }

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        _byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        #[cfg(not(windows))]
        {
            let _ = (effect, storage_buffers);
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
            let args = call.arguments;
            let map_err = |msg: &'static str| TerminalEffectRejection::new(msg);
            match self.op {
                WindowsNetworkOp::WsaStartup => {
                    let data_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[data_slot..=data_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        512,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw: [u8; 512] = data_buf
                        .bytes
                        .get(..512)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::wsa_startup(scalar_u16(args, 0)?, &mut raw);
                    data_buf.bytes[..512].copy_from_slice(&raw);
                    data_buf.stage(&mut storage_buffers[data_slot..=data_slot], 512)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::WsaCleanup => result_i32(windows_network::wsa_cleanup()),
                WindowsNetworkOp::WsaGetLastError => {
                    result_i32(windows_network::wsa_get_last_error())
                }
                WindowsNetworkOp::Socket => result_u64(windows_network::open_socket(
                    scalar_i32(args, 0)?,
                    scalar_i32(args, 1)?,
                    scalar_i32(args, 2)?,
                )),
                WindowsNetworkOp::Connect => {
                    let addr_slot = find_storage_slot(storage_buffers, 0)?;
                    let addr_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        28,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::connect_socket(
                        scalar_u64(args, 0)?,
                        &raw,
                        scalar_i32(args, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Bind => {
                    let addr_slot = find_storage_slot(storage_buffers, 0)?;
                    let addr_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        28,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::bind_socket(
                        scalar_u64(args, 0)?,
                        &raw,
                        scalar_i32(args, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Listen => {
                    let rc =
                        windows_network::listen_socket(scalar_u64(args, 0)?, scalar_i32(args, 1)?)
                            .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Accept => {
                    let addr_slot = find_storage_slot(storage_buffers, 0)?;
                    let len_slot = find_storage_slot(storage_buffers, 1)?;
                    let mut addr_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        28,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        4,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; 4] = len_buf
                        .bytes
                        .get(..4)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut addrlen = i32::from_le_bytes(raw_len);
                    let accepted = windows_network::accept_socket(
                        scalar_u64(args, 0)?,
                        &mut raw_addr,
                        &mut addrlen,
                    )
                    .map_err(map_err)?;
                    addr_buf.bytes[..28].copy_from_slice(&raw_addr);
                    addr_buf.stage(&mut storage_buffers[addr_slot..=addr_slot], 28)?;
                    len_buf.bytes[..4].copy_from_slice(&addrlen.to_le_bytes());
                    len_buf.stage(&mut storage_buffers[len_slot..=len_slot], 4)?;
                    result_u64(accepted)
                }
                WindowsNetworkOp::GetSockName => {
                    let addr_slot = find_storage_slot(storage_buffers, 0)?;
                    let len_slot = find_storage_slot(storage_buffers, 1)?;
                    let mut addr_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        28,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        4,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; 4] = len_buf
                        .bytes
                        .get(..4)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut addrlen = i32::from_le_bytes(raw_len);
                    let rc = windows_network::get_sock_name(
                        scalar_u64(args, 0)?,
                        &mut raw_addr,
                        &mut addrlen,
                    )
                    .map_err(map_err)?;
                    addr_buf.bytes[..28].copy_from_slice(&raw_addr);
                    addr_buf.stage(&mut storage_buffers[addr_slot..=addr_slot], 28)?;
                    len_buf.bytes[..4].copy_from_slice(&addrlen.to_le_bytes());
                    len_buf.stage(&mut storage_buffers[len_slot..=len_slot], 4)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::SetSockOpt => {
                    let opt_slot = find_storage_slot(storage_buffers, 0)?;
                    let opt_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[opt_slot..=opt_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        4,
                        StorageTransfer::Observe,
                    )?;
                    let raw_opt: [u8; 4] = opt_buf
                        .bytes
                        .get(..4)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::set_sock_opt(
                        scalar_u64(args, 0)?,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                        &raw_opt,
                        scalar_i32(args, 3)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Send => {
                    let buf_slot = find_storage_slot(storage_buffers, 0)?;
                    let data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buf_slot..=buf_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        16384,
                        StorageTransfer::Observe,
                    )?;
                    let rc = windows_network::send_bytes(
                        scalar_u64(args, 0)?,
                        &data_buf.bytes,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Recv => {
                    let buf_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buf_slot..=buf_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        16384,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let rc = windows_network::recv_bytes(
                        scalar_u64(args, 0)?,
                        &mut data_buf.bytes,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                    )
                    .map_err(map_err)?;
                    let staged = if rc > 0 { rc as usize } else { 0 };
                    data_buf.stage(&mut storage_buffers[buf_slot..=buf_slot], staged)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::SendTo => {
                    let buf_slot = find_storage_slot(storage_buffers, 0)?;
                    let addr_slot = find_storage_slot(storage_buffers, 1)?;
                    let data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buf_slot..=buf_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        65536,
                        StorageTransfer::Observe,
                    )?;
                    let addr_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[1]),
                        28,
                        StorageTransfer::Observe,
                    )?;
                    let raw_addr: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let rc = windows_network::send_to(
                        scalar_u64(args, 0)?,
                        &data_buf.bytes,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                        &raw_addr,
                        scalar_i32(args, 3)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::RecvFrom => {
                    let buf_slot = find_storage_slot(storage_buffers, 0)?;
                    let addr_slot = find_storage_slot(storage_buffers, 1)?;
                    let len_slot = find_storage_slot(storage_buffers, 2)?;
                    let mut data_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[buf_slot..=buf_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        65536,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut addr_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[addr_slot..=addr_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[1]),
                        28,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut len_buf = CapturedStorage::capture(
                        2,
                        &storage_buffers[len_slot..=len_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[2]),
                        4,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw_addr: [u8; 28] = addr_buf
                        .bytes
                        .get(..28)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let raw_len: [u8; 4] = len_buf
                        .bytes
                        .get(..4)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let mut fromlen = i32::from_le_bytes(raw_len);
                    let rc = windows_network::recv_from(
                        scalar_u64(args, 0)?,
                        &mut data_buf.bytes,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                        &mut raw_addr,
                        &mut fromlen,
                    )
                    .map_err(map_err)?;
                    let staged = if rc > 0 { rc as usize } else { 0 };
                    data_buf.stage(&mut storage_buffers[buf_slot..=buf_slot], staged)?;
                    addr_buf.bytes[..28].copy_from_slice(&raw_addr);
                    addr_buf.stage(&mut storage_buffers[addr_slot..=addr_slot], 28)?;
                    len_buf.bytes[..4].copy_from_slice(&fromlen.to_le_bytes());
                    len_buf.stage(&mut storage_buffers[len_slot..=len_slot], 4)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::Shutdown => {
                    let rc = windows_network::shutdown_socket(
                        scalar_u64(args, 0)?,
                        scalar_i32(args, 1)?,
                    )
                    .map_err(map_err)?;
                    result_i32(rc)
                }
                WindowsNetworkOp::CloseSocket => {
                    let rc =
                        windows_network::close_socket(scalar_u64(args, 0)?).map_err(map_err)?;
                    result_i32(rc)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pe_locator(library: &[u8], export: &[u8], target: TargetProfile) -> NormalizedForeignLocator {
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
                    WindowsNetworkOp::select(&pe_locator(b"ws2_32.dll", export, target)),
                    Some(expected)
                );
            }
        }
    }

    #[test]
    fn rejects_unrelated_library_or_export() {
        assert_eq!(
            WindowsNetworkOp::select(&pe_locator(
                b"kernel32.dll",
                b"WSAStartup",
                TargetProfile::WindowsX64
            )),
            None
        );
        assert_eq!(
            WindowsNetworkOp::select(&pe_locator(
                b"ws2_32.dll",
                b"UnknownExport",
                TargetProfile::WindowsX64
            )),
            None
        );
    }
}
