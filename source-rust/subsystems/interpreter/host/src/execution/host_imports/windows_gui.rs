// We admit and execute Windows `user32.dll`/`gdi32.dll` GUI boundary imports
// on matching Windows hosts, delegating through `native-provider-runtime` so
// `terminal-runtime` stays `#![forbid(unsafe_code)]`.

use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(any(windows, test))]
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, ScalarType};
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
enum WindowsGuiOp {
    CreateWindowExA,
    GetForegroundWindow,
    IsWindow,
    DestroyWindow,
    PeekMessageA,
    TranslateMessage,
    DispatchMessageA,
    GetAsyncKeyState,
    AdjustWindowRectEx,
    GetDC,
    ReleaseDC,
    GetClientRect,
    StretchDIBits,
}

impl WindowsGuiOp {
    fn select(locator: &NormalizedForeignLocator) -> Option<Self> {
        if !matches!(
            locator.target(),
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return None;
        }
        let ForeignLocatorCandidate::PeByName { library, export } = locator.locator() else {
            return None;
        };
        match (library.as_slice(), export.as_slice()) {
            (b"user32.dll", b"CreateWindowExA") => Some(Self::CreateWindowExA),
            (b"user32.dll", b"GetForegroundWindow") => Some(Self::GetForegroundWindow),
            (b"user32.dll", b"IsWindow") => Some(Self::IsWindow),
            (b"user32.dll", b"DestroyWindow") => Some(Self::DestroyWindow),
            (b"user32.dll", b"PeekMessageA") => Some(Self::PeekMessageA),
            (b"user32.dll", b"TranslateMessage") => Some(Self::TranslateMessage),
            (b"user32.dll", b"DispatchMessageA") => Some(Self::DispatchMessageA),
            (b"user32.dll", b"GetAsyncKeyState") => Some(Self::GetAsyncKeyState),
            (b"user32.dll", b"AdjustWindowRectEx") => Some(Self::AdjustWindowRectEx),
            (b"user32.dll", b"GetDC") => Some(Self::GetDC),
            (b"user32.dll", b"ReleaseDC") => Some(Self::ReleaseDC),
            (b"user32.dll", b"GetClientRect") => Some(Self::GetClientRect),
            (b"gdi32.dll", b"StretchDIBits") => Some(Self::StretchDIBits),
            _ => None,
        }
    }
}

const GUI_STORAGE_ARGUMENT_INDICES: [usize; 2] = [0, 1];

pub(super) struct WindowsGuiImport {
    signature: TerminalImportSignature,
    #[cfg_attr(not(windows), allow(dead_code))]
    boundary: BoundaryMachineId,
    #[cfg_attr(not(windows), allow(dead_code))]
    op: WindowsGuiOp,
    #[cfg_attr(not(windows), allow(dead_code))]
    layouts: Vec<NativeBorrowedStorageLayout>, // Structural arg layouts validated at admission; @Volatile Win32 sizes (MSG=48, RECT=16, BITMAPINFO>=40).
    aggregate_arguments: &'static [usize], // Prefix of `GUI_STORAGE_ARGUMENT_INDICES` matching `layouts.len()`.
}

fn int_type(sign: IntegerSign, bits: u16) -> Result<ScalarType, TerminalRuntimeError> {
    IntegerType::new(sign, bits)
        .map(ScalarType::Integer)
        .map_err(|_| {
            TerminalRuntimeError::missing(
                "runtime-windows-gui",
                "invalid integer carrier in Windows GUI import contract",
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

impl WindowsGuiImport {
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
        let Some(op) = WindowsGuiOp::select(locator) else {
            return Ok(None);
        };
        if Some(locator.target()) != TargetProfile::host_if_supported() {
            return Err(TerminalRuntimeError::missing(
                "runtime-windows-gui",
                "Windows GUI boundary import requires a matching Windows host",
            ));
        }
        super::host_services::admit_platform_services(
            program.module(),
            declaration,
            delegation,
            super::host_services::PlatformService::Gui,
        )?;

        let u32_t = int_type(IntegerSign::Unsigned, 32)?;
        let i32_t = int_type(IntegerSign::Signed, 32)?;
        let u64_t = int_type(IntegerSign::Unsigned, 64)?;
        let i64_t = int_type(IntegerSign::Signed, 64)?;

        let mismatch = || {
            TerminalRuntimeError::missing(
                "runtime-windows-gui",
                format!("Windows GUI import {op:?} differs from its exact declaration contract"),
            )
        };

        let mut layouts = Vec::new();
        let require_layout = |idx: usize,
                              access: StructuralAccess,
                              min_bytes: u64,
                              exact_bytes: Option<u64>,
                              layouts: &mut Vec<NativeBorrowedStorageLayout>|
         -> Result<(), TerminalRuntimeError> {
            let formal = declaration
                .structural_parameters
                .get(idx)
                .ok_or_else(mismatch)?;
            if formal.access != access {
                return Err(mismatch());
            }
            let layout =
                find_layout(storage_layouts, formal.structural_type).ok_or_else(mismatch)?;
            if u64::from(layout.byte_size) < min_bytes
                || exact_bytes.is_some_and(|exact| u64::from(layout.byte_size) != exact)
            {
                return Err(mismatch());
            }
            layouts.push(layout);
            Ok(())
        };

        match op {
            WindowsGuiOp::CreateWindowExA => {
                if declaration.scalar_parameters
                    != [
                        u32_t, u32_t, i32_t, i32_t, i32_t, i32_t, u64_t, u64_t, u64_t, u64_t,
                    ]
                    || declaration.structural_parameters.len() != 2
                    || declaration.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
                require_layout(1, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
            }
            WindowsGuiOp::GetForegroundWindow => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::IsWindow | WindowsGuiOp::DestroyWindow => {
                if declaration.scalar_parameters != [u64_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::PeekMessageA => {
                if declaration.scalar_parameters != [u64_t, u32_t, u32_t, u32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    48,
                    Some(48),
                    &mut layouts,
                )?;
            }
            WindowsGuiOp::TranslateMessage => {
                if !declaration.scalar_parameters.is_empty()
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::SharedBorrow,
                    48,
                    Some(48),
                    &mut layouts,
                )?;
            }
            WindowsGuiOp::DispatchMessageA => {
                if !declaration.scalar_parameters.is_empty()
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i64_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::SharedBorrow,
                    48,
                    Some(48),
                    &mut layouts,
                )?;
            }
            WindowsGuiOp::GetAsyncKeyState => {
                if declaration.scalar_parameters != [u32_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::AdjustWindowRectEx => {
                if declaration.scalar_parameters != [u32_t, i32_t, u32_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    16,
                    Some(16),
                    &mut layouts,
                )?;
            }
            WindowsGuiOp::GetDC => {
                if declaration.scalar_parameters != [u64_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::ReleaseDC => {
                if declaration.scalar_parameters != [u64_t, u64_t]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::GetClientRect => {
                if declaration.scalar_parameters != [u64_t]
                    || declaration.structural_parameters.len() != 1
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(
                    0,
                    StructuralAccess::MutableBorrow,
                    16,
                    Some(16),
                    &mut layouts,
                )?;
            }
            WindowsGuiOp::StretchDIBits => {
                if declaration.scalar_parameters
                    != [
                        u64_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, u32_t, u32_t,
                    ]
                    || declaration.structural_parameters.len() != 2
                    || declaration.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                // `pixels` is a borrowed fixed array of 32bpp pixels; `info` is at least 40 bytes.
                require_layout(0, StructuralAccess::SharedBorrow, 4, None, &mut layouts)?;
                require_layout(1, StructuralAccess::SharedBorrow, 40, None, &mut layouts)?;
            }
        }

        let signature = super::host_services::admit_platform_call(program, declaration, binding)?;
        let aggregate_arguments = &GUI_STORAGE_ARGUMENT_INDICES[..layouts.len()];
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            op,
            layouts,
            aggregate_arguments,
        }))
    }
}

import_signature_via_clone!(WindowsGuiImport);

#[cfg(windows)]
fn buffer_argument_index(buffer: &TerminalBoundaryStorageBuffer) -> usize {
    match buffer {
        TerminalBoundaryStorageBuffer::Scalar(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::Structural(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::ByteView(buffer) => buffer.argument_index(),
    }
}

// Require exactly one captured storage buffer per structural argument index so
// duplicate or missing captures fail closed before calling Win32.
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
        TerminalEffectRejection::new("Windows GUI argument lost its captured storage")
    })?;
    if matching.next().is_some() {
        return Err(TerminalEffectRejection::new(
            "Windows GUI argument has repeated storage captures",
        ));
    }
    Ok(slot)
}

#[cfg(any(windows, test))]
fn scalar_u32(args: &[TerminalScalarValue], idx: usize) -> Result<u32, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 32)
        .map_err(|_| TerminalEffectRejection::new("u32 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Unsigned(v),
    }) = args.get(idx)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows GUI expected u32 scalar argument",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows GUI u32 scalar carrier mismatch",
        ));
    }
    u32::try_from(*v)
        .map_err(|_| TerminalEffectRejection::new("Windows GUI u32 argument out of range"))
}

#[cfg(any(windows, test))]
fn scalar_i32(args: &[TerminalScalarValue], idx: usize) -> Result<i32, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Signed, 32)
        .map_err(|_| TerminalEffectRejection::new("i32 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Signed(v),
    }) = args.get(idx)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows GUI expected i32 scalar argument",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows GUI i32 scalar carrier mismatch",
        ));
    }
    i32::try_from(*v)
        .map_err(|_| TerminalEffectRejection::new("Windows GUI i32 argument out of range"))
}

#[cfg(any(windows, test))]
fn scalar_u64(args: &[TerminalScalarValue], idx: usize) -> Result<u64, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("u64 carrier unavailable"))?;
    let Some(TerminalScalarValue::Integer {
        scalar_type,
        value: int_value @ IntegerValue::Unsigned(v),
    }) = args.get(idx)
    else {
        return Err(TerminalEffectRejection::new(
            "Windows GUI expected u64 scalar argument",
        ));
    };
    if *scalar_type != expected || !scalar_type.admits(*int_value) {
        return Err(TerminalEffectRejection::new(
            "Windows GUI u64 scalar carrier mismatch",
        ));
    }
    u64::try_from(*v)
        .map_err(|_| TerminalEffectRejection::new("Windows GUI u64 argument out of range"))
}

#[cfg(windows)]
fn result_i32(value: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Signed, 32)
        .map_err(|_| TerminalEffectRejection::new("i32 carrier unavailable"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Signed(i128::from(value)),
    }))
}

#[cfg(windows)]
fn result_u64(value: u64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("u64 carrier unavailable"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    }))
}

#[cfg(windows)]
fn result_i64(value: i64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Signed, 64)
        .map_err(|_| TerminalEffectRejection::new("i64 carrier unavailable"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Signed(i128::from(value)),
    }))
}

impl TerminalEffectHandler for WindowsGuiImport {
    handle_effect_requires_dispatch!("Windows GUI import requires effect dispatch");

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

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        #[cfg(not(windows))]
        {
            let _ = (effect, byte_buffers, storage_buffers);
            Err(TerminalEffectRejection::new(
                "Windows GUI boundary import requires a Windows host",
            ))
        }
        #[cfg(windows)]
        {
            use native_provider_runtime::windows_gui;
            let invalid = super::refusal("Windows GUI operands differ from the installed contract");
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
            let args = call.arguments;
            let map_err = |msg: &'static str| TerminalEffectRejection::new(msg);
            match self.op {
                WindowsGuiOp::CreateWindowExA => {
                    let class_slot = find_storage_slot(storage_buffers, 0)?;
                    let title_slot = find_storage_slot(storage_buffers, 1)?;
                    let class_len =
                        usize::try_from(self.layouts[0].byte_size).map_err(|_| invalid())?;
                    let title_len =
                        usize::try_from(self.layouts[1].byte_size).map_err(|_| invalid())?;
                    let class_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[class_slot..=class_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        class_len,
                        StorageTransfer::Observe,
                    )?;
                    let title_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[title_slot..=title_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[1]),
                        title_len,
                        StorageTransfer::Observe,
                    )?;
                    let hwnd = windows_gui::create_window_ex_a(
                        scalar_u32(args, 0)?,
                        &class_buf.bytes,
                        &title_buf.bytes,
                        scalar_u32(args, 1)?,
                        scalar_i32(args, 2)?,
                        scalar_i32(args, 3)?,
                        scalar_i32(args, 4)?,
                        scalar_i32(args, 5)?,
                        scalar_u64(args, 6)?,
                        scalar_u64(args, 7)?,
                        scalar_u64(args, 8)?,
                        scalar_u64(args, 9)?,
                    )
                    .map_err(map_err)?;
                    result_u64(hwnd)
                }
                WindowsGuiOp::GetForegroundWindow => {
                    result_u64(windows_gui::get_foreground_window())
                }
                WindowsGuiOp::IsWindow => {
                    result_i32(windows_gui::is_window(scalar_u64(args, 0)?).map_err(map_err)?)
                }
                WindowsGuiOp::DestroyWindow => {
                    result_i32(windows_gui::destroy_window(scalar_u64(args, 0)?).map_err(map_err)?)
                }
                WindowsGuiOp::PeekMessageA => {
                    let msg_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut msg_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[msg_slot..=msg_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        48,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw: [u8; 48] = msg_buf
                        .bytes
                        .get(..48)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let present = windows_gui::peek_message_a(
                        &mut raw,
                        scalar_u64(args, 0)?,
                        scalar_u32(args, 1)?,
                        scalar_u32(args, 2)?,
                        scalar_u32(args, 3)?,
                    )
                    .map_err(map_err)?;
                    msg_buf.bytes[..48].copy_from_slice(&raw);
                    msg_buf.stage(&mut storage_buffers[msg_slot..=msg_slot], 48)?;
                    result_i32(present)
                }
                WindowsGuiOp::TranslateMessage => {
                    let msg_slot = find_storage_slot(storage_buffers, 0)?;
                    let msg_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[msg_slot..=msg_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        48,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; 48] = msg_buf
                        .bytes
                        .get(..48)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    result_i32(windows_gui::translate_message(&raw))
                }
                WindowsGuiOp::DispatchMessageA => {
                    let msg_slot = find_storage_slot(storage_buffers, 0)?;
                    let msg_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[msg_slot..=msg_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        48,
                        StorageTransfer::Observe,
                    )?;
                    let raw: [u8; 48] = msg_buf
                        .bytes
                        .get(..48)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    result_i64(windows_gui::dispatch_message_a(&raw))
                }
                WindowsGuiOp::GetAsyncKeyState => {
                    result_i32(windows_gui::get_async_key_state(scalar_u32(args, 0)?))
                }
                WindowsGuiOp::AdjustWindowRectEx => {
                    let rect_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut rect_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[rect_slot..=rect_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        16,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw: [u8; 16] = rect_buf
                        .bytes
                        .get(..16)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let ok = windows_gui::adjust_window_rect_ex(
                        &mut raw,
                        scalar_u32(args, 0)?,
                        scalar_i32(args, 1)?,
                        scalar_u32(args, 2)?,
                    );
                    rect_buf.bytes[..16].copy_from_slice(&raw);
                    rect_buf.stage(&mut storage_buffers[rect_slot..=rect_slot], 16)?;
                    result_i32(ok)
                }
                WindowsGuiOp::GetDC => {
                    result_u64(windows_gui::get_dc(scalar_u64(args, 0)?).map_err(map_err)?)
                }
                WindowsGuiOp::ReleaseDC => result_i32(
                    windows_gui::release_dc(scalar_u64(args, 0)?, scalar_u64(args, 1)?)
                        .map_err(map_err)?,
                ),
                WindowsGuiOp::GetClientRect => {
                    let rect_slot = find_storage_slot(storage_buffers, 0)?;
                    let mut rect_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[rect_slot..=rect_slot],
                        StructuralAccess::MutableBorrow,
                        Some(&self.layouts[0]),
                        16,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    let mut raw: [u8; 16] = rect_buf
                        .bytes
                        .get(..16)
                        .and_then(|s| s.try_into().ok())
                        .ok_or_else(invalid)?;
                    let ok = windows_gui::get_client_rect(scalar_u64(args, 0)?, &mut raw)
                        .map_err(map_err)?;
                    rect_buf.bytes[..16].copy_from_slice(&raw);
                    rect_buf.stage(&mut storage_buffers[rect_slot..=rect_slot], 16)?;
                    result_i32(ok)
                }
                WindowsGuiOp::StretchDIBits => {
                    let pixels_slot = find_storage_slot(storage_buffers, 0)?;
                    let info_slot = find_storage_slot(storage_buffers, 1)?;
                    let pixels_len =
                        usize::try_from(self.layouts[0].byte_size).map_err(|_| invalid())?;
                    let info_len =
                        usize::try_from(self.layouts[1].byte_size).map_err(|_| invalid())?;
                    let pixels_buf = CapturedStorage::capture(
                        0,
                        &storage_buffers[pixels_slot..=pixels_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        pixels_len,
                        StorageTransfer::Observe,
                    )?;
                    let info_buf = CapturedStorage::capture(
                        1,
                        &storage_buffers[info_slot..=info_slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[1]),
                        info_len,
                        StorageTransfer::Observe,
                    )?;
                    let copied = windows_gui::stretch_dibits(
                        scalar_u64(args, 0)?,
                        scalar_i32(args, 1)?,
                        scalar_i32(args, 2)?,
                        scalar_i32(args, 3)?,
                        scalar_i32(args, 4)?,
                        scalar_i32(args, 5)?,
                        scalar_i32(args, 6)?,
                        scalar_i32(args, 7)?,
                        scalar_i32(args, 8)?,
                        &pixels_buf.bytes,
                        &info_buf.bytes,
                        scalar_u32(args, 9)?,
                        scalar_u32(args, 10)?,
                    )
                    .map_err(map_err)?;
                    result_i32(copied)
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
        profile: TargetProfile,
    ) -> NormalizedForeignLocator {
        target::normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: library.to_vec(),
                export: export.to_vec(),
            },
            profile,
        )
        .unwrap()
    }

    #[test]
    fn selects_exact_user32_and_gdi32_exports_and_rejects_unrelated_locators() {
        assert_eq!(
            WindowsGuiOp::select(&pe_locator(
                b"user32.dll",
                b"CreateWindowExA",
                TargetProfile::WindowsX64
            )),
            Some(WindowsGuiOp::CreateWindowExA)
        );
        assert_eq!(
            WindowsGuiOp::select(&pe_locator(
                b"gdi32.dll",
                b"StretchDIBits",
                TargetProfile::WindowsArm64
            )),
            Some(WindowsGuiOp::StretchDIBits)
        );
        assert_eq!(
            WindowsGuiOp::select(&pe_locator(
                b"kernel32.dll",
                b"Sleep",
                TargetProfile::WindowsX64
            )),
            None
        );
        assert_eq!(
            WindowsGuiOp::select(&pe_locator(
                b"user32.dll",
                b"MessageBoxA",
                TargetProfile::WindowsX64
            )),
            None
        );
    }

    #[test]
    fn windows_gui_scalar_extractors_require_exact_carrier_and_bounds() {
        let u32_t = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let args = [
            TerminalScalarValue::Integer {
                scalar_type: u32_t,
                value: IntegerValue::Unsigned(11),
            },
            TerminalScalarValue::Integer {
                scalar_type: i32_t,
                value: IntegerValue::Signed(-5),
            },
            TerminalScalarValue::Integer {
                scalar_type: u64_t,
                value: IntegerValue::Unsigned(99),
            },
            TerminalScalarValue::Integer {
                scalar_type: i32_t,
                value: IntegerValue::Signed(i128::from(i32::MAX) + 1),
            },
        ];
        assert_eq!(scalar_u32(&args, 0).unwrap(), 11);
        assert!(scalar_u32(&args, 2).is_err());
        assert_eq!(scalar_i32(&args, 1).unwrap(), -5);
        assert!(scalar_i32(&args, 3).is_err());
        assert_eq!(scalar_u64(&args, 2).unwrap(), 99);
        assert!(scalar_u64(&args, 0).is_err());
    }
}
