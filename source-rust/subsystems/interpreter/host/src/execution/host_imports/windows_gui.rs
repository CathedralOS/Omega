/*
We admit and execute Windows user32/gdi32 GUI boundary imports on matching
Windows hosts.

Admission matches the exact PE import locator (`user32.dll` / `gdi32.dll` and
export name) for `windows_x86_64` or `windows_arm64`, validates the retained
declaration signature and structural storage layouts, and refuses non-Windows
hosts before guest effects. Execution delegates through `native-provider-runtime`'s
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
        let target = locator.target();
        if !matches!(
            target,
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return None;
        }
        const TABLE: &[(&[u8], &[u8], WindowsGuiOp)] = &[
            (
                b"user32.dll",
                b"CreateWindowExA",
                WindowsGuiOp::CreateWindowExA,
            ),
            (
                b"user32.dll",
                b"GetForegroundWindow",
                WindowsGuiOp::GetForegroundWindow,
            ),
            (b"user32.dll", b"IsWindow", WindowsGuiOp::IsWindow),
            (b"user32.dll", b"DestroyWindow", WindowsGuiOp::DestroyWindow),
            (b"user32.dll", b"PeekMessageA", WindowsGuiOp::PeekMessageA),
            (
                b"user32.dll",
                b"TranslateMessage",
                WindowsGuiOp::TranslateMessage,
            ),
            (
                b"user32.dll",
                b"DispatchMessageA",
                WindowsGuiOp::DispatchMessageA,
            ),
            (
                b"user32.dll",
                b"GetAsyncKeyState",
                WindowsGuiOp::GetAsyncKeyState,
            ),
            (
                b"user32.dll",
                b"AdjustWindowRectEx",
                WindowsGuiOp::AdjustWindowRectEx,
            ),
            (b"user32.dll", b"GetDC", WindowsGuiOp::GetDC),
            (b"user32.dll", b"ReleaseDC", WindowsGuiOp::ReleaseDC),
            (b"user32.dll", b"GetClientRect", WindowsGuiOp::GetClientRect),
            (b"gdi32.dll", b"StretchDIBits", WindowsGuiOp::StretchDIBits),
        ];
        for &(library, export, op) in TABLE {
            let offered = target::normalize_foreign_locator(
                ForeignLocatorCandidate::PeByName {
                    library: library.to_vec(),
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

pub(super) struct WindowsGuiImport {
    signature: TerminalImportSignature,
    #[cfg_attr(not(windows), allow(dead_code))]
    op: WindowsGuiOp,
    #[cfg_attr(not(windows), allow(dead_code))]
    layouts: Vec<NativeBorrowedStorageLayout>,
    aggregate_arguments: Vec<usize>,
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
        _program: &TerminalProgram,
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
        if declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn
            || !declaration.program_local_root_introductions.is_empty()
            || !binding.has_valid_entry_mechanism()
        {
            return Err(TerminalRuntimeError::missing(
                "runtime-windows-gui",
                "Windows GUI import requires normal return without introduced roots",
            ));
        }

        let u32_t = int_type(IntegerSign::Unsigned, 32)?;
        let i32_t = int_type(IntegerSign::Signed, 32)?;
        let u64_t = int_type(IntegerSign::Unsigned, 64)?;
        let i64_t = int_type(IntegerSign::Signed, 64)?;

        let signature = TerminalImportSignature::from(declaration);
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
            let formal = signature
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
                if signature.scalar_parameters
                    != [
                        u32_t, u32_t, i32_t, i32_t, i32_t, i32_t, u64_t, u64_t, u64_t, u64_t,
                    ]
                    || signature.structural_parameters.len() != 2
                    || signature.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
                require_layout(1, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
            }
            WindowsGuiOp::GetForegroundWindow => {
                if !signature.scalar_parameters.is_empty()
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::IsWindow | WindowsGuiOp::DestroyWindow => {
                if signature.scalar_parameters != [u64_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::PeekMessageA => {
                if signature.scalar_parameters != [u64_t, u32_t, u32_t, u32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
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
                if !signature.scalar_parameters.is_empty()
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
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
                if !signature.scalar_parameters.is_empty()
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i64_t.into())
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
                if signature.scalar_parameters != [u32_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::AdjustWindowRectEx => {
                if signature.scalar_parameters != [u32_t, i32_t, u32_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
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
                if signature.scalar_parameters != [u64_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(u64_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::ReleaseDC => {
                if signature.scalar_parameters != [u64_t, u64_t]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
            }
            WindowsGuiOp::GetClientRect => {
                if signature.scalar_parameters != [u64_t]
                    || signature.structural_parameters.len() != 1
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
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
                if signature.scalar_parameters
                    != [
                        u64_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, u32_t, u32_t,
                    ]
                    || signature.structural_parameters.len() != 2
                    || signature.result != BoundaryMachineResult::Scalar(i32_t.into())
                {
                    return Err(mismatch());
                }
                // `pixels` is a borrowed fixed array of 32bpp pixels; `info` is at least 40 bytes.
                require_layout(0, StructuralAccess::SharedBorrow, 4, None, &mut layouts)?;
                require_layout(1, StructuralAccess::SharedBorrow, 40, None, &mut layouts)?;
            }
        }

        let aggregate_arguments = (0..layouts.len()).collect();
        Ok(Some(Self {
            signature,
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

#[cfg(windows)]
fn scalar_u32(args: &[TerminalScalarValue], idx: usize) -> Result<u32, TerminalEffectRejection> {
    match args.get(idx) {
        Some(TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(v),
            ..
        }) => u32::try_from(*v)
            .map_err(|_| TerminalEffectRejection::new("Windows GUI u32 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows GUI expected u32 scalar argument",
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
            .map_err(|_| TerminalEffectRejection::new("Windows GUI i32 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows GUI expected i32 scalar argument",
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
            .map_err(|_| TerminalEffectRejection::new("Windows GUI u64 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "Windows GUI expected u64 scalar argument",
        )),
    }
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
                "Windows GUI boundary import requires a Windows host",
            ))
        }
        #[cfg(windows)]
        {
            use native_provider_runtime::windows_gui;
            let invalid = super::refusal("Windows GUI operands differ from the installed contract");
            let call = super::call_operands(effect, invalid)?;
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
}
