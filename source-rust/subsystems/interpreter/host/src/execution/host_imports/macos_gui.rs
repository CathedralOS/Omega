use native_provider_runtime::host_storage::COCOA_RECT;
// We admit and dispatch macOS AppKit, Objective-C, CoreGraphics, and
// CoreFoundation GUI/image boundary imports through `native-provider-runtime`'s
// validated Darwin wrappers so `terminal-runtime` stays `#![forbid(unsafe_code)]`.

use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{
    BoundaryMachineId, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};
#[cfg(any(target_os = "macos", test))]
use semantic_vocabulary::{IeeeFloatValue, IntegerValue};
use target::{ForeignLocatorCandidate, NormalizedForeignLocator, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
#[cfg(target_os = "macos")]
use terminal_interpreter::TerminalBoundaryStorageBuffer;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, ByteSequenceCarrier,
    StructuralAccess, StructuralTypeShape,
};

use super::TerminalRuntimeError;
#[cfg(target_os = "macos")]
use super::borrowed_storage::{CapturedStorage, StorageTransfer};

use native_provider_runtime::MacosGuiSymbol;
fn select(locator: &NormalizedForeignLocator) -> Option<MacosGuiSymbol> {
    if !matches!(
        locator.target(),
        TargetProfile::MacosArm64 | TargetProfile::MacosX64
    ) {
        return None;
    }
    let ForeignLocatorCandidate::MachODylibSymbol {
        install_name,
        symbol,
    } = locator.locator()
    else {
        return None;
    };
    MacosGuiSymbol::resolve(install_name, symbol)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MacosGuiOperation {
    NsApplicationLoad,
    ObjcGetClass,
    SelRegisterName,
    ObjcMsgSend,
    ObjcMsgSendVoid,
    ObjcMsgSendScalar,
    ObjcMsgSendScalarVoid,
    ObjcMsgSendBoolVoid,
    ObjcMsgSendSizeVoid,
    ObjcMsgSendDelayed,
    ObjcMsgSendRectFlat,
    ObjcMsgSendRectRecord,
    ObjcMsgSendImageSize,
    ObjcMsgSendCString,
    ObjcMsgSendScalar4,
    ObjcAutoreleasePoolPush,
    ObjcAutoreleasePoolPop,
    CgColorSpaceCreateDeviceRgb,
    CgColorSpaceRelease,
    CgEventSourceKeyState,
    CfDataCreate,
    CfRelease,
    CgDataProviderCreateWithCfData,
    CgDataProviderRelease,
    CgImageRelease,
    CgImageCreate,
}

const SINGLE_STORAGE_ARGUMENT: [usize; 1] = [0];

pub(super) struct MacosGuiImport {
    signature: TerminalImportSignature,
    #[cfg_attr(not(target_os = "macos"), allow(dead_code))]
    boundary: BoundaryMachineId,
    #[cfg_attr(not(target_os = "macos"), allow(dead_code))]
    operation: MacosGuiOperation,
    #[cfg_attr(not(target_os = "macos"), allow(dead_code))]
    layouts: Vec<NativeBorrowedStorageLayout>, // Retained layouts for C-string and NSRect aggregate formals.
    aggregate_arguments: &'static [usize], // Structural argument indices requiring capture before dispatch.
}

fn integer_scalar(sign: IntegerSign, bits: u16) -> Result<ScalarType, TerminalRuntimeError> {
    IntegerType::new(sign, bits)
        .map(ScalarType::Integer)
        .map_err(|_| {
            TerminalRuntimeError::missing(
                "runtime-macos-gui",
                "invalid integer carrier in macOS GUI import contract",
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

fn is_shared_byte_view(
    program: &TerminalProgram,
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> bool {
    matches!(
        program.structural_type(structural_type).map(|row| &row.shape),
        Some(StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView { access }
        )) if !access.is_some_and(|ceiling| ceiling != StructuralAccess::SharedBorrow)
    )
}

impl MacosGuiImport {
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
        let Some(symbol) = select(locator) else {
            return Ok(None);
        };
        // The in-process GUI model handles Core GUI authority reach directly on
        // the host main thread. Calls reaching non-GUI package-local services
        // (such as Darwin WAV playback reaching `AudioOutput`) need an
        // explicitly sponsored native worker instead. Never forward a
        // synchronous guest entry to the worker.
        if delegation == crate::execution::TerminalNativeServiceDelegation::MatchingHost
            && declaration.published_synchronous_entries.is_empty()
            && declaration.reach_beyond_owning_supply().any(|service| {
                !super::host_services::is_platform_service_reach(
                    program.module(),
                    service,
                    super::host_services::PlatformService::Gui,
                )
            })
        {
            return Ok(None);
        }
        if Some(locator.target()) != TargetProfile::host_if_supported() {
            return Err(TerminalRuntimeError::missing(
                "runtime-macos-gui",
                "macOS GUI boundary import requires a matching macOS host",
            ));
        }
        super::host_services::admit_platform_services(
            program.module(),
            declaration,
            delegation,
            super::host_services::PlatformService::Gui,
        )?;

        let u8_scalar = integer_scalar(IntegerSign::Unsigned, 8)?;
        let u32_scalar = integer_scalar(IntegerSign::Unsigned, 32)?;
        let u64_scalar = integer_scalar(IntegerSign::Unsigned, 64)?;
        let f64_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let bool_scalar = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);

        let mismatch = || {
            TerminalRuntimeError::missing(
                "runtime-macos-gui",
                format!("macOS GUI import {symbol:?} differs from its exact declaration contract"),
            )
        };

        let mut layouts = Vec::new();
        let require_layout = |argument_index: usize,
                              access: StructuralAccess,
                              minimum_bytes: usize,
                              exact_bytes: Option<usize>,
                              layouts: &mut Vec<NativeBorrowedStorageLayout>|
         -> Result<(), TerminalRuntimeError> {
            let formal = declaration
                .structural_parameters
                .get(argument_index)
                .ok_or_else(mismatch)?;
            if formal.access != access {
                return Err(mismatch());
            }
            let layout =
                find_layout(storage_layouts, formal.structural_type).ok_or_else(mismatch)?;
            if (layout.byte_size as usize) < minimum_bytes
                || exact_bytes.is_some_and(|exact| (layout.byte_size as usize) != exact)
            {
                return Err(mismatch());
            }
            layouts.push(layout);
            Ok(())
        };

        let mut aggregate_arguments: &'static [usize] = &[];
        let operation = match symbol {
            MacosGuiSymbol::NsApplicationLoad => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(bool_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::NsApplicationLoad
            }
            MacosGuiSymbol::ObjcGetClass | MacosGuiSymbol::SelRegisterName => {
                if !declaration.scalar_parameters.is_empty()
                    || declaration.structural_parameters.len() != 1
                    || declaration.parameter_order != [BoundaryParameterKind::Structural]
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                require_layout(0, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
                aggregate_arguments = &SINGLE_STORAGE_ARGUMENT;
                if symbol == MacosGuiSymbol::ObjcGetClass {
                    MacosGuiOperation::ObjcGetClass
                } else {
                    MacosGuiOperation::SelRegisterName
                }
            }
            MacosGuiSymbol::ObjcMsgSend => {
                if declaration.scalar_parameters == [u64_scalar, u64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    MacosGuiOperation::ObjcMsgSend
                } else if declaration.scalar_parameters == [u64_scalar, u64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result.is_unit()
                {
                    MacosGuiOperation::ObjcMsgSendVoid
                } else if declaration.scalar_parameters == [u64_scalar, u64_scalar, u64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    MacosGuiOperation::ObjcMsgSendScalar
                } else if declaration.scalar_parameters == [u64_scalar, u64_scalar, u64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result.is_unit()
                {
                    MacosGuiOperation::ObjcMsgSendScalarVoid
                } else if declaration.scalar_parameters == [u64_scalar, u64_scalar, u8_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result.is_unit()
                {
                    MacosGuiOperation::ObjcMsgSendBoolVoid
                } else if declaration.scalar_parameters
                    == [u64_scalar, u64_scalar, f64_scalar, f64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result.is_unit()
                {
                    MacosGuiOperation::ObjcMsgSendSizeVoid
                } else if declaration.scalar_parameters
                    == [u64_scalar, u64_scalar, u64_scalar, u64_scalar, f64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result.is_unit()
                {
                    MacosGuiOperation::ObjcMsgSendDelayed
                } else if declaration.scalar_parameters
                    == [
                        u64_scalar, u64_scalar, f64_scalar, f64_scalar, f64_scalar, f64_scalar,
                        u64_scalar, u64_scalar, u64_scalar,
                    ]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    MacosGuiOperation::ObjcMsgSendRectFlat
                } else if declaration.scalar_parameters
                    == [u64_scalar, u64_scalar, u64_scalar, u64_scalar, u64_scalar]
                    && declaration.structural_parameters.len() == 1
                    && declaration.parameter_order
                        == [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                        ]
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    require_layout(
                        0,
                        StructuralAccess::Owned,
                        COCOA_RECT,
                        Some(COCOA_RECT),
                        &mut layouts,
                    )?;
                    aggregate_arguments = &SINGLE_STORAGE_ARGUMENT;
                    MacosGuiOperation::ObjcMsgSendRectRecord
                } else if declaration.scalar_parameters
                    == [u64_scalar, u64_scalar, u64_scalar, f64_scalar, f64_scalar]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    MacosGuiOperation::ObjcMsgSendImageSize
                } else if declaration.scalar_parameters == [u64_scalar, u64_scalar]
                    && declaration.structural_parameters.len() == 1
                    && declaration.parameter_order
                        == [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                        ]
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    require_layout(0, StructuralAccess::SharedBorrow, 1, None, &mut layouts)?;
                    aggregate_arguments = &SINGLE_STORAGE_ARGUMENT;
                    MacosGuiOperation::ObjcMsgSendCString
                } else if declaration.scalar_parameters
                    == [
                        u64_scalar, u64_scalar, u64_scalar, u64_scalar, u64_scalar, u64_scalar,
                    ]
                    && declaration.structural_parameters.is_empty()
                    && declaration.result == BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    MacosGuiOperation::ObjcMsgSendScalar4
                } else {
                    return Err(mismatch());
                }
            }
            MacosGuiSymbol::ObjcAutoreleasePoolPush => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::ObjcAutoreleasePoolPush
            }
            MacosGuiSymbol::ObjcAutoreleasePoolPop => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::ObjcAutoreleasePoolPop
            }
            MacosGuiSymbol::CgColorSpaceCreateDeviceRgb => {
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgColorSpaceCreateDeviceRgb
            }
            MacosGuiSymbol::CgColorSpaceRelease => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || !declaration.result.is_unit()
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgColorSpaceRelease
            }
            MacosGuiSymbol::CgEventSourceKeyState => {
                if declaration.scalar_parameters != [u64_scalar, u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgEventSourceKeyState
            }
            MacosGuiSymbol::CfDataCreate => {
                if declaration.scalar_parameters != [u64_scalar]
                    || declaration.structural_parameters.len() != 1
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                        ]
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                let formal = &declaration.structural_parameters[0];
                if formal.access != StructuralAccess::SharedBorrow
                    || !is_shared_byte_view(program, formal.structural_type)
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CfDataCreate
            }
            MacosGuiSymbol::CfRelease => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || !declaration.result.is_unit()
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CfRelease
            }
            MacosGuiSymbol::CgDataProviderCreateWithCfData => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgDataProviderCreateWithCfData
            }
            MacosGuiSymbol::CgDataProviderRelease => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || !declaration.result.is_unit()
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgDataProviderRelease
            }
            MacosGuiSymbol::CgImageRelease => {
                if declaration.scalar_parameters != [u64_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || !declaration.result.is_unit()
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgImageRelease
            }
            MacosGuiSymbol::CgImageCreate => {
                if declaration.scalar_parameters
                    != [
                        u64_scalar,
                        u64_scalar,
                        u64_scalar,
                        u64_scalar,
                        u64_scalar,
                        u64_scalar,
                        u32_scalar,
                        u64_scalar,
                        u64_scalar,
                        bool_scalar,
                        u32_scalar,
                    ]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.result != BoundaryMachineResult::Scalar(u64_scalar.into())
                {
                    return Err(mismatch());
                }
                MacosGuiOperation::CgImageCreate
            }
        };

        let signature = super::host_services::admit_platform_call(program, declaration, binding)?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            layouts,
            aggregate_arguments,
        }))
    }
}

import_signature_via_clone!(MacosGuiImport);

#[cfg(target_os = "macos")]
fn buffer_argument_index(buffer: &TerminalBoundaryStorageBuffer) -> usize {
    match buffer {
        TerminalBoundaryStorageBuffer::Scalar(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::Structural(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::ByteView(buffer) => buffer.argument_index(),
    }
}

#[cfg(target_os = "macos")]
fn find_storage_slot(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument_index: usize,
) -> Result<usize, TerminalEffectRejection> {
    let mut matching = buffers
        .iter()
        .enumerate()
        .filter(|(_, buffer)| buffer_argument_index(buffer) == argument_index);
    let (slot, _) = matching.next().ok_or_else(|| {
        TerminalEffectRejection::new("macOS GUI argument lost its captured storage")
    })?;
    if matching.next().is_some() {
        return Err(TerminalEffectRejection::new(
            "macOS GUI argument has repeated storage captures",
        ));
    }
    Ok(slot)
}

#[cfg(any(target_os = "macos", test))]
fn scalar_u8(
    arguments: &[TerminalScalarValue],
    index: usize,
) -> Result<u8, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 8)
        .map_err(|_| TerminalEffectRejection::new("u8 carrier unavailable"))?;
    match arguments.get(index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(value),
        }) if *scalar_type == expected && scalar_type.admits(*int_value) => u8::try_from(*value)
            .map_err(|_| TerminalEffectRejection::new("macOS GUI u8 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "macOS GUI expected u8 scalar argument",
        )),
    }
}

#[cfg(any(target_os = "macos", test))]
fn scalar_u32(
    arguments: &[TerminalScalarValue],
    index: usize,
) -> Result<u32, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 32)
        .map_err(|_| TerminalEffectRejection::new("u32 carrier unavailable"))?;
    match arguments.get(index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(value),
        }) if *scalar_type == expected && scalar_type.admits(*int_value) => u32::try_from(*value)
            .map_err(|_| TerminalEffectRejection::new("macOS GUI u32 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "macOS GUI expected u32 scalar argument",
        )),
    }
}

#[cfg(any(target_os = "macos", test))]
fn scalar_u64(
    arguments: &[TerminalScalarValue],
    index: usize,
) -> Result<u64, TerminalEffectRejection> {
    let expected = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("u64 carrier unavailable"))?;
    match arguments.get(index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(value),
        }) if *scalar_type == expected && scalar_type.admits(*int_value) => u64::try_from(*value)
            .map_err(|_| TerminalEffectRejection::new("macOS GUI u64 argument out of range")),
        _ => Err(TerminalEffectRejection::new(
            "macOS GUI expected u64 scalar argument",
        )),
    }
}

#[cfg(any(target_os = "macos", test))]
fn scalar_f64(
    arguments: &[TerminalScalarValue],
    index: usize,
) -> Result<f64, TerminalEffectRejection> {
    match arguments.get(index) {
        Some(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits))) => {
            Ok(f64::from_bits(*bits))
        }
        _ => Err(TerminalEffectRejection::new(
            "macOS GUI expected f64 scalar argument",
        )),
    }
}

#[cfg(any(target_os = "macos", test))]
fn scalar_bool(
    arguments: &[TerminalScalarValue],
    index: usize,
) -> Result<bool, TerminalEffectRejection> {
    match arguments.get(index) {
        Some(TerminalScalarValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE)) => {
            Ok(*value)
        }
        _ => Err(TerminalEffectRejection::new(
            "macOS GUI expected bool scalar argument",
        )),
    }
}

#[cfg(target_os = "macos")]
fn result_u64(value: u64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("u64 carrier unavailable"))?;
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    }))
}

impl TerminalEffectHandler for MacosGuiImport {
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
        #[cfg(not(target_os = "macos"))]
        {
            let _ = (effect, byte_buffers, storage_buffers);
            Err(TerminalEffectRejection::new(
                "macOS GUI boundary import requires a macOS host",
            ))
        }
        #[cfg(target_os = "macos")]
        {
            use native_provider_runtime::macos_gui;
            let invalid = super::refusal("macOS GUI operands differ from the installed contract");
            let call = super::call_operands(effect, invalid)?;
            let byte_sequence_valid = match self.operation {
                MacosGuiOperation::CfDataCreate => {
                    matches!(call.byte_sequence_arguments, [Some(_)])
                }
                MacosGuiOperation::NsApplicationLoad
                | MacosGuiOperation::ObjcGetClass
                | MacosGuiOperation::SelRegisterName
                | MacosGuiOperation::ObjcMsgSend
                | MacosGuiOperation::ObjcMsgSendVoid
                | MacosGuiOperation::ObjcMsgSendScalar
                | MacosGuiOperation::ObjcMsgSendScalarVoid
                | MacosGuiOperation::ObjcMsgSendBoolVoid
                | MacosGuiOperation::ObjcMsgSendSizeVoid
                | MacosGuiOperation::ObjcMsgSendDelayed
                | MacosGuiOperation::ObjcMsgSendRectFlat
                | MacosGuiOperation::ObjcMsgSendRectRecord
                | MacosGuiOperation::ObjcMsgSendImageSize
                | MacosGuiOperation::ObjcMsgSendCString
                | MacosGuiOperation::ObjcMsgSendScalar4
                | MacosGuiOperation::ObjcAutoreleasePoolPush
                | MacosGuiOperation::ObjcAutoreleasePoolPop
                | MacosGuiOperation::CgColorSpaceCreateDeviceRgb
                | MacosGuiOperation::CgColorSpaceRelease
                | MacosGuiOperation::CgEventSourceKeyState
                | MacosGuiOperation::CfRelease
                | MacosGuiOperation::CgDataProviderCreateWithCfData
                | MacosGuiOperation::CgDataProviderRelease
                | MacosGuiOperation::CgImageRelease
                | MacosGuiOperation::CgImageCreate => {
                    call.byte_sequence_arguments.iter().all(Option::is_none)
                }
            };
            if *call.boundary != self.boundary
                || *call.result != self.signature.result
                || call.arguments.len() != self.signature.scalar_parameters.len()
                || call.structural_arguments.len() != self.signature.structural_parameters.len()
                || call.byte_sequence_arguments.len() != call.structural_arguments.len()
                || !byte_sequence_valid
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
            let map_error = |message: &'static str| TerminalEffectRejection::new(message);
            match self.operation {
                MacosGuiOperation::NsApplicationLoad => Ok(TerminalEffectResult::Scalar(
                    TerminalScalarValue::BooleanBits(
                        macos_gui::appkit_load().map_err(map_error)?,
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                )),
                MacosGuiOperation::ObjcGetClass => {
                    let slot = find_storage_slot(storage_buffers, 0)?;
                    let name_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[slot..=slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::Observe,
                    )?;
                    result_u64(macos_gui::objc_get_class(&name_buffer.bytes).map_err(map_error)?)
                }
                MacosGuiOperation::SelRegisterName => {
                    let slot = find_storage_slot(storage_buffers, 0)?;
                    let name_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[slot..=slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        self.layouts[0].byte_size as usize,
                        StorageTransfer::Observe,
                    )?;
                    result_u64(macos_gui::sel_register_name(&name_buffer.bytes).map_err(map_error)?)
                }
                MacosGuiOperation::ObjcMsgSend => result_u64(
                    macos_gui::objc_msg_send(scalar_u64(arguments, 0)?, scalar_u64(arguments, 1)?)
                        .map_err(map_error)?,
                ),
                MacosGuiOperation::ObjcMsgSendVoid => {
                    macos_gui::objc_msg_send_void(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                    )
                    .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::ObjcMsgSendScalar => result_u64(
                    macos_gui::objc_msg_send_scalar(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                    )
                    .map_err(map_error)?,
                ),
                MacosGuiOperation::ObjcMsgSendScalarVoid => {
                    macos_gui::objc_msg_send_scalar_void(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                    )
                    .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::ObjcMsgSendBoolVoid => {
                    macos_gui::objc_msg_send_bool_void(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u8(arguments, 2)?,
                    )
                    .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::ObjcMsgSendSizeVoid => {
                    macos_gui::objc_msg_send_size_void(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_f64(arguments, 2)?,
                        scalar_f64(arguments, 3)?,
                    )
                    .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::ObjcMsgSendDelayed => {
                    macos_gui::objc_msg_send_delayed(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                        scalar_u64(arguments, 3)?,
                        scalar_f64(arguments, 4)?,
                    )
                    .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::ObjcMsgSendRectFlat => result_u64(
                    macos_gui::objc_msg_send_rect(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_f64(arguments, 2)?,
                        scalar_f64(arguments, 3)?,
                        scalar_f64(arguments, 4)?,
                        scalar_f64(arguments, 5)?,
                        scalar_u64(arguments, 6)?,
                        scalar_u64(arguments, 7)?,
                        scalar_u64(arguments, 8)?,
                    )
                    .map_err(map_error)?,
                ),
                MacosGuiOperation::ObjcMsgSendRectRecord => {
                    let slot = find_storage_slot(storage_buffers, 0)?;
                    let rect_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[slot..=slot],
                        StructuralAccess::Owned,
                        Some(&self.layouts[0]),
                        COCOA_RECT,
                        StorageTransfer::Observe,
                    )?;
                    let raw_rect: [u8; COCOA_RECT] = rect_buffer
                        .bytes
                        .get(..COCOA_RECT)
                        .and_then(|slice| slice.try_into().ok())
                        .ok_or_else(invalid)?;
                    result_u64(
                        macos_gui::objc_msg_send_rect_bytes(
                            scalar_u64(arguments, 0)?,
                            scalar_u64(arguments, 1)?,
                            &raw_rect,
                            scalar_u64(arguments, 2)?,
                            scalar_u64(arguments, 3)?,
                            scalar_u64(arguments, 4)?,
                        )
                        .map_err(map_error)?,
                    )
                }
                MacosGuiOperation::ObjcMsgSendImageSize => result_u64(
                    macos_gui::objc_msg_send_image_size(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                        scalar_f64(arguments, 3)?,
                        scalar_f64(arguments, 4)?,
                    )
                    .map_err(map_error)?,
                ),
                MacosGuiOperation::ObjcMsgSendCString => {
                    let slot = find_storage_slot(storage_buffers, 0)?;
                    let text_length =
                        usize::try_from(self.layouts[0].byte_size).map_err(|_| invalid())?;
                    let text_buffer = CapturedStorage::capture(
                        0,
                        &storage_buffers[slot..=slot],
                        StructuralAccess::SharedBorrow,
                        Some(&self.layouts[0]),
                        text_length,
                        StorageTransfer::Observe,
                    )?;
                    result_u64(
                        macos_gui::objc_msg_send_c_string(
                            scalar_u64(arguments, 0)?,
                            scalar_u64(arguments, 1)?,
                            &text_buffer.bytes,
                        )
                        .map_err(map_error)?,
                    )
                }
                MacosGuiOperation::ObjcMsgSendScalar4 => result_u64(
                    macos_gui::objc_msg_send_scalar4(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                        scalar_u64(arguments, 3)?,
                        scalar_u64(arguments, 4)?,
                        scalar_u64(arguments, 5)?,
                    )
                    .map_err(map_error)?,
                ),
                MacosGuiOperation::ObjcAutoreleasePoolPush => {
                    result_u64(macos_gui::objc_autorelease_pool_push().map_err(map_error)?)
                }
                MacosGuiOperation::ObjcAutoreleasePoolPop => result_u64(
                    macos_gui::objc_autorelease_pool_pop(scalar_u64(arguments, 0)?)
                        .map_err(map_error)?,
                ),
                MacosGuiOperation::CgColorSpaceCreateDeviceRgb => {
                    result_u64(macos_gui::cg_color_space_create_device_rgb().map_err(map_error)?)
                }
                MacosGuiOperation::CgColorSpaceRelease => {
                    macos_gui::cg_color_space_release(scalar_u64(arguments, 0)?)
                        .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::CgEventSourceKeyState => result_u64(
                    macos_gui::cg_event_source_key_state(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                    )
                    .map_err(map_error)?,
                ),
                MacosGuiOperation::CfDataCreate => {
                    let [Some(presented)] = call.byte_sequence_arguments else {
                        return Err(invalid());
                    };
                    result_u64(
                        macos_gui::cf_data_create(scalar_u64(arguments, 0)?, presented.as_slice())
                            .map_err(map_error)?,
                    )
                }
                MacosGuiOperation::CfRelease => {
                    macos_gui::cf_release(scalar_u64(arguments, 0)?).map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::CgDataProviderCreateWithCfData => result_u64(
                    macos_gui::cg_data_provider_create_with_cf_data(scalar_u64(arguments, 0)?)
                        .map_err(map_error)?,
                ),
                MacosGuiOperation::CgDataProviderRelease => {
                    macos_gui::cg_data_provider_release(scalar_u64(arguments, 0)?)
                        .map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::CgImageRelease => {
                    macos_gui::cg_image_release(scalar_u64(arguments, 0)?).map_err(map_error)?;
                    Ok(TerminalEffectResult::Unit)
                }
                MacosGuiOperation::CgImageCreate => result_u64(
                    macos_gui::cg_image_create(
                        scalar_u64(arguments, 0)?,
                        scalar_u64(arguments, 1)?,
                        scalar_u64(arguments, 2)?,
                        scalar_u64(arguments, 3)?,
                        scalar_u64(arguments, 4)?,
                        scalar_u64(arguments, 5)?,
                        scalar_u32(arguments, 6)?,
                        scalar_u64(arguments, 7)?,
                        scalar_u64(arguments, 8)?,
                        scalar_bool(arguments, 9)?,
                        scalar_u32(arguments, 10)?,
                    )
                    .map_err(map_error)?,
                ),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boolean_foreign_storage_requires_the_declared_gui_byte() {
        let arguments = [
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
            TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::new(1).unwrap(),
            ),
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(1.0_f64.to_bits())),
        ];
        assert!(scalar_bool(&arguments, 0).unwrap());
        assert!(scalar_bool(&arguments, 1).is_err());
        assert!(scalar_bool(&arguments, 2).is_err());
        assert!(scalar_f64(&arguments, 0).is_err());
        assert_eq!(
            scalar_f64(&arguments, 2).unwrap().to_bits(),
            1.0_f64.to_bits()
        );
    }

    fn macho_locator(
        install_name: &[u8],
        symbol: &[u8],
        profile: TargetProfile,
    ) -> NormalizedForeignLocator {
        target::normalize_foreign_locator(
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: install_name.to_vec(),
                symbol: symbol.to_vec(),
            },
            profile,
        )
        .unwrap()
    }

    #[test]
    fn selects_exact_macos_gui_and_image_symbols_and_rejects_unrelated_locators() {
        assert_eq!(
            select(&macho_locator(
                b"/System/Library/Frameworks/AppKit.framework/AppKit",
                b"_NSApplicationLoad",
                TargetProfile::MacosArm64
            )),
            Some(MacosGuiSymbol::NsApplicationLoad)
        );
        assert_eq!(
            select(&macho_locator(
                b"/usr/lib/libobjc.A.dylib",
                b"_objc_msgSend",
                TargetProfile::MacosX64
            )),
            Some(MacosGuiSymbol::ObjcMsgSend)
        );
        assert_eq!(
            select(&macho_locator(
                b"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation",
                b"_CFDataCreate",
                TargetProfile::MacosArm64
            )),
            Some(MacosGuiSymbol::CfDataCreate)
        );
        assert_eq!(
            select(&macho_locator(
                b"/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics",
                b"_CGImageCreate",
                TargetProfile::MacosArm64
            )),
            Some(MacosGuiSymbol::CgImageCreate)
        );
        assert_eq!(
            select(&macho_locator(
                b"/usr/lib/libSystem.B.dylib",
                b"_dlsym",
                TargetProfile::MacosArm64
            )),
            None
        );
        assert_eq!(
            select(&macho_locator(
                b"/usr/lib/libobjc.A.dylib",
                b"_objc_allocateClassPair",
                TargetProfile::MacosArm64
            )),
            None
        );
    }

    #[test]
    fn macos_gui_scalar_extractors_require_exact_carrier_and_bounds() {
        let u8_t = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u32_t = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u8_args = [
            TerminalScalarValue::Integer {
                scalar_type: u8_t,
                value: IntegerValue::Unsigned(1),
            },
            TerminalScalarValue::Integer {
                scalar_type: u32_t,
                value: IntegerValue::Unsigned(1),
            },
        ];
        assert_eq!(scalar_u8(&u8_args, 0).unwrap(), 1);
        assert!(scalar_u8(&u8_args, 1).is_err());
        assert!(scalar_u8(&u8_args, 2).is_err());
        let arguments = [
            TerminalScalarValue::Integer {
                scalar_type: u32_t,
                value: IntegerValue::Unsigned(7),
            },
            TerminalScalarValue::Integer {
                scalar_type: u64_t,
                value: IntegerValue::Unsigned(7),
            },
            TerminalScalarValue::Integer {
                scalar_type: u32_t,
                value: IntegerValue::Unsigned(u128::from(u32::MAX) + 1),
            },
        ];
        assert_eq!(scalar_u32(&arguments, 0).unwrap(), 7);
        assert!(scalar_u32(&arguments, 1).is_err());
        assert!(scalar_u32(&arguments, 2).is_err());
        assert_eq!(scalar_u64(&arguments, 1).unwrap(), 7);
        assert!(scalar_u64(&arguments, 0).is_err());
    }
}
