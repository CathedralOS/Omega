// Confined POSIX admission and effects. The operation contracts are also
// used by process libc. Only the actual OS operations depend on the backend.
pub(super) mod contracts;
#[cfg(target_os = "macos")]
mod darwin_mapped;
mod private;

use super::super::{CallOperands, call_operands};
use contracts::{Operation, Route};
use std::cell::Cell;
use std::ffi::CString;
use std::rc::Rc;

use native_provider_runtime::PrivateLinuxFilesystem;
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageBuffer, TerminalEffect, TerminalEffectHandler,
    TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature,
    TerminalProgram, TerminalReferencePayload, TerminalReferenceResult,
    TerminalReferenceScalarBacking, TerminalScalarBacking, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess};

use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};

use super::{FilesystemContext, Formal, TerminalRuntimeError, matches_signature, rejection};

struct Invocation<'call, 'memory> {
    call: CallOperands<'call>,
    bytes: &'memory mut [terminal_interpreter::TerminalBoundaryByteBuffer],
    buffers: &'memory mut [TerminalBoundaryStorageBuffer],
}

fn invalid() -> TerminalEffectRejection {
    rejection("confined POSIX invocation differs from its admitted signature")
}

#[derive(Debug)]
struct ErrnoBacking {
    errno: Rc<Cell<i32>>,
    scalar_type: IntegerType,
}

impl TerminalScalarBacking for ErrnoBacking {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        Ok(TerminalScalarValue::Integer {
            scalar_type: self.scalar_type,
            value: IntegerValue::Signed(i128::from(self.errno.get())),
        })
    }

    fn write(&self, _value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        Err(rejection(
            "shared errno reference backing cannot be written",
        ))
    }
}

pub(in super::super) struct ConfinedPosixLibcImport {
    signature: TerminalImportSignature,
    boundary: semantic_vocabulary::BoundaryMachineId,
    op: Operation,
    output_buffers: usize,
    errno_referent: Option<semantic_vocabulary::StructuralTypeId>, // Present only for `Operation::Errno`.
    captured: Vec<(usize, Option<NativeBorrowedStorageLayout>)>, // `(structural_index, layout)` for captured arrays/records (`None` for scalar refs).
    captured_arguments: Vec<usize>,
    context: FilesystemContext,
    authority: Result<(), &'static str>,
}

fn i32_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 32).expect("i32 integer type")
}

fn i64_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 64).expect("i64 integer type")
}

fn read_path(
    buffer: &[TerminalBoundaryStorageBuffer],
    argument: usize,
    layout: &NativeBorrowedStorageLayout,
    invalid: impl Fn() -> TerminalEffectRejection,
) -> Result<CString, TerminalEffectRejection> {
    let captured = CapturedStorage::capture(
        argument,
        buffer,
        StructuralAccess::SharedBorrow,
        Some(layout),
        usize::try_from(layout.byte_size).map_err(|_| invalid())?,
        StorageTransfer::Observe,
    )?;
    CString::from_vec_with_nul(captured.terminated_prefix()?.to_vec()).map_err(|_| invalid())
}

fn scalar_i64(
    value: &TerminalScalarValue,
    expected: ScalarType,
    invalid: impl Fn() -> TerminalEffectRejection,
) -> Result<i64, TerminalEffectRejection> {
    match value {
        TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Signed(v),
        } if ScalarType::Integer(*scalar_type) == expected && scalar_type.admits(*int_value) => {
            i64::try_from(*v).map_err(|_| invalid())
        }
        TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(v),
        } if ScalarType::Integer(*scalar_type) == expected && scalar_type.admits(*int_value) => {
            i64::try_from(*v).map_err(|_| invalid())
        }
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(invalid()),
    }
}

fn result_scalar(
    signature: &TerminalImportSignature,
    value: i128,
    unsigned: bool,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    if signature.result.is_unit() {
        return Ok(TerminalEffectResult::Unit);
    }
    let Some(ScalarType::Integer(carrier)) = signature.result.scalar() else {
        return Err(rejection("confined POSIX result lost its integer carrier"));
    };
    let integer = if unsigned {
        IntegerValue::Unsigned(
            u128::try_from(value)
                .map_err(|_| rejection("confined POSIX unsigned result overflowed"))?,
        )
    } else {
        IntegerValue::Signed(value)
    };
    if !carrier.admits(integer) {
        return Err(rejection(
            "confined POSIX status exceeds its result carrier",
        ));
    }
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type: carrier,
        value: integer,
    }))
}

impl ConfinedPosixLibcImport {
    pub(in super::super) fn admit(
        context: &FilesystemContext,
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let route = if context.private().is_some() {
            Route::Private
        } else if context.is_mapped() {
            Route::Mapped
        } else {
            return Ok(None);
        };
        let Some(contract) = contracts::select(locator, route) else {
            return Ok(None);
        };
        if matches!(
            locator.target(),
            TargetProfile::MacosArm64 | TargetProfile::MacosX64
        ) {
            if let Some(private) = context.private() {
                private.borrow_mut().select_darwin();
            } else {
                #[cfg(target_os = "macos")]
                if context.darwin_mapped().is_none() {
                    return Ok(None);
                }
                #[cfg(not(target_os = "macos"))]
                return Ok(None);
            }
        }
        let expected_signature = contract.result.map(|result| (contract.parameters, result));
        use Formal::{ByteView, IntegerReference};
        let signature = TerminalImportSignature::from(declaration);
        let mut captured = Vec::new();
        let mut errno_referent = None;

        match expected_signature {
            None => {
                // `PosixErrno::slot() -> @i32`
                let referent = match &declaration.result {
                    BoundaryMachineResult::Structural(result) => match program
                        .structural_type(result.structural_type)
                        .map(|row| &row.shape)
                    {
                        Some(terminal_psi::StructuralTypeShape::Reference {
                            referent,
                            access: StructuralAccess::SharedBorrow,
                        }) if matches!(
                            program.structural_type(*referent).map(|row| &row.shape),
                            Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
                                ScalarType::Integer(scalar)
                            )) if *scalar == i32_type()
                        ) =>
                        {
                            Some(*referent)
                        }
                        _ => None,
                    },
                    BoundaryMachineResult::Unit | BoundaryMachineResult::Scalar(_) => None,
                };
                if !declaration.parameter_order.is_empty()
                    || !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || referent.is_none()
                {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "confined POSIX errno import differs from its complete OS contract",
                    ));
                }
                errno_referent = referent;
            }
            Some((parameters, result)) => {
                if !matches_signature(program, declaration, parameters, result, layouts) {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "confined POSIX filesystem import differs from its complete OS contract",
                    ));
                }
                for (index, formal) in contract.structural() {
                    let layout = match formal {
                        ByteView(_) => continue,
                        IntegerReference(..) => None,
                        Formal::Signed(_)
                        | Formal::Unsigned(_)
                        | Formal::UnsignedArray(..)
                        | Formal::UnsignedWindow { .. }
                        | Formal::IntegerRecord { .. }
                        | Formal::SignedRecordArray { .. } => {
                            let parameter = &signature.structural_parameters[index];
                            Some(layouts.iter().find(|layout| layout.structural_type == parameter.structural_type).ok_or_else(|| {
                                TerminalRuntimeError::missing(
                                    "runtime-filesystem",
                                    "confined POSIX filesystem buffer lost its produced layout",
                                )
                            })?.clone())
                        }
                    };
                    captured.push((index, layout));
                }
            }
        }

        let authority = context.admit_services(program, declaration);
        let captured_arguments = captured.iter().map(|(index, _)| *index).collect();
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            op: contract.operation,
            output_buffers: contract.output_buffers(),
            errno_referent,
            captured,
            captured_arguments,
            context: context.clone(),
            authority,
        }))
    }

    fn path(
        &self,
        buffers: &[TerminalBoundaryStorageBuffer],
        slot: usize,
    ) -> Result<CString, TerminalEffectRejection> {
        let (argument, layout) = self.captured.get(slot).ok_or_else(invalid)?;
        let buffer = buffers.get(slot).ok_or_else(invalid)?;
        read_path(
            std::slice::from_ref(buffer),
            *argument,
            layout.as_ref().ok_or_else(invalid)?,
            invalid,
        )
    }

    fn scalar(
        &self,
        call: &CallOperands<'_>,
        index: usize,
    ) -> Result<i64, TerminalEffectRejection> {
        scalar_i64(
            call.arguments.get(index).ok_or_else(invalid)?,
            *self
                .signature
                .scalar_parameters
                .get(index)
                .ok_or_else(invalid)?,
            invalid,
        )
    }
}

import_signature_via_clone!(ConfinedPosixLibcImport, contained: |_adapter| true);

impl TerminalEffectHandler for ConfinedPosixLibcImport {
    fn accepts_reference_results(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        boundary == self.boundary && matches!(self.op, Operation::Errno)
    }

    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary {
                &self.captured_arguments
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
        let (bytes, buffers) = memory.into_buffers()?;
        self.authority.map_err(rejection)?;
        let call = call_operands(effect, invalid)?;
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
            || bytes.len() != self.output_buffers
            || buffers.len() != self.captured.len()
        {
            return Err(invalid());
        }
        let errno_cell = self
            .context
            .posix_errno()
            .ok_or_else(|| rejection("confined POSIX adapter lost its errno slot"))?;

        match self.op {
            Operation::Errno => {
                let referent = self.errno_referent.ok_or_else(invalid)?;
                let scalar_type = i32_type();
                let current = TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Signed(i128::from(errno_cell.get())),
                };
                Ok(TerminalEffectResult::Reference(TerminalReferenceResult {
                    referent: TerminalReferencePayload::Resident {
                        aggregate: TerminalAggregateValue::from_scalars(
                            referent,
                            None,
                            vec![(Vec::new(), current)],
                        ),
                        scalars: vec![TerminalReferenceScalarBacking {
                            path: Vec::new(),
                            backing: terminal_interpreter::TerminalScalarBackingHandle::external(
                                ErrnoBacking {
                                    errno: Rc::clone(errno_cell),
                                    scalar_type,
                                },
                            ),
                        }],
                    },
                    references: Vec::new(),
                }))
            }
            Operation::Realpath { darwin } => {
                let input = self.path(buffers, 0)?;
                let (out_arg, ref out_layout) = self.captured[1];
                let out_layout = out_layout.as_ref().ok_or_else(invalid)?;
                let mut out_storage = CapturedStorage::capture(
                    out_arg,
                    &buffers[1..=1],
                    StructuralAccess::MutableBorrow,
                    Some(out_layout),
                    usize::try_from(out_layout.byte_size).map_err(|_| invalid())?,
                    StorageTransfer::ReplacePrefix,
                )?;
                let resolved = if let Some(private) = self.context.private() {
                    private
                        .borrow()
                        .realpath(input.to_bytes())
                        .map_err(|errno| {
                            if darwin {
                                PrivateLinuxFilesystem::darwin_errno(errno)
                            } else {
                                errno as i32
                            }
                        })
                } else {
                    #[cfg(target_os = "linux")]
                    {
                        self.context
                            .linux
                            .borrow()
                            .mapped_realpath(&input)
                            .map_err(|errno| errno as i32)
                    }
                    #[cfg(target_os = "macos")]
                    {
                        let mapped = self.context.darwin_mapped().ok_or_else(invalid)?;
                        let result = mapped.borrow().realpath(&input);
                        result.map_err(|error| {
                            native_provider_runtime::DarwinFilesystem::errno_code(&error)
                        })
                    }
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    return Err(invalid());
                };
                match resolved {
                    Ok(resolved) => {
                        if resolved.len() + 1 > out_storage.bytes.len() {
                            let code = if darwin { 63 } else { 36 }; // ENAMETOOLONG
                            errno_cell.set(code);
                            return result_scalar(&self.signature, 0, true);
                        }
                        out_storage.bytes[..resolved.len()].copy_from_slice(&resolved);
                        out_storage.bytes[resolved.len()] = 0;
                        out_storage.stage(&mut buffers[1..=1], resolved.len() + 1)?;
                        result_scalar(&self.signature, 1, true)
                    }
                    Err(errno) => {
                        errno_cell.set(errno);
                        result_scalar(&self.signature, 0, true)
                    }
                }
            }

            Operation::File(operation) => {
                let invocation = Invocation {
                    call,
                    bytes,
                    buffers,
                };
                #[cfg(target_os = "macos")]
                if self.context.darwin_mapped().is_some() {
                    return self.execute_mapped(operation, invocation);
                }
                self.execute_private(operation, invocation)
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_i64_rejects_out_of_range_values_for_narrow_carriers() {
        let invalid = || rejection("invalid scalar");
        let i32_carrier = i32_type();
        let u16_carrier = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();

        let valid_i32 = TerminalScalarValue::Integer {
            scalar_type: i32_carrier,
            value: IntegerValue::Signed(-42),
        };
        assert_eq!(
            scalar_i64(&valid_i32, ScalarType::Integer(i32_carrier), invalid).unwrap(),
            -42
        );

        let overflowing_i32 = TerminalScalarValue::Integer {
            scalar_type: i32_carrier,
            value: IntegerValue::Signed(i128::from(i32::MAX) + 1),
        };
        assert!(scalar_i64(&overflowing_i32, ScalarType::Integer(i32_carrier), invalid).is_err());

        let overflowing_u16 = TerminalScalarValue::Integer {
            scalar_type: u16_carrier,
            value: IntegerValue::Unsigned(u128::from(u16::MAX) + 1),
        };
        assert!(scalar_i64(&overflowing_u16, ScalarType::Integer(u16_carrier), invalid).is_err());
    }
}
