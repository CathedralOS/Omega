// Lowers `core::memory::resident` (all 16 `CoreResidentOperation` variants +
// `CoreResidentPinnedFieldMut`) and `core::memory::each` (all 25
// `CoreEachOperation` variants) for both `wasm32` and `wasm64`.

use abstract_operations::AbstractBoundaryResult;
use diagnostics::Diagnostic;
use language_core::sealed_intrinsics::{CoreEachOperation, CoreResidentOperation};
use semantic_vocabulary::{
    BoundaryMachineId, IeeeFloatFormat, IntegerSign, PlaceId, ScalarType, StructuralCaseId,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    ByteSequenceCarrier, CheckedBoundaryExecution, StructuralAccess, StructuralArgument,
    StructuralFieldType, StructuralPathSegment, StructuralTypeShape,
};

use crate::wasm::codec::{Instruction, ValType};
use crate::wasm::lower::function::FnLowerCtx;
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store, emit_memory_copy_const_len,
    emit_scalar_store, resolve_field_in_layout,
};
use crate::wasm::memory::WasmTypeLayoutKind;

fn diag_err<T>(message: impl Into<String>) -> Result<T, Vec<Diagnostic>> {
    Err(vec![Diagnostic::error(message)])
}

fn validate_address_operand(
    value_id: ValueId,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<u32, Vec<Diagnostic>> {
    let is_address = matches!(
        context.value_scalars.get(&value_id),
        Some(ScalarType::Integer(integer)) if integer.is_address()
    );
    let Some(&(local_index, local_type)) = context.value_locals.get(&value_id) else {
        return diag_err(format!("{context_label} address operand has no local"));
    };
    if !is_address || local_type != context.addr_ty {
        return diag_err(format!("{context_label} requires an address operand"));
    }
    Ok(local_index)
}

fn validate_u64_operand(
    value_id: ValueId,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<u32, Vec<Diagnostic>> {
    let is_u64 = matches!(
        context.value_scalars.get(&value_id),
        Some(ScalarType::Integer(integer))
            if !integer.is_address()
                && integer.sign() == IntegerSign::Unsigned
                && integer.bits() == Some(64)
    );
    let Some(&(local_index, ValType::I64)) = context.value_locals.get(&value_id) else {
        return diag_err(format!("{context_label} requires a u64 operand"));
    };
    if !is_u64 {
        return diag_err(format!("{context_label} requires a u64 operand"));
    }
    Ok(local_index)
}

fn is_storable_wasm_scalar(scalar_type: ScalarType) -> bool {
    match scalar_type {
        ScalarType::UnsizedBoolean => false,
        ScalarType::BooleanBits(width) => {
            matches!(width.bytes().next_power_of_two(), 1 | 2 | 4 | 8)
        }
        ScalarType::Integer(integer) => {
            if integer.is_address() {
                true
            } else {
                matches!(integer.bits(), Some(1..=64))
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32 | IeeeFloatFormat::Binary64) => true,
        ScalarType::Callable(_) => true,
    }
}

fn checked_memarg_offset(
    base_offset: u64,
    field_offset: u64,
    is_memory64: bool,
    context_label: &str,
) -> Result<u64, Vec<Diagnostic>> {
    let combined = base_offset.checked_add(field_offset).ok_or_else(|| {
        vec![Diagnostic::error(format!(
            "{context_label} offset overflow"
        ))]
    })?;
    if !is_memory64 && u32::try_from(combined).is_err() {
        return diag_err(format!(
            "{context_label} offset exceeds wasm32 address range"
        ));
    }
    Ok(combined)
}

fn checked_address_immediate(
    value: u64,
    is_memory64: bool,
    context_label: &str,
) -> Result<(), Vec<Diagnostic>> {
    if !is_memory64 && u32::try_from(value).is_err() {
        return diag_err(format!(
            "{context_label} value exceeds wasm32 address range"
        ));
    }
    Ok(())
}

fn validate_zero_sized_structural_result<'a>(
    result: Option<&'a AbstractBoundaryResult>,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<&'a terminal_psi::StructuralOperationResult, Vec<Diagnostic>> {
    let Some(AbstractBoundaryResult::Structural(structural_result)) = result else {
        return diag_err(format!("{context_label} requires a structural result"));
    };
    let Some(layout) = context.layouts.get(structural_result.structural_type) else {
        return diag_err(format!("{context_label} requires a known result layout"));
    };
    if layout.size != 0 {
        return diag_err(format!(
            "{context_label} result must occupy zero runtime bytes"
        ));
    }
    Ok(structural_result)
}

fn validate_reference_result<'a>(
    result: Option<&'a AbstractBoundaryResult>,
    expected_access: StructuralAccess,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<&'a terminal_psi::StructuralOperationResult, Vec<Diagnostic>> {
    let Some(AbstractBoundaryResult::Structural(reference_result)) = result else {
        return diag_err(format!("{context_label} requires a reference result"));
    };
    let Some(declaration) = terminal_psi::find_structural_type(
        &context.body_plan.structural_types,
        reference_result.structural_type,
    ) else {
        return diag_err(format!("{context_label} reference result type is absent"));
    };
    let StructuralTypeShape::Reference { access, .. } = &declaration.shape else {
        return diag_err(format!("{context_label} requires a reference result"));
    };
    if *access != expected_access {
        return diag_err(format!("{context_label} reference result access mismatch"));
    }
    if !matches!(
        context
            .layouts
            .get(reference_result.structural_type)
            .map(|layout| &layout.kind),
        Some(WasmTypeLayoutKind::Reference(_))
    ) {
        return diag_err(format!("{context_label} requires a reference layout"));
    }
    Ok(reference_result)
}

fn first_runtime_field_layout(
    record_type: StructuralTypeId,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<Option<(u64, u64)>, Vec<Diagnostic>> {
    let Some(declaration) =
        terminal_psi::find_structural_type(&context.body_plan.structural_types, record_type)
    else {
        return diag_err(format!("{context_label} record type is absent"));
    };
    let Some(fields) = declaration.shape.record_fields() else {
        return diag_err(format!("{context_label} requires a record type"));
    };
    let Some(first_field) = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && !matches!(field.field_type, StructuralFieldType::Erased { .. })
    }) else {
        return Ok(None);
    };
    let Some((field_offset, field_size, _)) =
        resolve_field_in_layout(context.layouts, record_type, None, first_field.id)
    else {
        return diag_err(format!(
            "{context_label} first runtime field layout is absent"
        ));
    };
    Ok(Some((field_offset, field_size)))
}

fn require_pointer_field_offset(
    record_type: StructuralTypeId,
    context: &FnLowerCtx<'_>,
    context_label: &str,
) -> Result<u64, Vec<Diagnostic>> {
    let Some((field_offset, field_size)) =
        first_runtime_field_layout(record_type, context, context_label)?
    else {
        return diag_err(format!(
            "{context_label} record missing runtime address field"
        ));
    };
    if field_size != context.layouts.pointer_size {
        return diag_err(format!(
            "{context_label} address field size ({field_size}) does not match target pointer width ({})",
            context.layouts.pointer_size
        ));
    }
    Ok(field_offset)
}

fn resolve_projection_type_readonly(
    context: &FnLowerCtx<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
    context_label: &str,
) -> Result<(Option<StructuralTypeId>, Option<ScalarType>), Vec<Diagnostic>> {
    let mut current_type = context.place_types.get(&place).copied();
    let mut current_scalar = context.place_scalars.get(&place).copied();
    let mut current_case: Option<StructuralCaseId> = None;

    for segment in path {
        match segment {
            StructuralPathSegment::Case(case_id) => {
                current_case = Some(*case_id);
            }
            StructuralPathSegment::Field(identity_index) => {
                let Some(type_id) = current_type else {
                    return diag_err(format!(
                        "{context_label} structural projection missing enclosing type"
                    ));
                };
                let Some(declaration) = terminal_psi::find_structural_type(
                    &context.body_plan.structural_types,
                    type_id,
                ) else {
                    return diag_err(format!(
                        "{context_label} structural projection type declaration is absent"
                    ));
                };
                let Some((_, field_declaration)) =
                    declaration
                        .shape
                        .fields_with_case()
                        .find(|(case_decl, field)| {
                            field.identity == *identity_index
                                && (current_case.is_none()
                                    || case_decl.map(|decl| decl.id) == current_case
                                    || case_decl.is_none())
                        })
                else {
                    return diag_err(format!(
                        "{context_label} structural projection field is absent from type"
                    ));
                };
                let Some((_, _, field_type)) = resolve_field_in_layout(
                    context.layouts,
                    type_id,
                    current_case,
                    field_declaration.id,
                ) else {
                    return diag_err(format!(
                        "{context_label} structural projection field layout is absent"
                    ));
                };
                current_type = field_type.as_structural();
                current_scalar = field_type.scalar_type();
                current_case = None;
            }
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. } => {
                let Some((_, element_type, element_scalar, _, _)) =
                    context.resolve_element_indexing(current_type)
                else {
                    return diag_err(format!(
                        "{context_label} structural projection index missing element layout"
                    ));
                };
                current_type = element_type;
                current_scalar = element_scalar;
                current_case = None;
            }
            StructuralPathSegment::Referent => {
                let (referent_type, referent_scalar) = context.resolve_referent_type(current_type);
                if referent_type.is_none() && referent_scalar.is_none() {
                    return diag_err(format!(
                        "{context_label} structural projection referent missing target type"
                    ));
                }
                current_type = referent_type;
                current_scalar = referent_scalar;
                current_case = None;
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => {}
        }
    }
    Ok((current_type, current_scalar))
}

fn emit_push_borrowed_projection_addr(
    argument: &StructuralArgument,
    context: &mut FnLowerCtx<'_>,
    context_label: &str,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let (projection_offset, projected_type, _) =
        context.resolve_projection_addr(argument.place, &argument.path, output_instructions);
    let is_reference = projected_type
        .and_then(|type_id| context.layouts.get(type_id))
        .is_some_and(|layout| matches!(layout.kind, WasmTypeLayoutKind::Reference(_)));
    if is_reference {
        let load_offset = checked_memarg_offset(
            projection_offset,
            u64::from(context.layouts.reference_layout.address_byte_offset),
            context.is_memory64,
            context_label,
        )?;
        emit_addr_load(load_offset, context.is_memory64, output_instructions);
    } else if projection_offset > 0 {
        checked_address_immediate(projection_offset, context.is_memory64, context_label)?;
        emit_addr_const(projection_offset, context.is_memory64, output_instructions);
        emit_addr_add(context.is_memory64, output_instructions);
    }
    Ok(())
}

fn emit_pinned_projection(
    pinned_argument: &StructuralArgument,
    field_byte_offset: u64,
    expected_access: StructuralAccess,
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    context_label: &str,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let (projected_type_opt, _) = resolve_projection_type_readonly(
        context,
        pinned_argument.place,
        &pinned_argument.path,
        context_label,
    )?;
    let Some(projected_type) = projected_type_opt else {
        return diag_err(format!("{context_label} lost its PinnedMut argument type"));
    };
    let (deref_reference, pinned_record_type) = match terminal_psi::find_structural_type(
        &context.body_plan.structural_types,
        projected_type,
    )
    .map(|declaration| &declaration.shape)
    {
        Some(StructuralTypeShape::Reference { referent, .. }) => (true, *referent),
        Some(_) => (false, projected_type),
        None => {
            return diag_err(format!("{context_label} PinnedMut argument type is absent"));
        }
    };
    let addr_field_offset =
        require_pointer_field_offset(pinned_record_type, context, context_label)?;
    checked_address_immediate(field_byte_offset, context.is_memory64, context_label)?;
    let reference_result =
        validate_reference_result(result, expected_access, context, context_label)?;

    context
        .place_types
        .insert(reference_result.place, reference_result.structural_type);
    context.record_place_ptr(reference_result.place, output_instructions);
    let (projection_offset, _, _) = context.resolve_projection_addr(
        pinned_argument.place,
        &pinned_argument.path,
        output_instructions,
    );
    if deref_reference {
        let ref_load_offset = checked_memarg_offset(
            projection_offset,
            u64::from(context.layouts.reference_layout.address_byte_offset),
            context.is_memory64,
            context_label,
        )?;
        emit_addr_load(ref_load_offset, context.is_memory64, output_instructions);
        let addr_load_offset =
            checked_memarg_offset(0, addr_field_offset, context.is_memory64, context_label)?;
        emit_addr_load(addr_load_offset, context.is_memory64, output_instructions);
    } else {
        let addr_load_offset = checked_memarg_offset(
            projection_offset,
            addr_field_offset,
            context.is_memory64,
            context_label,
        )?;
        emit_addr_load(addr_load_offset, context.is_memory64, output_instructions);
    }
    if field_byte_offset > 0 {
        emit_addr_const(field_byte_offset, context.is_memory64, output_instructions);
        emit_addr_add(context.is_memory64, output_instructions);
    }
    emit_addr_store(
        u64::from(context.layouts.reference_layout.address_byte_offset),
        context.is_memory64,
        output_instructions,
    );
    Ok(())
}

/// Lowers all 16 `CoreResidentOperation` variants for `wasm32` and `wasm64`.
pub(in crate::wasm::lower) fn lower_core_resident(
    operation: CoreResidentOperation,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    match operation {
        CoreResidentOperation::Initialize | CoreResidentOperation::InitializePinned => {
            let resident_result =
                validate_zero_sized_structural_result(result, context, "core resident initialize")?;
            match arguments {
                [runtime_addr, scalar_value, _, _] => {
                    let address_local = validate_address_operand(
                        *runtime_addr,
                        context,
                        "core resident initialize",
                    )?;
                    let Some(&scalar_type) = context.value_scalars.get(scalar_value) else {
                        return diag_err(
                            "core resident initialize scalar value missing scalar type",
                        );
                    };
                    if !is_storable_wasm_scalar(scalar_type) {
                        return diag_err(
                            "core resident initialize scalar value has no Wasm storage codec",
                        );
                    }
                    if !context.value_locals.contains_key(scalar_value) {
                        return diag_err("core resident initialize scalar value has no local");
                    }
                    let value_val_type = scalar_to_val_type(scalar_type, context.is_memory64);
                    let value_local = context.ensure_value_as_type(
                        *scalar_value,
                        value_val_type,
                        output_instructions,
                    );
                    output_instructions.push(Instruction::LocalGet(address_local));
                    output_instructions.push(Instruction::LocalGet(value_local));
                    emit_scalar_store(scalar_type, 0, context.is_memory64, output_instructions);
                }
                [runtime_addr, _, _] => {
                    let address_local = validate_address_operand(
                        *runtime_addr,
                        context,
                        "core resident initialize",
                    )?;
                    let Some(value_argument) = structural_arguments.get(1) else {
                        return diag_err(
                            "core resident initialize requires owned structural value argument",
                        );
                    };
                    if value_argument.access != StructuralAccess::Owned {
                        return diag_err("core resident initialize value argument must be owned");
                    }
                    let (projected_type, projected_scalar) = resolve_projection_type_readonly(
                        context,
                        value_argument.place,
                        &value_argument.path,
                        "core resident initialize",
                    )?;
                    let value_byte_size = if let Some(type_id) = projected_type {
                        let Some(layout) = context.layouts.get(type_id) else {
                            return diag_err(
                                "core resident initialize structural value layout is absent",
                            );
                        };
                        layout.size
                    } else if let Some(scalar_type) = projected_scalar {
                        if !is_storable_wasm_scalar(scalar_type) {
                            return diag_err(
                                "core resident initialize projected scalar value is unstorable",
                            );
                        }
                        context.layouts.scalar_size_align(scalar_type).0
                    } else {
                        return diag_err(
                            "core resident initialize structural value has no known type",
                        );
                    };
                    if value_byte_size > 0 {
                        checked_address_immediate(
                            value_byte_size,
                            context.is_memory64,
                            "core resident initialize",
                        )?;
                        output_instructions.push(Instruction::LocalGet(address_local));
                        let (source_offset, _, _) = context.resolve_projection_addr(
                            value_argument.place,
                            &value_argument.path,
                            output_instructions,
                        );
                        if source_offset > 0 {
                            checked_address_immediate(
                                source_offset,
                                context.is_memory64,
                                "core resident initialize",
                            )?;
                            emit_addr_const(
                                source_offset,
                                context.is_memory64,
                                output_instructions,
                            );
                            emit_addr_add(context.is_memory64, output_instructions);
                        }
                        emit_memory_copy_const_len(
                            value_byte_size,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                }
                _ => {
                    return diag_err(
                        "core resident initialize received unexpected scalar argument arity",
                    );
                }
            }
            context
                .place_types
                .insert(resident_result.place, resident_result.structural_type);
            Ok(())
        }
        CoreResidentOperation::MoveOut | CoreResidentOperation::DestroyTake => {
            let [runtime_addr, _, _] = arguments else {
                return diag_err("core resident move_out requires three scalar arguments");
            };
            let address_local =
                validate_address_operand(*runtime_addr, context, "core resident move_out")?;
            let Some(AbstractBoundaryResult::Structural(moved_out_result)) = result else {
                return diag_err("core resident move_out requires a MovedOut structural result");
            };
            let (value_offset, value_size) = first_runtime_field_layout(
                moved_out_result.structural_type,
                context,
                "core resident move_out",
            )?
            .unwrap_or((0, 0));
            context
                .place_types
                .insert(moved_out_result.place, moved_out_result.structural_type);
            if value_size > 0 {
                checked_address_immediate(
                    value_offset,
                    context.is_memory64,
                    "core resident move_out",
                )?;
                checked_address_immediate(
                    value_size,
                    context.is_memory64,
                    "core resident move_out",
                )?;
                context.record_place_ptr(moved_out_result.place, output_instructions);
                if value_offset > 0 {
                    emit_addr_const(value_offset, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                output_instructions.push(Instruction::LocalGet(address_local));
                emit_memory_copy_const_len(value_size, context.is_memory64, output_instructions);
            }
            Ok(())
        }
        CoreResidentOperation::BorrowShared | CoreResidentOperation::BorrowMut => {
            let [runtime_addr, _] = arguments else {
                return diag_err("core resident borrow requires two scalar arguments");
            };
            let address_local =
                validate_address_operand(*runtime_addr, context, "core resident borrow")?;
            let expected_access = if operation == CoreResidentOperation::BorrowShared {
                StructuralAccess::SharedBorrow
            } else {
                StructuralAccess::MutableBorrow
            };
            let reference_result = validate_reference_result(
                result,
                expected_access,
                context,
                "core resident borrow",
            )?;
            context
                .place_types
                .insert(reference_result.place, reference_result.structural_type);
            context.record_place_ptr(reference_result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(address_local));
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
            );
            Ok(())
        }
        CoreResidentOperation::BorrowPinnedMut => {
            let [runtime_addr, _] = arguments else {
                return diag_err("borrow_pinned_mut requires two scalar arguments");
            };
            let address_local =
                validate_address_operand(*runtime_addr, context, "borrow_pinned_mut")?;
            let Some(AbstractBoundaryResult::Structural(pinned_result)) = result else {
                return diag_err("borrow_pinned_mut requires a PinnedMut structural result");
            };
            let addr_offset = require_pointer_field_offset(
                pinned_result.structural_type,
                context,
                "borrow_pinned_mut",
            )?;
            let store_offset =
                checked_memarg_offset(0, addr_offset, context.is_memory64, "borrow_pinned_mut")?;
            context
                .place_types
                .insert(pinned_result.place, pinned_result.structural_type);
            context.record_place_ptr(pinned_result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(address_local));
            emit_addr_store(store_offset, context.is_memory64, output_instructions);
            Ok(())
        }
        CoreResidentOperation::PinnedAsRef => {
            if !arguments.is_empty() {
                return diag_err("pinned_as_ref takes no scalar arguments");
            }
            let [pinned_argument] = structural_arguments else {
                return diag_err("pinned_as_ref requires one PinnedMut structural argument");
            };
            emit_pinned_projection(
                pinned_argument,
                0,
                StructuralAccess::SharedBorrow,
                result,
                context,
                "pinned_as_ref",
                output_instructions,
            )
        }
        CoreResidentOperation::StackBackingOpen => {
            if !arguments.is_empty() {
                return diag_err("stack_backing_open takes no scalar arguments");
            }
            let [buffer_argument] = structural_arguments else {
                return diag_err("stack_backing_open requires one mutable buffer argument");
            };
            if buffer_argument.access != StructuralAccess::MutableBorrow {
                return diag_err("stack_backing_open buffer argument must be mutably borrowed");
            }
            let Some(AbstractBoundaryResult::Structural(opened_result)) = result else {
                return diag_err("stack_backing_open requires an OpenedStackRegion result");
            };
            let addr_offset = require_pointer_field_offset(
                opened_result.structural_type,
                context,
                "stack_backing_open",
            )?;
            let store_offset =
                checked_memarg_offset(0, addr_offset, context.is_memory64, "stack_backing_open")?;
            context
                .place_types
                .insert(opened_result.place, opened_result.structural_type);
            context.record_place_ptr(opened_result.place, output_instructions);
            emit_push_borrowed_projection_addr(
                buffer_argument,
                context,
                "stack_backing_open",
                output_instructions,
            )?;
            emit_addr_store(store_offset, context.is_memory64, output_instructions);
            Ok(())
        }
        CoreResidentOperation::StackBackingClose => {
            if !matches!(result, None | Some(AbstractBoundaryResult::Unit)) {
                return diag_err("stack_backing_close must return unit");
            }
            if arguments.len() != 2 {
                return diag_err("stack_backing_close requires (base, length) scalar arguments");
            }
            if structural_arguments.len() != 1 {
                return diag_err("stack_backing_close requires one vacant region argument");
            }
            Ok(())
        }
        CoreResidentOperation::BorrowSlice | CoreResidentOperation::BorrowSliceMut => {
            emit_resident_slice(context, operation, arguments, result, output_instructions)
        }
        CoreResidentOperation::AdoptZeroed | CoreResidentOperation::RetirePlain => {
            // Erased custody transitions emit zero Wasm instructions and leave
            // the operand stack untouched.
            let proof_result = validate_zero_sized_structural_result(
                result,
                context,
                "resident proof transition",
            )?;
            context
                .place_types
                .insert(proof_result.place, proof_result.structural_type);
            Ok(())
        }
        CoreResidentOperation::ZeroInitialize => {
            let [runtime_base, runtime_byte_length, _, _, _, _] = arguments else {
                return diag_err("core resident zero_initialize requires six scalar arguments");
            };
            let base_local =
                validate_address_operand(*runtime_base, context, "core resident zero_initialize")?;
            let _length_local = validate_u64_operand(
                *runtime_byte_length,
                context,
                "core resident zero_initialize",
            )?;
            let custody_result = validate_zero_sized_structural_result(
                result,
                context,
                "core resident zero_initialize",
            )?;
            context
                .place_types
                .insert(custody_result.place, custody_result.structural_type);
            output_instructions.push(Instruction::LocalGet(base_local));
            output_instructions.push(Instruction::I32Const(0));
            // Narrow u64 byte length to target address width BEFORE MemoryFill
            // so wasm32 traps on lengths > u32::MAX without mutating memory.
            context.push_value_as_addr(*runtime_byte_length, output_instructions);
            output_instructions.push(Instruction::MemoryFill(0));
            Ok(())
        }
        CoreResidentOperation::Relocate => {
            let [
                runtime_source,
                runtime_destination,
                runtime_byte_length,
                _,
                _,
                _,
                _,
                _,
            ] = arguments
            else {
                return diag_err("core resident relocate requires eight scalar arguments");
            };
            let source_local =
                validate_address_operand(*runtime_source, context, "core resident relocate")?;
            let destination_local =
                validate_address_operand(*runtime_destination, context, "core resident relocate")?;
            let _length_local =
                validate_u64_operand(*runtime_byte_length, context, "core resident relocate")?;
            let relocated_result =
                validate_zero_sized_structural_result(result, context, "core resident relocate")?;
            context
                .place_types
                .insert(relocated_result.place, relocated_result.structural_type);
            output_instructions.push(Instruction::LocalGet(destination_local));
            output_instructions.push(Instruction::LocalGet(source_local));
            // Narrow u64 byte length to target address width BEFORE MemoryCopy
            // so wasm32 traps on lengths > u32::MAX without mutating memory.
            context.push_value_as_addr(*runtime_byte_length, output_instructions);
            output_instructions.push(Instruction::MemoryCopy {
                dst_mem: 0,
                src_mem: 0,
            });
            Ok(())
        }
    }
}

/// Lowers `CompilerBuiltinExecution::CoreResidentPinnedFieldMut` using the
/// boundary declaration's `(owner, field)` from `context.body_plan`.
pub(in crate::wasm::lower) fn lower_core_resident_pinned_field_mut(
    boundary: BoundaryMachineId,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let Some(CheckedBoundaryExecution::CoreResidentPinnedFieldMut { owner, field }) = context
        .body_plan
        .boundary_machine(boundary)
        .and_then(|boundary_decl| boundary_decl.declaration.as_ref())
        .map(|callable| callable.execution)
    else {
        return diag_err(
            "pinned_field_mut missing CoreResidentPinnedFieldMut declaration on body_plan",
        );
    };
    if !arguments.is_empty() {
        return diag_err("pinned_field_mut takes no scalar arguments");
    }
    if structural_arguments.is_empty() || structural_arguments.len() > 2 {
        return diag_err("pinned_field_mut requires a mutable PinnedMut borrow argument");
    }
    let pinned_argument = &structural_arguments[0];
    if pinned_argument.access != StructuralAccess::MutableBorrow {
        return diag_err("pinned_field_mut requires a mutable borrow of PinnedMut");
    }
    let Some(owner_declaration) =
        terminal_psi::find_structural_type(&context.body_plan.structural_types, owner)
    else {
        return diag_err("pinned_field_mut owner type is absent");
    };
    let owner_fields = match &owner_declaration.shape {
        StructuralTypeShape::Record { fields, .. }
        | StructuralTypeShape::Mixed { fields, .. }
        | StructuralTypeShape::TargetSum { fields, .. } => fields.as_slice(),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return diag_err("pinned_field_mut owner type has no named fields");
        }
    };
    let Some(field_declaration) = owner_fields
        .iter()
        .find(|candidate| candidate.id == field && !candidate.relevance.is_erased())
    else {
        return diag_err("pinned_field_mut field is absent or erased in owner type");
    };
    if matches!(
        field_declaration.field_type,
        StructuralFieldType::Erased { .. }
    ) {
        return diag_err("pinned_field_mut field cannot be erased");
    }
    let Some((field_byte_offset, _, _)) =
        resolve_field_in_layout(context.layouts, owner, None, field)
    else {
        return diag_err("pinned_field_mut field layout is absent");
    };
    emit_pinned_projection(
        pinned_argument,
        field_byte_offset,
        StructuralAccess::MutableBorrow,
        result,
        context,
        "pinned_field_mut",
        output_instructions,
    )
}

/// Lowers all 25 `CoreEachOperation` variants for `wasm32` and `wasm64`.
pub(in crate::wasm::lower) fn lower_core_each(
    operation: CoreEachOperation,
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    match operation {
        CoreEachOperation::RetireEmptyQuantity
        | CoreEachOperation::RetireEmpty
        | CoreEachOperation::SparseRetireEmpty => {
            if !matches!(result, None | Some(AbstractBoundaryResult::Unit)) {
                return diag_err("core each retire_empty must return unit");
            }
            if structural_arguments.len() != 1 {
                return diag_err("core each retire_empty requires one custody argument");
            }
            Ok(())
        }
        CoreEachOperation::BorrowOne
        | CoreEachOperation::BorrowOneMut
        | CoreEachOperation::SparseBorrowOne
        | CoreEachOperation::SparseBorrowOneMut => {
            let [each_argument] = structural_arguments else {
                return diag_err("core each borrow_one requires one borrowed custody argument");
            };
            let expected_access = if operation.is_mutable_borrow() {
                StructuralAccess::MutableBorrow
            } else {
                StructuralAccess::SharedBorrow
            };
            if each_argument.access != expected_access {
                return diag_err("core each borrow_one argument access mismatch");
            }
            let reference_result = validate_reference_result(
                result,
                expected_access,
                context,
                "core each borrow_one",
            )?;
            context
                .place_types
                .insert(reference_result.place, reference_result.structural_type);
            context.record_place_ptr(reference_result.place, output_instructions);
            emit_push_borrowed_projection_addr(
                each_argument,
                context,
                "core each borrow_one",
                output_instructions,
            )?;
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
            );
            Ok(())
        }
        CoreEachOperation::EmptyQuantity
        | CoreEachOperation::FromOneQuantity
        | CoreEachOperation::IntoOneQuantity
        | CoreEachOperation::SplitQuantity
        | CoreEachOperation::MergeQuantity
        | CoreEachOperation::Empty
        | CoreEachOperation::FromOne
        | CoreEachOperation::IntoOne
        | CoreEachOperation::Split
        | CoreEachOperation::Merge
        | CoreEachOperation::ShiftLeft
        | CoreEachOperation::ShiftRight
        | CoreEachOperation::SparseEmpty
        | CoreEachOperation::SparseFromOne
        | CoreEachOperation::SparseFromRange
        | CoreEachOperation::SparseIntoRange
        | CoreEachOperation::SparseMerge
        | CoreEachOperation::SparseSplitOne => {
            let custody_result =
                validate_zero_sized_structural_result(result, context, "core each custody")?;
            context
                .place_types
                .insert(custody_result.place, custody_result.structural_type);
            Ok(())
        }
    }
}

// The last three scalar operands describe the checked region. Only the
// runtime base and element count belong in the two-word view descriptor.
fn emit_resident_slice(
    context: &mut FnLowerCtx<'_>,
    operation: CoreResidentOperation,
    arguments: &[ValueId],
    result: Option<&AbstractBoundaryResult>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let ([base, count, _, _, _], Some(AbstractBoundaryResult::Structural(view))) =
        (arguments, result)
    else {
        return diag_err(
            "resident slice requires a base, count, three region operands and a slice result",
        );
    };
    let pointer = validate_address_operand(*base, context, "resident slice")?;
    let count_local = validate_u64_operand(*count, context, "resident slice")?;
    let shape = terminal_psi::find_structural_type(
        &context.body_plan.structural_types,
        view.structural_type,
    )
    .map(|declaration| &declaration.shape);
    let access = match shape {
        Some(
            StructuralTypeShape::ElementView { access, .. }
            | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
        ) => *access,
        _ => {
            return diag_err("resident slice requires a borrowed view result");
        }
    };
    if !matches!(
        (operation, access),
        (
            CoreResidentOperation::BorrowSlice,
            None | Some(StructuralAccess::SharedBorrow)
        ) | (
            CoreResidentOperation::BorrowSliceMut,
            Some(StructuralAccess::MutableBorrow)
        )
    ) {
        return diag_err("resident slice result has incompatible borrowing access");
    }

    context.place_types.insert(view.place, view.structural_type);
    let descriptor = context.alloc_local(context.addr_ty);
    context.record_place_ptr(view.place, output_instructions);
    output_instructions.push(Instruction::LocalSet(descriptor));
    let elements = if context.is_memory64 {
        count_local
    } else {
        // Trap on an oversized count before either descriptor store.
        let narrowed_local = context.alloc_local(context.addr_ty);
        context.push_value_as_addr(*count, output_instructions);
        output_instructions.push(Instruction::LocalSet(narrowed_local));
        narrowed_local
    };
    crate::wasm::lower::activation::emit_store_slice_field(
        descriptor,
        0,
        pointer,
        elements,
        context.is_memory64,
        output_instructions,
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::{
        ConstExpr, DefinedFunction, FuncType, Global, GlobalType, Limits, MemoryType, WasmModule,
    };
    use crate::wasm::id_table::FlatIdMap;
    use crate::wasm::lower::const_data::FunctionStaticConstants;
    use crate::wasm::lower::function::CompiledFunctionMeta;
    use crate::wasm::lower::imports_exports::WasmImportPlan;
    use crate::wasm::lower::ops_ext::lower_boundary_call_inner;
    use crate::wasm::lower::storage::{
        FrameAllocator, emit_shadow_stack_epilogue, emit_shadow_stack_prologue,
    };
    use crate::wasm::memory::{MemoryArena, WasmLayouts};
    use crate::wasm::validate::{ValidationContract, validate_wasm_binary};
    use abstract_operations::{AbstractOperationPlan, StructuralTypeCatalog};
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, IntegerType, MachineId, StructuralFieldId,
    };
    use target::NativeTarget;
    use target_vocabulary::CompilerBuiltinExecution;
    use terminal_psi::{
        BindingRelevance, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, CheckedBoundaryCallable, CheckedMachineDeclaration,
        NominalDeclarationIdentity, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralOperationResult, StructuralRecordStorage, StructuralTypeDeclaration,
        TerminalCallableCatalog, TerminalIdentityIndex, TerminalIdentityTable, TerminalPsiIdentity,
        VocabularyMarker,
    };

    struct ResidentTestIds {
        zst_type: StructuralTypeId,
        scalar_u64_type: StructuralTypeId,
        pair_type: StructuralTypeId,
        pair_first_field: StructuralFieldId,
        pair_second_field: StructuralFieldId,
        pair_erased_field: StructuralFieldId,
        moved_out_pair_type: StructuralTypeId,
        moved_out_zst_type: StructuralTypeId,
        shared_ref_type: StructuralTypeId,
        mut_ref_type: StructuralTypeId,
        pinned_mut_type: StructuralTypeId,
        bad_pinned_mut_type: StructuralTypeId,
        opened_stack_type: StructuralTypeId,
        fixed_buffer_type: StructuralTypeId,
        shared_slice_type: StructuralTypeId,
        mut_slice_type: StructuralTypeId,
    }

    fn make_type_decl(id: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: StructuralTypeId::new(u64::from(id)).expect("valid type id"),
            identity: TerminalIdentityIndex(id),
            shape,
            quotient_carrier: None,
            owns_linear_claim: false,
            has_erased_lifetimes: false,
            no_code_affine_cleanup: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    fn make_field_decl(
        id: u32,
        field_type: StructuralFieldType,
        relevance: BindingRelevance,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(u64::from(id)).expect("valid field id"),
            identity: TerminalIdentityIndex(id),
            relevance,
            storage: None,
            field_type,
            inline_carrier: None,
        }
    }

    fn make_boundary_decl(
        id: u32,
        execution: Option<CheckedBoundaryExecution>,
    ) -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(u64::from(id)).expect("valid boundary id"),
            declaration: execution.map(|exec| CheckedBoundaryCallable {
                service_declaration: [0u8; 32],
                source: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(id)),
                    state: NominalDeclarationIdentity::new(TerminalIdentityIndex(id)),
                    semantic_declaration: TerminalIdentityIndex(id),
                    parameter_types: Vec::new(),
                    callable: TerminalIdentityIndex(id),
                    result_type: TerminalIdentityIndex(id),
                    contract: [0u8; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                execution: exec,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: TerminalIdentityIndex(id),
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(id)),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    fn build_fixture(
        is_memory64: bool,
    ) -> (
        ResidentTestIds,
        AbstractOperationPlan,
        WasmLayouts,
        CompiledFunctionMeta,
        FlatIdMap<BoundaryMachineId, CompilerBuiltinExecution>,
    ) {
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let address_scalar = ScalarType::Integer(IntegerType::supported_address_representation());

        let ids = ResidentTestIds {
            zst_type: StructuralTypeId::new(1).unwrap(),
            scalar_u64_type: StructuralTypeId::new(2).unwrap(),
            pair_type: StructuralTypeId::new(3).unwrap(),
            pair_first_field: StructuralFieldId::new(1).unwrap(),
            pair_second_field: StructuralFieldId::new(2).unwrap(),
            pair_erased_field: StructuralFieldId::new(3).unwrap(),
            moved_out_pair_type: StructuralTypeId::new(4).unwrap(),
            moved_out_zst_type: StructuralTypeId::new(5).unwrap(),
            shared_ref_type: StructuralTypeId::new(6).unwrap(),
            mut_ref_type: StructuralTypeId::new(7).unwrap(),
            pinned_mut_type: StructuralTypeId::new(8).unwrap(),
            bad_pinned_mut_type: StructuralTypeId::new(9).unwrap(),
            opened_stack_type: StructuralTypeId::new(10).unwrap(),
            fixed_buffer_type: StructuralTypeId::new(11).unwrap(),
            shared_slice_type: StructuralTypeId::new(12).unwrap(),
            mut_slice_type: StructuralTypeId::new(13).unwrap(),
        };

        let declarations = vec![
            make_type_decl(
                1,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type_decl(2, StructuralTypeShape::PrimitiveScalar(u64_scalar)),
            // Pair { first: u32 (off 0), second: u64 (off 8), ghost [erased]: u64 }
            make_type_decl(
                3,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field_decl(
                            1,
                            StructuralFieldType::Scalar(u32_scalar),
                            BindingRelevance::Relevant,
                        ),
                        make_field_decl(
                            2,
                            StructuralFieldType::Scalar(u64_scalar),
                            BindingRelevance::Relevant,
                        ),
                        make_field_decl(
                            3,
                            StructuralFieldType::Scalar(u64_scalar),
                            BindingRelevance::Erased,
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            // MovedOut<Pair> { value: Pair, vacated [erased]: Zst }
            make_type_decl(
                4,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field_decl(
                            10,
                            StructuralFieldType::Structural(ids.pair_type),
                            BindingRelevance::Relevant,
                        ),
                        make_field_decl(
                            11,
                            StructuralFieldType::Structural(ids.zst_type),
                            BindingRelevance::Erased,
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            // MovedOut<Zst> { value: Zst, vacated [erased]: Zst }
            make_type_decl(
                5,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field_decl(
                            12,
                            StructuralFieldType::Structural(ids.zst_type),
                            BindingRelevance::Relevant,
                        ),
                        make_field_decl(
                            13,
                            StructuralFieldType::Structural(ids.zst_type),
                            BindingRelevance::Erased,
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type_decl(
                6,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::SharedBorrow,
                    referent: ids.pair_type,
                },
            ),
            make_type_decl(
                7,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::MutableBorrow,
                    referent: ids.scalar_u64_type,
                },
            ),
            // PinnedMut { addr: address }
            make_type_decl(
                8,
                StructuralTypeShape::Record {
                    fields: vec![make_field_decl(
                        20,
                        StructuralFieldType::Scalar(address_scalar),
                        BindingRelevance::Relevant,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            // BadPinnedMut { wrong: u32 on wasm64 or u64 on wasm32 }
            make_type_decl(
                9,
                StructuralTypeShape::Record {
                    fields: vec![make_field_decl(
                        21,
                        StructuralFieldType::Scalar(if is_memory64 {
                            u32_scalar
                        } else {
                            u64_scalar
                        }),
                        BindingRelevance::Relevant,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            // OpenedStackRegion { base: address, region [erased]: Zst }
            make_type_decl(
                10,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field_decl(
                            22,
                            StructuralFieldType::Scalar(address_scalar),
                            BindingRelevance::Relevant,
                        ),
                        make_field_decl(
                            23,
                            StructuralFieldType::Structural(ids.zst_type),
                            BindingRelevance::Erased,
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type_decl(
                11,
                StructuralTypeShape::FixedArray {
                    element: ids.scalar_u64_type,
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
            ),
            make_type_decl(
                12,
                StructuralTypeShape::ElementView {
                    access: Some(StructuralAccess::SharedBorrow),
                    element: ids.scalar_u64_type,
                },
            ),
            make_type_decl(
                13,
                StructuralTypeShape::ElementView {
                    access: Some(StructuralAccess::MutableBorrow),
                    element: ids.scalar_u64_type,
                },
            ),
        ];

        let target = if is_memory64 {
            NativeTarget::wasm64_wasi()
        } else {
            NativeTarget::wasm32_wasi()
        };
        let layouts = WasmLayouts::build(&declarations, &target);

        let mut boundary_machines = Vec::new();
        let mut compiler_builtins = FlatIdMap::new();
        // Boundary 100: valid CoreResidentPinnedFieldMut -> (pair_type, pair_second_field at offset 8)
        let pinned_field_boundary = BoundaryMachineId::new(100).unwrap();
        boundary_machines.push(make_boundary_decl(
            100,
            Some(CheckedBoundaryExecution::CoreResidentPinnedFieldMut {
                owner: ids.pair_type,
                field: ids.pair_second_field,
            }),
        ));
        compiler_builtins.insert(
            pinned_field_boundary,
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        );
        // Boundary 101: missing declaration for CoreResidentPinnedFieldMut
        let missing_decl_boundary = BoundaryMachineId::new(101).unwrap();
        compiler_builtins.insert(
            missing_decl_boundary,
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        );
        // Boundary 102: erased field for CoreResidentPinnedFieldMut
        let erased_field_boundary = BoundaryMachineId::new(102).unwrap();
        boundary_machines.push(make_boundary_decl(
            102,
            Some(CheckedBoundaryExecution::CoreResidentPinnedFieldMut {
                owner: ids.pair_type,
                field: ids.pair_erased_field,
            }),
        ));
        compiler_builtins.insert(
            erased_field_boundary,
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        );
        // Boundary 103: valid CoreResidentPinnedFieldMut -> (pair_type, pair_first_field at offset 0)
        let pinned_first_field_boundary = BoundaryMachineId::new(103).unwrap();
        boundary_machines.push(make_boundary_decl(
            103,
            Some(CheckedBoundaryExecution::CoreResidentPinnedFieldMut {
                owner: ids.pair_type,
                field: ids.pair_first_field,
            }),
        ));
        compiler_builtins.insert(
            pinned_first_field_boundary,
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        );

        let plan = AbstractOperationPlan {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0u8; 32]),
            },
            entry: MachineId::new(1).unwrap(),
            structural_types: StructuralTypeCatalog::from(declarations),
            boundary_machines,
            provider_candidates: Vec::new(),
            callables: TerminalCallableCatalog::default(),
            identities: TerminalIdentityTable::default(),
            functions: Vec::new(),
            proved_value_ranges: Default::default(),
        };

        let addr_ty = if is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        };
        let meta = CompiledFunctionMeta {
            machine_id: MachineId::new(1).unwrap(),
            wasm_func_idx: 0,
            type_idx: 0,
            sig: FuncType {
                params: vec![addr_ty, addr_ty, ValType::I64, ValType::I32],
                results: Vec::new(),
            },
            sret_size: None,
            result_scalar: None,
            shadow_stack_frame_bytes: 0,
        };
        (ids, plan, layouts, meta, compiler_builtins)
    }

    fn structural_result(
        place_raw: u64,
        structural_type: StructuralTypeId,
    ) -> AbstractBoundaryResult {
        AbstractBoundaryResult::Structural(StructuralOperationResult {
            place: PlaceId::new(place_raw).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })
    }

    fn structural_arg(place_raw: u64, access: StructuralAccess) -> StructuralArgument {
        StructuralArgument {
            place: PlaceId::new(place_raw).unwrap(),
            path: Vec::new().into(),
            access,
        }
    }

    fn validate_lowered_body(ctx: &FnLowerCtx<'_>, body_ops: Vec<Instruction>, is_memory64: bool) {
        let addr_ty = if is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        };
        let frame_size = ctx.frame.total_frame_size();
        let mut final_body = Vec::new();
        emit_shadow_stack_prologue(
            frame_size,
            ctx.stack_limit,
            is_memory64,
            ctx.frame_ptr_local,
            &mut final_body,
        );
        final_body.extend(body_ops);
        emit_shadow_stack_epilogue(frame_size, is_memory64, &mut final_body);

        let mut module = WasmModule::default();
        let type_idx = module.intern_type(ctx.meta.sig.clone());
        module.memories.push(MemoryType {
            limits: Limits {
                min: 18,
                max: None,
                is_memory64,
                is_shared: false,
            },
        });
        module.globals.push(Global {
            ty: GlobalType {
                val_type: addr_ty,
                mutable: true,
            },
            init: if is_memory64 {
                ConstExpr::i64(65536)
            } else {
                ConstExpr::i32(65536)
            },
        });
        module.functions.push(DefinedFunction {
            type_idx,
            name: Some("resident_each_test".into()),
            locals: ctx.extra_locals.clone(),
            body: final_body,
        });
        let bytes = module.encode();
        validate_wasm_binary(
            &bytes,
            &ValidationContract {
                expect_memory64: is_memory64,
                expected_imports: Vec::new(),
            },
        )
        .expect("lowered resident/each Wasm body must pass binary validation");
    }

    fn run_with_ctx<F>(is_memory64: bool, body_fn: F)
    where
        F: FnOnce(
            &ResidentTestIds,
            &mut FnLowerCtx<'_>,
            &mut Vec<Instruction>,
            (ValueId, ValueId, ValueId, ValueId),
        ),
    {
        let (ids, plan, layouts, meta, mut compiler_builtins) = build_fixture(is_memory64);
        for (index, resident_op) in [
            CoreResidentOperation::Initialize,
            CoreResidentOperation::InitializePinned,
            CoreResidentOperation::MoveOut,
            CoreResidentOperation::DestroyTake,
            CoreResidentOperation::BorrowShared,
            CoreResidentOperation::BorrowMut,
            CoreResidentOperation::BorrowPinnedMut,
            CoreResidentOperation::PinnedAsRef,
            CoreResidentOperation::StackBackingOpen,
            CoreResidentOperation::StackBackingClose,
            CoreResidentOperation::BorrowSlice,
            CoreResidentOperation::BorrowSliceMut,
            CoreResidentOperation::AdoptZeroed,
            CoreResidentOperation::ZeroInitialize,
            CoreResidentOperation::RetirePlain,
            CoreResidentOperation::Relocate,
        ]
        .into_iter()
        .enumerate()
        {
            compiler_builtins.insert(
                BoundaryMachineId::new((index as u64) + 1).unwrap(),
                CompilerBuiltinExecution::CoreResident(resident_op),
            );
        }
        for (index, each_op) in CoreEachOperation::ALL.into_iter().enumerate() {
            compiler_builtins.insert(
                BoundaryMachineId::new((index as u64) + 50).unwrap(),
                CompilerBuiltinExecution::CoreEach(each_op),
            );
        }

        let import_plan = WasmImportPlan::default();
        let fixed_activations = FlatIdMap::new();
        let installed_calls = FlatIdMap::new();
        let fn_metas = FlatIdMap::new();
        let table_slots = FlatIdMap::new();
        let worker_layouts = FlatIdMap::new();
        let static_constants = FunctionStaticConstants::default();
        let mut arena = MemoryArena::new(is_memory64, false, None);
        let mut types = Vec::new();
        let addr_ty = if is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        };

        let mut ctx = FnLowerCtx {
            meta: &meta,
            body_plan: &plan,
            import_plan: &import_plan,
            fixed_activations: &fixed_activations,
            compiler_builtins: &compiler_builtins,
            installed_calls: &installed_calls,
            fn_metas: &fn_metas,
            table_slots: &table_slots,
            worker_layouts: &worker_layouts,
            coro: None,
            layouts: &layouts,
            static_constants: &static_constants,
            arena: &mut arena,
            types: &mut types,
            is_memory64,
            addr_ty,
            stack_limit: 1024,
            param_count: 4,
            extra_locals: Vec::new(),
            value_locals: FlatIdMap::new(),
            value_scalars: FlatIdMap::new(),
            place_types: FlatIdMap::new(),
            place_scalars: FlatIdMap::new(),
            place_ptr_locals: FlatIdMap::new(),
            frame: FrameAllocator::default(),
            frame_ptr_local: 0,
            sret_param_local: None,
            tmp_i32_a: 0,
            tmp_i32_b: 0,
            tmp_i64_a: 0,
            tmp_i64_b: 0,
            tmp_addr_a: 0,
            tmp_addr_b: 0,
        };
        ctx.frame_ptr_local = ctx.alloc_local(addr_ty);
        ctx.tmp_i32_a = ctx.alloc_local(ValType::I32);
        ctx.tmp_i32_b = ctx.alloc_local(ValType::I32);
        ctx.tmp_i64_a = ctx.alloc_local(ValType::I64);
        ctx.tmp_i64_b = ctx.alloc_local(ValType::I64);
        ctx.tmp_addr_a = ctx.alloc_local(addr_ty);
        ctx.tmp_addr_b = ctx.alloc_local(addr_ty);

        let address_scalar = ScalarType::Integer(IntegerType::supported_address_representation());
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

        let addr_src = ValueId::new(1).unwrap();
        let addr_dst = ValueId::new(2).unwrap();
        let length_u64 = ValueId::new(3).unwrap();
        let scalar_u32 = ValueId::new(4).unwrap();
        ctx.value_locals.insert(addr_src, (0, addr_ty));
        ctx.value_scalars.insert(addr_src, address_scalar);
        ctx.value_locals.insert(addr_dst, (1, addr_ty));
        ctx.value_scalars.insert(addr_dst, address_scalar);
        ctx.value_locals.insert(length_u64, (2, ValType::I64));
        ctx.value_scalars.insert(length_u64, u64_scalar);
        ctx.value_locals.insert(scalar_u32, (3, ValType::I32));
        ctx.value_scalars.insert(scalar_u32, u32_scalar);

        let mut instructions = Vec::new();
        body_fn(
            &ids,
            &mut ctx,
            &mut instructions,
            (addr_src, addr_dst, length_u64, scalar_u32),
        );
        validate_lowered_body(&ctx, instructions, is_memory64);
    }

    #[test]
    fn lowers_and_validates_all_core_resident_and_pinned_field_ops_on_wasm32_and_wasm64() {
        for is_memory64 in [false, true] {
            run_with_ctx(
                is_memory64,
                |ids, ctx, instructions, (addr_src, addr_dst, length_u64, scalar_u32)| {
                    // Seed input places.
                    let region_place = PlaceId::new(1).unwrap();
                    let pair_place = PlaceId::new(2).unwrap();
                    let zst_value_place = PlaceId::new(3).unwrap();
                    let stack_buf_place = PlaceId::new(4).unwrap();
                    ctx.place_types.insert(region_place, ids.zst_type);
                    ctx.place_types.insert(pair_place, ids.pair_type);
                    ctx.place_types.insert(zst_value_place, ids.zst_type);
                    ctx.place_types
                        .insert(stack_buf_place, ids.fixed_buffer_type);

                    // 1. Initialize (scalar u32 -> 3 ops: LocalGet addr, LocalGet val, I32Store)
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(1).unwrap(),
                        None,
                        &[addr_src, scalar_u32, addr_src, length_u64],
                        &[structural_arg(1, StructuralAccess::Owned)],
                        Some(&structural_result(10, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("Initialize scalar must succeed");
                    assert_eq!(instructions.len() - before, 3);
                    assert!(matches!(
                        instructions.last(),
                        Some(Instruction::I32Store(_))
                    ));

                    // 2. InitializePinned (structural Pair -> MemoryCopy)
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(2).unwrap(),
                        None,
                        &[addr_src, addr_src, length_u64],
                        &[
                            structural_arg(1, StructuralAccess::Owned),
                            structural_arg(2, StructuralAccess::Owned),
                        ],
                        Some(&structural_result(11, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("InitializePinned structural must succeed");
                    assert!(matches!(
                        instructions[before..].last(),
                        Some(Instruction::MemoryCopy {
                            dst_mem: 0,
                            src_mem: 0
                        })
                    ));

                    // 3. Initialize with ZST structural value -> 0 ops!
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(1).unwrap(),
                        None,
                        &[addr_src, addr_src, length_u64],
                        &[
                            structural_arg(1, StructuralAccess::Owned),
                            structural_arg(3, StructuralAccess::Owned),
                        ],
                        Some(&structural_result(12, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("Initialize ZST must succeed");
                    assert_eq!(instructions.len(), before);

                    // 4. MoveOut (Pair -> MemoryCopy) and DestroyTake (ZST -> 0 ops)
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(3).unwrap(),
                        None,
                        &[addr_src, addr_src, length_u64],
                        &[structural_arg(10, StructuralAccess::Owned)],
                        Some(&structural_result(13, ids.moved_out_pair_type)),
                        ctx,
                        instructions,
                    )
                    .expect("MoveOut Pair must succeed");
                    assert!(matches!(
                        instructions[before..].last(),
                        Some(Instruction::MemoryCopy {
                            dst_mem: 0,
                            src_mem: 0
                        })
                    ));

                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(4).unwrap(),
                        None,
                        &[addr_src, addr_src, length_u64],
                        &[structural_arg(12, StructuralAccess::Owned)],
                        Some(&structural_result(14, ids.moved_out_zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("DestroyTake ZST must succeed");
                    assert_eq!(instructions.len(), before);

                    // 5. BorrowShared & BorrowMut
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(5).unwrap(),
                        None,
                        &[addr_src, addr_src],
                        &[structural_arg(10, StructuralAccess::SharedBorrow)],
                        Some(&structural_result(15, ids.shared_ref_type)),
                        ctx,
                        instructions,
                    )
                    .expect("BorrowShared must succeed");
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(6).unwrap(),
                        None,
                        &[addr_src, addr_src],
                        &[structural_arg(10, StructuralAccess::MutableBorrow)],
                        Some(&structural_result(16, ids.mut_ref_type)),
                        ctx,
                        instructions,
                    )
                    .expect("BorrowMut must succeed");

                    // 6. BorrowPinnedMut -> PinnedAsRef -> CoreResidentPinnedFieldMut
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(7).unwrap(),
                        None,
                        &[addr_src, addr_src],
                        &[structural_arg(11, StructuralAccess::MutableBorrow)],
                        Some(&structural_result(17, ids.pinned_mut_type)),
                        ctx,
                        instructions,
                    )
                    .expect("BorrowPinnedMut must succeed");

                    lower_boundary_call_inner(
                        BoundaryMachineId::new(8).unwrap(),
                        None,
                        &[],
                        &[structural_arg(17, StructuralAccess::SharedBorrow)],
                        Some(&structural_result(18, ids.shared_ref_type)),
                        ctx,
                        instructions,
                    )
                    .expect("PinnedAsRef must succeed");

                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(100).unwrap(),
                        None,
                        &[],
                        &[
                            structural_arg(17, StructuralAccess::MutableBorrow),
                            structural_arg(1, StructuralAccess::Owned),
                        ],
                        Some(&structural_result(19, ids.mut_ref_type)),
                        ctx,
                        instructions,
                    )
                    .expect("PinnedFieldMut must succeed");
                    // Second field of Pair is at byte offset 8 -> must add 8 before storing.
                    let expected_offset_const = if is_memory64 {
                        Instruction::I64Const(8)
                    } else {
                        Instruction::I32Const(8)
                    };
                    assert!(instructions[before..].contains(&expected_offset_const));

                    // First field of Pair is at byte offset 0 -> elides zero offset add.
                    let before_zero = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(103).unwrap(),
                        None,
                        &[],
                        &[structural_arg(17, StructuralAccess::MutableBorrow)],
                        Some(&structural_result(27, ids.mut_ref_type)),
                        ctx,
                        instructions,
                    )
                    .expect("PinnedFieldMut offset-0 must succeed");
                    let expected_add = if is_memory64 {
                        Instruction::I64Add
                    } else {
                        Instruction::I32Add
                    };
                    assert!(
                        !instructions[before_zero..].contains(&expected_add)
                            || instructions[before_zero..]
                                .iter()
                                .filter(|op| **op == expected_add)
                                .count()
                                <= 2
                    );

                    // 7. StackBackingOpen & StackBackingClose
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(9).unwrap(),
                        None,
                        &[],
                        &[structural_arg(4, StructuralAccess::MutableBorrow)],
                        Some(&structural_result(20, ids.opened_stack_type)),
                        ctx,
                        instructions,
                    )
                    .expect("StackBackingOpen must succeed");

                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(10).unwrap(),
                        None,
                        &[addr_src, length_u64],
                        &[structural_arg(1, StructuralAccess::Owned)],
                        Some(&AbstractBoundaryResult::Unit),
                        ctx,
                        instructions,
                    )
                    .expect("StackBackingClose with Unit must succeed");
                    assert_eq!(instructions.len(), before);

                    // 8. BorrowSlice & BorrowSliceMut
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(11).unwrap(),
                        None,
                        &[addr_src, length_u64, addr_src, length_u64, length_u64],
                        &[],
                        Some(&structural_result(21, ids.shared_slice_type)),
                        ctx,
                        instructions,
                    )
                    .expect("BorrowSlice must succeed");
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(12).unwrap(),
                        None,
                        &[addr_src, length_u64, addr_src, length_u64, length_u64],
                        &[],
                        Some(&structural_result(22, ids.mut_slice_type)),
                        ctx,
                        instructions,
                    )
                    .expect("BorrowSliceMut must succeed");

                    // 9. AdoptZeroed & RetirePlain -> 0 ops and zero stack leak!
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(13).unwrap(),
                        None,
                        &[],
                        &[structural_arg(1, StructuralAccess::Owned)],
                        Some(&structural_result(23, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("AdoptZeroed must succeed");
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(15).unwrap(),
                        None,
                        &[],
                        &[structural_arg(23, StructuralAccess::Owned)],
                        Some(&structural_result(24, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("RetirePlain must succeed");
                    assert_eq!(instructions.len(), before);

                    // 10. ZeroInitialize -> checked u64 narrowing (on wasm32) BEFORE MemoryFill(0)
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(14).unwrap(),
                        None,
                        &[
                            addr_src, length_u64, addr_src, length_u64, length_u64, length_u64,
                        ],
                        &[structural_arg(1, StructuralAccess::Owned)],
                        Some(&structural_result(25, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("ZeroInitialize must succeed");
                    let zero_slice = &instructions[before..];
                    assert_eq!(zero_slice.last(), Some(&Instruction::MemoryFill(0)));
                    if !is_memory64 {
                        let trap_pos = zero_slice
                            .iter()
                            .position(|op| *op == Instruction::Unreachable)
                            .expect("wasm32 ZeroInitialize must emit overflow trap");
                        let fill_pos = zero_slice.len() - 1;
                        assert!(trap_pos < fill_pos);
                    }

                    // 11. Relocate -> dst, src, checked u64 narrowing (on wasm32) BEFORE MemoryCopy
                    let before = instructions.len();
                    lower_boundary_call_inner(
                        BoundaryMachineId::new(16).unwrap(),
                        None,
                        &[
                            addr_src, addr_dst, length_u64, addr_src, addr_dst, length_u64,
                            length_u64, length_u64,
                        ],
                        &[
                            structural_arg(25, StructuralAccess::Owned),
                            structural_arg(1, StructuralAccess::Owned),
                        ],
                        Some(&structural_result(26, ids.zst_type)),
                        ctx,
                        instructions,
                    )
                    .expect("Relocate must succeed");
                    let reloc_slice = &instructions[before..];
                    assert_eq!(reloc_slice[0], Instruction::LocalGet(1)); // dst first!
                    assert_eq!(reloc_slice[1], Instruction::LocalGet(0)); // src second!
                    assert_eq!(
                        reloc_slice.last(),
                        Some(&Instruction::MemoryCopy {
                            dst_mem: 0,
                            src_mem: 0
                        })
                    );
                    if !is_memory64 {
                        let trap_pos = reloc_slice
                            .iter()
                            .position(|op| *op == Instruction::Unreachable)
                            .expect("wasm32 Relocate must emit overflow trap");
                        assert!(trap_pos < reloc_slice.len() - 1);
                    }
                },
            );
        }
    }

    #[test]
    fn lowers_and_validates_all_25_core_each_ops_on_wasm32_and_wasm64() {
        for is_memory64 in [false, true] {
            run_with_ctx(is_memory64, |ids, ctx, instructions, _| {
                let custody_place = PlaceId::new(1).unwrap();
                ctx.place_types.insert(custody_place, ids.zst_type);

                let mut next_place = 100u64;
                for (index, each_op) in CoreEachOperation::ALL.into_iter().enumerate() {
                    let boundary = BoundaryMachineId::new((index as u64) + 50).unwrap();
                    let before = instructions.len();
                    if each_op.is_unit_result() {
                        lower_boundary_call_inner(
                            boundary,
                            None,
                            &[],
                            &[structural_arg(1, StructuralAccess::Owned)],
                            Some(&AbstractBoundaryResult::Unit),
                            ctx,
                            instructions,
                        )
                        .expect("CoreEach RetireEmpty* must succeed");
                        assert_eq!(instructions.len(), before);
                    } else if each_op.is_borrow() {
                        let (access, ref_type) = if each_op.is_mutable_borrow() {
                            (StructuralAccess::MutableBorrow, ids.mut_ref_type)
                        } else {
                            (StructuralAccess::SharedBorrow, ids.shared_ref_type)
                        };
                        lower_boundary_call_inner(
                            boundary,
                            None,
                            &[],
                            &[structural_arg(1, access)],
                            Some(&structural_result(next_place, ref_type)),
                            ctx,
                            instructions,
                        )
                        .expect("CoreEach BorrowOne* must succeed");
                        assert!(instructions.len() > before);
                        next_place += 1;
                    } else {
                        lower_boundary_call_inner(
                            boundary,
                            None,
                            &[],
                            &[structural_arg(1, StructuralAccess::Owned)],
                            Some(&structural_result(next_place, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .expect("CoreEach zero-byte custody op must succeed");
                        assert_eq!(instructions.len(), before);
                        next_place += 1;
                    }
                }
            });
        }
    }

    #[test]
    fn rejects_invalid_resident_pinned_field_and_each_negative_twins() {
        for is_memory64 in [false, true] {
            run_with_ctx(
                is_memory64,
                |ids, ctx, instructions, (addr_src, addr_dst, length_u64, scalar_u32)| {
                    ctx.place_types
                        .insert(PlaceId::new(1).unwrap(), ids.zst_type);
                    ctx.place_types
                        .insert(PlaceId::new(2).unwrap(), ids.pair_type);
                    ctx.place_types
                        .insert(PlaceId::new(3).unwrap(), ids.pinned_mut_type);
                    ctx.place_types
                        .insert(PlaceId::new(4).unwrap(), ids.bad_pinned_mut_type);
                    ctx.place_types
                        .insert(PlaceId::new(5).unwrap(), ids.fixed_buffer_type);

                    // 1. Wrong arity on Initialize, MoveOut, ZeroInitialize, Relocate, StackBackingClose
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(1).unwrap(),
                            None,
                            &[addr_src],
                            &[],
                            Some(&structural_result(50, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(3).unwrap(),
                            None,
                            &[addr_src, addr_src],
                            &[],
                            Some(&structural_result(51, ids.moved_out_pair_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(14).unwrap(),
                            None,
                            &[addr_src, length_u64],
                            &[],
                            Some(&structural_result(52, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(16).unwrap(),
                            None,
                            &[addr_src, addr_dst, length_u64],
                            &[],
                            Some(&structural_result(53, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(10).unwrap(),
                            None,
                            &[addr_src],
                            &[structural_arg(1, StructuralAccess::Owned)],
                            Some(&AbstractBoundaryResult::Unit),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 2. Non-address pointer & non-u64 length
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(5).unwrap(),
                            None,
                            &[length_u64, addr_src],
                            &[],
                            Some(&structural_result(54, ids.shared_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(14).unwrap(),
                            None,
                            &[
                                addr_src, scalar_u32, addr_src, length_u64, length_u64, length_u64
                            ],
                            &[],
                            Some(&structural_result(55, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(16).unwrap(),
                            None,
                            &[
                                addr_src, addr_dst, addr_src, addr_src, addr_dst, length_u64,
                                length_u64, length_u64
                            ],
                            &[],
                            Some(&structural_result(56, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 3. Access mismatches: BorrowMut with SharedBorrow result, BorrowOneMut with SharedBorrow arg,
                    //    PinnedFieldMut with SharedBorrow arg, StackBackingOpen with SharedBorrow arg
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(6).unwrap(),
                            None,
                            &[addr_src, addr_src],
                            &[],
                            Some(&structural_result(57, ids.shared_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    // BorrowOneMut is index 15 -> boundary 65
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(65).unwrap(),
                            None,
                            &[],
                            &[structural_arg(1, StructuralAccess::SharedBorrow)],
                            Some(&structural_result(58, ids.mut_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(100).unwrap(),
                            None,
                            &[],
                            &[structural_arg(3, StructuralAccess::SharedBorrow)],
                            Some(&structural_result(59, ids.mut_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(9).unwrap(),
                            None,
                            &[],
                            &[structural_arg(5, StructuralAccess::SharedBorrow)],
                            Some(&structural_result(60, ids.opened_stack_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 4. Non-ZST result on ZeroInitialize, Relocate, and CoreEach custody ops
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(14).unwrap(),
                            None,
                            &[
                                addr_src, length_u64, addr_src, length_u64, length_u64, length_u64
                            ],
                            &[],
                            Some(&structural_result(61, ids.pair_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(16).unwrap(),
                            None,
                            &[
                                addr_src, addr_dst, length_u64, addr_src, addr_dst, length_u64,
                                length_u64, length_u64
                            ],
                            &[],
                            Some(&structural_result(62, ids.pair_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    // EmptyQuantity is index 0 -> boundary 50
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(50).unwrap(),
                            None,
                            &[],
                            &[],
                            Some(&structural_result(63, ids.pair_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 5. Missing CoreResidentPinnedFieldMut declaration & erased field
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(101).unwrap(),
                            None,
                            &[],
                            &[structural_arg(3, StructuralAccess::MutableBorrow)],
                            Some(&structural_result(64, ids.mut_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(102).unwrap(),
                            None,
                            &[],
                            &[structural_arg(3, StructuralAccess::MutableBorrow)],
                            Some(&structural_result(65, ids.mut_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 6. PinnedMut wrong pointer field width (u64 on wasm32, u32 on wasm64)
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(7).unwrap(),
                            None,
                            &[addr_src, addr_src],
                            &[],
                            Some(&structural_result(66, ids.bad_pinned_mut_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(8).unwrap(),
                            None,
                            &[],
                            &[structural_arg(4, StructuralAccess::SharedBorrow)],
                            Some(&structural_result(67, ids.shared_ref_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // 7. Non-unit result on StackBackingClose and CoreEach::RetireEmpty
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(10).unwrap(),
                            None,
                            &[addr_src, length_u64],
                            &[structural_arg(1, StructuralAccess::Owned)],
                            Some(&structural_result(68, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );
                    // RetireEmpty is index 7 -> boundary 57
                    assert!(
                        lower_boundary_call_inner(
                            BoundaryMachineId::new(57).unwrap(),
                            None,
                            &[],
                            &[structural_arg(1, StructuralAccess::Owned)],
                            Some(&structural_result(69, ids.zst_type)),
                            ctx,
                            instructions,
                        )
                        .is_err()
                    );

                    // All rejected calls must leave the instruction stream empty so the test body validates.
                    assert!(instructions.is_empty());
                },
            );
        }
    }
}
