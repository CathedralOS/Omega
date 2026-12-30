// Lowers calling-convention transport for `65..=4096`-bit wide integers across entry parameters, call arguments, call results, returns, and CFG edge transfers.

use super::{
    ensure_wide_slot, is_wide_integer, limbs, scratch_u64_reg, slot_bytes, u64_closed_type,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::aggregate_result_input::indirect_result;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin, call_arguments, cleanup_call,
    next_index, row, value_provenance,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use calling_conventions::{IndirectPointerLocation, ValuePlacement};
use selected_instructions::{
    FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole,
    SelectedOutgoingArgumentSlot, SelectedTerminator,
};
use semantic_vocabulary::{ClosedIntegerType, ValueId};

fn copy_words_straight_line(
    builder: &mut Builder<'_>,
    source_pointer: VirtualRegisterId,
    destination_pointer: VirtualRegisterId,
    limb_count: u32,
    provenance: &SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    for limb_index in 0..limb_count {
        let offset = limb_index * 8;
        let scratch_register = scratch_u64_reg(builder, limb_index)?;
        builder.emit_load64(offset, source_pointer, scratch_register, provenance.clone())?;
        builder.emit_store(
            offset,
            8,
            destination_pointer,
            scratch_register,
            provenance.clone(),
        )?;
    }
    Ok(())
}

/// Capture all wide (`> 64`-bit) incoming scalar parameters into their
/// `LocalStorageSlotId::WideScalar` homes at function entry.
pub(crate) fn entry_parameters(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    for (index, parameter) in source.parameters.iter().enumerate() {
        let Some(integer) = is_wide_integer(parameter.scalar_type) else {
            continue;
        };
        if !builder.required_values.contains(&parameter.value) {
            continue;
        }
        let expected_shape =
            calling_conventions::ValueShape::for_internal_scalar(parameter.scalar_type)
                .ok_or_else(invalid)?;
        if parameter.placement.shape != expected_shape {
            return Err(invalid());
        }
        let slot = ensure_wide_slot(builder, parameter.value, integer);
        let prov = value_provenance(parameter.value);
        let destination_pointer = scratch_u64_reg(builder, 0)?;
        builder.emit_frame_address(
            FrameStorageSlotId::Local(slot),
            destination_pointer,
            prov.clone(),
        )?;
        let limb_count = limbs(integer);

        match parameter.placement.locations.as_slice() {
            [
                ValueLocation::Stack {
                    stack_byte_offset,
                    value_byte_offset: 0,
                    byte_size,
                    ..
                },
            ] if *byte_size == expected_shape.byte_size => {
                let source_pointer = scratch_u64_reg(builder, 1)?;
                builder.emit_frame_address(
                    FrameStorageSlotId::Incoming {
                        parameter_index: index.try_into().map_err(|_| invalid())?,
                        abi_stack_byte_offset: *stack_byte_offset,
                    },
                    source_pointer,
                    prov.clone(),
                )?;
                copy_words_straight_line(
                    builder,
                    source_pointer,
                    destination_pointer,
                    limb_count,
                    &prov,
                )?;
            }
            [
                ValueLocation::Indirect {
                    pointer, byte_size, ..
                },
            ] if *byte_size == expected_shape.byte_size => {
                let source_pointer = match pointer {
                    IndirectPointerLocation::Register(register) => {
                        let fixed_view = environment
                            .fixed_register_view(*register)
                            .ok_or_else(invalid)?;
                        let id = VirtualRegisterId(next_index(builder.registers.len())?);
                        builder.registers.push(VirtualRegister {
                            id,
                            scalar_type: u64_closed_type()?.as_checking(),
                            class: builder.class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: parameter.value,
                                parameter_index: index,
                            },
                            definition_site: Some(parameter.definition_site),
                            entry_fixed_view: Some(fixed_view),
                        });
                        let retained = scratch_u64_reg(builder, 1)?;
                        builder.emit_copy_i64(id, retained, prov.clone())?;
                        retained
                    }
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    } => {
                        let slot_address = scratch_u64_reg(builder, 1)?;
                        builder.emit_frame_address(
                            FrameStorageSlotId::Incoming {
                                parameter_index: index.try_into().map_err(|_| invalid())?,
                                abi_stack_byte_offset: *stack_byte_offset,
                            },
                            slot_address,
                            prov.clone(),
                        )?;
                        let pointer_register = scratch_u64_reg(builder, 2)?;
                        builder.emit_load64(0, slot_address, pointer_register, prov.clone())?;
                        pointer_register
                    }
                };
                copy_words_straight_line(
                    builder,
                    source_pointer,
                    destination_pointer,
                    limb_count,
                    &prov,
                )?;
            }
            locations
                if !locations.is_empty()
                    && locations.iter().all(|loc| {
                        matches!(
                            loc,
                            ValueLocation::Register { .. } | ValueLocation::Stack { .. }
                        )
                    }) =>
            {
                let mut registers = Vec::with_capacity(locations.len());
                let mut stack_chunks = Vec::new();
                // Copy all incoming register halves out of their fixed ABI
                // entry views first so subsequent stores and stack-chunk loops
                // never clobber live parameter registers.
                for location in locations {
                    match location {
                        ValueLocation::Register {
                            register,
                            value_byte_offset,
                            ..
                        } => {
                            let fixed_view = environment
                                .fixed_register_view(*register)
                                .ok_or_else(invalid)?;
                            let id = VirtualRegisterId(next_index(builder.registers.len())?);
                            builder.registers.push(VirtualRegister {
                                id,
                                scalar_type: u64_closed_type()?.as_checking(),
                                class: builder.class,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: parameter.value,
                                    parameter_index: index,
                                },
                                definition_site: Some(parameter.definition_site),
                                entry_fixed_view: Some(fixed_view),
                            });
                            let retained = scratch_u64_reg(builder, *value_byte_offset)?;
                            builder.emit_copy_i64(id, retained, prov.clone())?;
                            registers.push((*value_byte_offset, retained));
                        }
                        ValueLocation::Stack {
                            stack_byte_offset,
                            value_byte_offset,
                            byte_size,
                            ..
                        } => {
                            stack_chunks.push((*stack_byte_offset, *value_byte_offset, *byte_size));
                        }
                        _ => return Err(invalid()),
                    }
                }
                for (offset, reg) in registers {
                    builder.emit_store(offset, 8, destination_pointer, reg, prov.clone())?;
                }
                for (stack_off, val_off, size) in stack_chunks {
                    let source_pointer = scratch_u64_reg(builder, val_off + 100)?;
                    builder.emit_frame_address(
                        FrameStorageSlotId::Incoming {
                            parameter_index: index.try_into().map_err(|_| invalid())?,
                            abi_stack_byte_offset: stack_off,
                        },
                        source_pointer,
                        prov.clone(),
                    )?;
                    let chunk_limbs = size / 8;
                    for limb_index in 0..chunk_limbs {
                        let scratch_reg = scratch_u64_reg(builder, limb_index)?;
                        builder.emit_load64(
                            limb_index * 8,
                            source_pointer,
                            scratch_reg,
                            prov.clone(),
                        )?;
                        builder.emit_store(
                            val_off + limb_index * 8,
                            8,
                            destination_pointer,
                            scratch_reg,
                            prov.clone(),
                        )?;
                    }
                }
            }
            _ => return Err(invalid()),
        }

        builder
            .wide_definitions
            .push((parameter.value, slot, parameter.definition_site, integer));
    }
    Ok(())
}

/// Marshal a wide (`> 64`-bit) scalar argument for a call site.
/// Returns the register operands (if any) to append to the call instruction's operand list.
pub(crate) fn marshal_call_argument(
    invocation_site: semantic_vocabulary::InvocationSite,
    argument_index: usize,
    value: ValueId,
    placement: &ValuePlacement,
    builder: &mut Builder<'_>,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    let (source_slot, integer) = builder.resolve_wide(value).ok_or_else(invalid)?;
    let expected_bytes = slot_bytes(integer);
    if placement.shape.byte_size != expected_bytes || placement.shape.alignment != 8 {
        return Err(invalid());
    }
    let limb_count = limbs(integer);
    let prov = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: invocation_site.operation().into_iter().collect(),
            values: vec![value],
            ..Default::default()
        },
    );
    let source_pointer = scratch_u64_reg(builder, 0)?;
    builder.emit_frame_address(
        FrameStorageSlotId::Local(source_slot),
        source_pointer,
        prov.clone(),
    )?;

    match placement.locations.as_slice() {
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                alignment,
            },
        ] if *byte_size == expected_bytes => {
            let out_slot = OutgoingArgumentSlotId {
                role: OutgoingArgumentSlotRole::Argument,
                invocation_site,
                argument_index: argument_index.try_into().map_err(|_| invalid())?,
            };
            builder
                .transport
                .push_outgoing_slot(SelectedOutgoingArgumentSlot {
                    id: out_slot,
                    byte_size: *byte_size,
                    alignment: *alignment,
                    abi_stack_byte_offset: *stack_byte_offset,
                });
            let destination_pointer = scratch_u64_reg(builder, 1)?;
            builder.emit_frame_address(
                FrameStorageSlotId::Outgoing(out_slot),
                destination_pointer,
                prov.clone(),
            )?;
            copy_words_straight_line(
                builder,
                source_pointer,
                destination_pointer,
                limb_count,
                &prov,
            )?;
            Ok(Vec::new())
        }
        [
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset,
                byte_size,
                alignment,
            },
        ] if *byte_size == expected_bytes => {
            let argument_pointer = if let Some(copy_offset) = copy_stack_byte_offset {
                let copy_slot = OutgoingArgumentSlotId {
                    role: OutgoingArgumentSlotRole::ValueCopy,
                    invocation_site,
                    argument_index: argument_index.try_into().map_err(|_| invalid())?,
                };
                builder
                    .transport
                    .push_outgoing_slot(SelectedOutgoingArgumentSlot {
                        id: copy_slot,
                        byte_size: *byte_size,
                        alignment: *alignment,
                        abi_stack_byte_offset: *copy_offset,
                    });
                let destination_pointer = scratch_u64_reg(builder, 1)?;
                builder.emit_frame_address(
                    FrameStorageSlotId::Outgoing(copy_slot),
                    destination_pointer,
                    prov.clone(),
                )?;
                copy_words_straight_line(
                    builder,
                    source_pointer,
                    destination_pointer,
                    limb_count,
                    &prov,
                )?;
                destination_pointer
            } else {
                // Wide SSA slots are immutable, so passing the slot address directly is safe.
                source_pointer
            };
            match pointer {
                IndirectPointerLocation::Register(_) => Ok(vec![argument_pointer]),
                IndirectPointerLocation::Stack {
                    stack_byte_offset,
                    alignment: ptr_align,
                } => {
                    let out_slot = OutgoingArgumentSlotId {
                        role: OutgoingArgumentSlotRole::Argument,
                        invocation_site,
                        argument_index: argument_index.try_into().map_err(|_| invalid())?,
                    };
                    builder
                        .transport
                        .push_outgoing_slot(SelectedOutgoingArgumentSlot {
                            id: out_slot,
                            byte_size: 8,
                            alignment: *ptr_align,
                            abi_stack_byte_offset: *stack_byte_offset,
                        });
                    let pointer_slot_address = scratch_u64_reg(builder, 2)?;
                    builder.emit_frame_address(
                        FrameStorageSlotId::Outgoing(out_slot),
                        pointer_slot_address,
                        prov.clone(),
                    )?;
                    builder.emit_store(0, 8, pointer_slot_address, argument_pointer, prov)?;
                    Ok(Vec::new())
                }
            }
        }
        locations
            if !locations.is_empty()
                && locations.iter().all(|loc| {
                    matches!(
                        loc,
                        ValueLocation::Register { .. } | ValueLocation::Stack { .. }
                    )
                }) =>
        {
            let mut registers = Vec::with_capacity(locations.len());
            let mut stack_chunks: Vec<(u32, u32, u32, u16)> = Vec::new();
            for (location_index, location) in locations.iter().enumerate() {
                match location {
                    ValueLocation::Register {
                        value_byte_offset, ..
                    } => {
                        let location_register =
                            scratch_u64_reg(builder, location_index as u32 + 1)?;
                        builder.emit_load64(
                            *value_byte_offset,
                            source_pointer,
                            location_register,
                            prov.clone(),
                        )?;
                        registers.push(location_register);
                    }
                    ValueLocation::Stack {
                        stack_byte_offset,
                        value_byte_offset,
                        byte_size,
                        alignment,
                    } => {
                        stack_chunks.push((
                            *stack_byte_offset,
                            *value_byte_offset,
                            *byte_size,
                            *alignment,
                        ));
                    }
                    _ => return Err(invalid()),
                }
            }
            if !stack_chunks.is_empty() {
                let mut base_stack = u32::MAX;
                let mut end_stack = 0u32;
                let mut max_align = 8u16;
                for &(stack_off, _, size, align) in &stack_chunks {
                    let chunk_end = stack_off.checked_add(size).ok_or_else(invalid)?;
                    base_stack = base_stack.min(stack_off);
                    end_stack = end_stack.max(chunk_end);
                    max_align = max_align.max(align);
                }
                let out_slot = OutgoingArgumentSlotId {
                    role: OutgoingArgumentSlotRole::Argument,
                    invocation_site,
                    argument_index: argument_index.try_into().map_err(|_| invalid())?,
                };
                builder
                    .transport
                    .push_outgoing_slot(SelectedOutgoingArgumentSlot {
                        id: out_slot,
                        byte_size: end_stack - base_stack,
                        alignment: max_align,
                        abi_stack_byte_offset: base_stack,
                    });
                let destination_pointer = scratch_u64_reg(builder, 100)?;
                builder.emit_frame_address(
                    FrameStorageSlotId::Outgoing(out_slot),
                    destination_pointer,
                    prov.clone(),
                )?;
                for (stack_off, val_off, size, _) in stack_chunks {
                    let rel_stack = stack_off - base_stack;
                    for limb_index in 0..(size / 8) {
                        let scratch_reg = scratch_u64_reg(builder, limb_index)?;
                        builder.emit_load64(
                            val_off + limb_index * 8,
                            source_pointer,
                            scratch_reg,
                            prov.clone(),
                        )?;
                        builder.emit_store(
                            rel_stack + limb_index * 8,
                            8,
                            destination_pointer,
                            scratch_reg,
                            prov.clone(),
                        )?;
                    }
                }
            }
            Ok(registers)
        }
        _ => Err(invalid()),
    }
}

/// Emit a call whose result is a wide (`> 64`-bit) fixed integer.
pub(crate) fn emit_wide_call(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &EmissionRow<'_>,
    integer: ClosedIntegerType,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let Some(call) = operation.call_ref() else {
        return Err(invalid());
    };
    let result = operation.result.ok_or_else(invalid)?;
    let expected_shape = calling_conventions::ValueShape::for_internal_scalar(result.scalar_type)
        .ok_or_else(invalid)?;
    let placement = call.result_placement.as_ref().ok_or_else(invalid)?;
    if placement.shape != expected_shape || call.structural_result.is_some() {
        return Err(invalid());
    }
    let key = call_arguments::validated_call_key(
        function,
        source,
        call,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        builder,
        environment,
        invalid,
    )?;
    let mut operands = call_arguments::marshal(source, operation, call, builder, invalid)?;

    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let prov = value_provenance(result.value);
    let result_registers = if indirect_result(placement).is_some() {
        let dst_ptr = scratch_u64_reg(builder, 0)?;
        builder.emit_frame_address(
            FrameStorageSlotId::Local(destination_slot),
            dst_ptr,
            prov.clone(),
        )?;
        operands.push(dst_ptr);
        Vec::new()
    } else {
        let mut registers = Vec::with_capacity(placement.locations.len());
        for (location_index, location) in placement.locations.iter().enumerate() {
            let ValueLocation::Register {
                value_byte_offset, ..
            } = location
            else {
                return Err(invalid());
            };
            let register = scratch_u64_reg(builder, location_index as u32 + 1)?;
            operands.push(register);
            registers.push((*value_byte_offset, register));
        }
        registers
    };

    if let Some(selector) = call.target.selector() {
        let (_, input, site, scalar_type) = builder.resolve(selector).ok_or_else(invalid)?;
        if call.target.operand_type() != Some(scalar_type.as_checking()) {
            return Err(invalid());
        }
        let dispatch = builder.copy(input, selector, site, scalar_type)?;
        let inputs = operands
            .len()
            .checked_sub(result_registers.len())
            .ok_or_else(invalid)?;
        operands.insert(inputs, dispatch);
    }

    let mut provenance_values = Vec::with_capacity(call.arguments.len() + 2);
    for argument in call.arguments.iter() {
        if let Some(source) = argument.scalar_source() {
            provenance_values.push(source);
        }
    }
    if let Some(selector) = call.target.selector() {
        provenance_values.push(selector);
    }
    provenance_values.push(result.value);

    call_arguments::emit_call(
        builder,
        target_vocabulary::CallSiteOwner::Operation(operation.operation),
        std::sync::Arc::clone(
            operation
                .call_contract()
                .ok_or_else(SelectedInstructionError::custody)?,
        ),
        operation.effect,
        operation.ownership.to_vec(),
        SelectedInstructionKind::CallAggregate {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        },
        key,
        &operands,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation.operation],
                values: provenance_values,
                obligations: call.requirement_obligations.to_vec(),
                work: operation.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;

    if !result_registers.is_empty() {
        let dst_ptr = scratch_u64_reg(builder, 0)?;
        builder.emit_frame_address(
            FrameStorageSlotId::Local(destination_slot),
            dst_ptr,
            prov.clone(),
        )?;
        for (offset, register) in result_registers {
            builder.emit_store(offset, 8, dst_ptr, register, prov.clone())?;
        }
    }

    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}

/// Emit a function return for a wide (`> 64`-bit) fixed integer.
pub(crate) fn emit_wide_return(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    returned: &legalized_operations::LegalizedScalarReturn,
    value: ValueId,
    integer: ClosedIntegerType,
    cleanup_calls: &[(
        target_vocabulary::CallSiteOwner,
        legalized_operations::LegalizedScalarCall,
    )],
    builder: &mut Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let (source_slot, actual_int) = builder.resolve_wide(value).ok_or_else(invalid)?;
    if actual_int != integer {
        return Err(invalid());
    }
    let placement = source.call_plan.result.as_ref().ok_or_else(invalid)?;
    let expected_shape = calling_conventions::ValueShape::for_internal_scalar(
        semantic_vocabulary::ClosedScalarType::Integer(integer),
    )
    .ok_or_else(invalid)?;
    if placement.shape != expected_shape {
        return Err(invalid());
    }

    for (owner, call) in cleanup_calls {
        cleanup_call::emit(
            function,
            source,
            *owner,
            call,
            returned.effect,
            builder,
            environment,
        )?;
    }

    let prov = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![returned.edge],
            values: vec![value],
            work: returned.work.to_vec(),
            ..Default::default()
        },
    );
    let source_pointer = scratch_u64_reg(builder, 0)?;
    builder.emit_frame_address(
        FrameStorageSlotId::Local(source_slot),
        source_pointer,
        prov.clone(),
    )?;

    if indirect_result(placement).is_some() {
        let destination_pointer = builder.transport.result_pointer.ok_or_else(invalid)?;
        copy_words_straight_line(
            builder,
            source_pointer,
            destination_pointer,
            limbs(integer),
            &prov,
        )?;
        builder.emit(
            SelectedInstructionKind::ReturnUnit,
            builder.constraints.return_unit,
            &[],
            prov,
        )?;
    } else {
        let key = builder
            .constraints
            .return_aggregate
            .iter()
            .find(|key| {
                row(builder.catalog, **key).is_ok_and(|constraint_row| {
                    constraint_row.operands.len() == placement.locations.len()
                        && constraint_row.operands
                            .iter()
                            .zip(&placement.locations)
                            .all(|(operand, loc)| {
                                matches!(loc, ValueLocation::Register { register, .. }
                                    if operand.fixed_view.is_some()
                                        && operand.fixed_view == environment.fixed_register_view(*register))
                            })
                })
            })
            .copied()
            .ok_or_else(invalid)?;
        let mut registers = Vec::with_capacity(placement.locations.len());
        for (location_index, loc) in placement.locations.iter().enumerate() {
            let ValueLocation::Register {
                value_byte_offset, ..
            } = loc
            else {
                return Err(invalid());
            };
            let location_register = scratch_u64_reg(builder, location_index as u32 + 1)?;
            builder.emit_load64(
                *value_byte_offset,
                source_pointer,
                location_register,
                prov.clone(),
            )?;
            registers.push(location_register);
        }
        builder.emit(
            SelectedInstructionKind::ReturnAggregate {
                fragment_count: registers.len() as u8,
            },
            key,
            &registers,
            prov,
        )?;
    }

    Ok(SelectedTerminator::Return {
        instruction: builder.instructions.last().cloned().ok_or_else(invalid)?,
        psi_return_edge: returned.edge,
    })
}

/// Emit edge-copy instructions for a wide scalar block parameter transferred
/// along `edge` from `argument` to `parameter` into the currently open edge
/// preparation stream (collected by `control::successor`).
pub(crate) fn emit_edge_copy(
    edge: semantic_vocabulary::EdgeId,
    argument: ValueId,
    parameter: ValueId,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    let (source_slot, source_int) = builder.resolve_wide(argument).ok_or_else(invalid)?;
    let (destination_slot, destination_int) =
        builder.resolve_wide(parameter).ok_or_else(invalid)?;
    if source_int != destination_int {
        return Err(invalid());
    }
    let prov = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![edge],
            values: vec![argument, parameter],
            ..Default::default()
        },
    );
    let source_pointer = scratch_u64_reg(builder, 0)?;
    let destination_pointer = scratch_u64_reg(builder, 1)?;
    builder.emit_frame_address(
        FrameStorageSlotId::Local(source_slot),
        source_pointer,
        prov.clone(),
    )?;
    builder.emit_frame_address(
        FrameStorageSlotId::Local(destination_slot),
        destination_pointer,
        prov.clone(),
    )?;
    copy_words_straight_line(
        builder,
        source_pointer,
        destination_pointer,
        limbs(source_int),
        &prov,
    )
}
