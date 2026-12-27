// Lowers aggregate and descriptor `Return` terminators by materializing return
// fragments, running return-edge cleanup calls, and emitting the ABI return.

use super::super::structural_case::{frame_address_pointer, memory};
use super::super::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::aggregate_result_input::{
    indirect_result, returned_descriptor, returned_parameter,
};
use crate::instruction_selection::selection::construction::scalar_graph::row;
use selected_instructions::SelectedMemoryAccessRole;
use selected_instructions::SelectedTerminator;

pub(crate) fn build(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &legalized_operations::LegalizedScalarBlock,
    returned: &legalized_operations::LegalizedScalarReturn,
    builder: &mut Builder<'_>,
    cleanup_calls: &[(
        target_vocabulary::CallSiteOwner,
        legalized_operations::LegalizedScalarCall,
    )],
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let (place, placement, candidate_slot, require_backing_when_missing) =
        if let Some((place, placement, slot)) = returned_descriptor(source, &returned.value) {
            (place, placement, slot, false)
        } else if let Some((parameter, placement)) = returned_parameter(source, &returned.value) {
            let place = parameter.semantic.place;
            let slot = selected_instructions::LocalStorageSlotId::StructuralParameter { place };
            (place, placement, Some(slot), false)
        } else {
            let (slot, placement) =
                crate::instruction_selection::selection::aggregate_result_input::returned(
                    source,
                    &returned.value,
                )
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let place = slot
                .structural_place()
                .ok_or_else(|| SelectedInstructionError::custody())?;
            (place, placement, Some(slot), true)
        };
    let empty_return =
        crate::instruction_selection::selection::scalar_call_abi::empty_aggregate_placement(
            placement,
        );
    let pointer = if empty_return {
        None
    } else {
        let mut resolved_slot = None;
        let mut resolved_pointer = None;
        if let Some(slot) = candidate_slot {
            let mut has_id = false;
            let mut matching_shape_count = 0usize;
            for home in &builder.transport.local_slots {
                if home.id == slot {
                    has_id = true;
                    if home.byte_size == placement.shape.byte_size
                        && home.alignment == placement.shape.alignment
                    {
                        matching_shape_count += 1;
                    }
                }
            }
            if has_id {
                if matching_shape_count != 1 {
                    return Err(SelectedInstructionError::custody());
                }
                resolved_slot = Some(slot);
            } else if require_backing_when_missing {
                resolved_pointer = builder
                    .transport
                    .pointers
                    .iter()
                    .find(|(owner, _)| *owner == place)
                    .map(|(_, pointer)| *pointer);
                if resolved_pointer.is_none()
                    && !builder.transport.has_packed_vector(place)
                    && !builder
                        .transport
                        .fragments
                        .iter()
                        .any(|fragment| fragment.place == place)
                {
                    return Err(SelectedInstructionError::custody());
                }
            }
        }
        if let Some(slot) = resolved_slot {
            let pointer =
                frame_address_pointer(builder, block.id, place, slot, placement.shape.byte_size)?;
            Some(pointer)
        } else if let Some(pointer) = resolved_pointer {
            Some(pointer)
        } else if !require_backing_when_missing {
            builder
                .transport
                .pointers
                .iter()
                .find(|(owner, _)| *owner == place)
                .map(|(_, pointer)| *pointer)
        } else {
            None
        }
    };
    if !empty_return && indirect_result(placement).is_some() {
        super::super::structural::indirect_results::returned(
            function,
            source,
            block,
            returned,
            place,
            pointer,
            placement,
            builder,
            cleanup_calls,
            environment,
        )?;
        return Ok(SelectedTerminator::Return {
            instruction: builder
                .instructions
                .last()
                .cloned()
                .ok_or_else(|| SelectedInstructionError::custody())?,
            psi_return_edge: returned.edge,
        });
    }
    let scalar_return = !empty_return
        && builder.constraints.return_aggregate.is_empty()
        && matches!(
            placement.locations.as_slice(),
            [ValueLocation::Register {
                value_byte_offset: 0,
                byte_size: 8,
                ..
            }]
        )
        && placement.shape == calling_conventions::ValueShape::integer(8, 8);
    let keys = if empty_return {
        std::slice::from_ref(&builder.constraints.return_unit)
    } else if scalar_return {
        std::slice::from_ref(&builder.constraints.return_i64)
    } else {
        &builder.constraints.return_aggregate
    };
    let is_vector128 = placement.shape.class == calling_conventions::ValueClass::Vector128;
    let key =
        keys.iter()
            .find(|key| {
                row(builder.catalog, **key).is_ok_and(|row| {
                    row.operands.len() == placement.locations.len()
                        && row.operands.iter().zip(&placement.locations).all(
                            |(operand, location)| {
                                matches!(location, ValueLocation::Register { register, .. }
                                if operand.fixed_view.is_some()
                                    && operand.fixed_view == if is_vector128 {
                                        environment.fixed_vector128_register_view(*register)
                                    } else {
                                        environment.fixed_register_view(*register)
                                    })
                            },
                        )
                })
            })
            .copied()
            .ok_or_else(|| SelectedInstructionError::custody())?;
    // Keep up to 4 return fragment registers inline to avoid a heap allocation
    // for ordinary ABI returns; spill to `overflow_registers` only beyond 4.
    let mut inline_registers = [VirtualRegisterId(0); 4];
    let mut inline_len = 0usize;
    let mut overflow_registers = Vec::new();
    let mut push_register = |register: VirtualRegisterId| {
        if overflow_registers.is_empty() && inline_len < inline_registers.len() {
            inline_registers[inline_len] = register;
            inline_len += 1;
        } else {
            if overflow_registers.is_empty() {
                overflow_registers.reserve(placement.locations.len());
                overflow_registers.extend_from_slice(&inline_registers[..inline_len]);
            }
            overflow_registers.push(register);
        }
    };
    if let Some(pointer) = pointer {
        for location in &placement.locations {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            let offset = *value_byte_offset;
            let (pointer, displacement) = super::super::structural::displaced_memory_pointer(
                builder,
                place,
                pointer,
                offset,
                *byte_size,
                Default::default(),
            )?;
            if is_vector128 && *byte_size == 16 {
                let load128_key = builder
                    .constraints
                    .packed_load_128
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                let register =
                    super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                        builder,
                        load128_key,
                        place,
                        offset,
                    )?;
                memory(
                    builder,
                    block.id,
                    place,
                    offset,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 {
                        byte_offset: displacement,
                    },
                    load128_key,
                    &[pointer, register],
                    Default::default(),
                )?;
                push_register(register);
                continue;
            }
            let register =
                super::super::structural_case::register(builder, place, offset, 64, false)?;
            memory(
                builder,
                block.id,
                place,
                offset,
                *byte_size,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            super::super::aggregate_memory::load(
                builder,
                pointer,
                register,
                displacement,
                *byte_size,
                Default::default(),
            )?;
            push_register(register);
        }
    } else if !empty_return {
        for location in &placement.locations {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = location
            else {
                return Err(SelectedInstructionError::custody());
            };
            let offset = *value_byte_offset;
            let expect_vector128 = is_vector128 && *byte_size == 16;
            let direct_input = builder
                .transport
                .fragments
                .iter()
                .find(|fragment| {
                    let fragment_is_vector128 =
                        builder.registers[fragment.register.0 as usize].class != builder.class;
                    fragment.place == place
                        && fragment.byte_offset == offset
                        && fragment.byte_size >= *byte_size
                        && fragment_is_vector128 == expect_vector128
                })
                .map(|fragment| fragment.register)
                .or_else(|| {
                    expect_vector128
                        .then(|| builder.transport.packed_vector_chunk(place, offset, 16))
                        .flatten()
                });
            if let Some(input) = direct_input {
                if expect_vector128 {
                    let copy_key = builder
                        .constraints
                        .packed_copy_128_reg
                        .ok_or_else(|| SelectedInstructionError::custody())?;
                    let output =
                        super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                            builder, copy_key, place, offset,
                        )?;
                    builder.emit(
                        SelectedInstructionKind::PackedCopy128Reg,
                        copy_key,
                        &[input, output],
                        Default::default(),
                    )?;
                    push_register(output);
                    continue;
                }
                let output = super::super::structural::transport_register(builder, place, offset)?;
                builder.emit_copy_i64(input, output, Default::default())?;
                push_register(output);
                continue;
            }
            if !expect_vector128
                && *byte_size == 8
                && offset % 8 == 0
                && let Some(vec_reg) =
                    builder
                        .transport
                        .packed_vector_chunk(place, offset & !15, 16)
            {
                let (kind, key) = if offset % 16 == 0 {
                    (
                        SelectedInstructionKind::PackedToGpr64,
                        builder
                            .constraints
                            .packed_to_gpr64
                            .ok_or_else(|| SelectedInstructionError::custody())?,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedHighToGpr64,
                        builder
                            .constraints
                            .packed_high_to_gpr64
                            .ok_or_else(|| SelectedInstructionError::custody())?,
                    )
                };
                let output = super::super::structural::transport_register(builder, place, offset)?;
                builder.emit(kind, key, &[vec_reg, output], Default::default())?;
                push_register(output);
                continue;
            }
            return Err(SelectedInstructionError::custody());
        }
    }
    drop(push_register);
    for (owner, call) in cleanup_calls {
        super::super::cleanup_call::emit(
            function,
            source,
            *owner,
            call,
            returned.effect,
            builder,
            environment,
        )?;
    }

    let registers: &mut [VirtualRegisterId] = if overflow_registers.is_empty() {
        &mut inline_registers[..inline_len]
    } else {
        &mut overflow_registers
    };
    // Refresh return fragments into fresh virtual registers after cleanup calls
    // so the return instruction's fixed-register constraints are not clobbered.
    if !cleanup_calls.is_empty() {
        for (index, register) in registers.iter_mut().enumerate() {
            let ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } = placement.locations[index]
            else {
                return Err(SelectedInstructionError::custody());
            };
            if is_vector128 && byte_size == 16 {
                let copy_key = builder
                    .constraints
                    .packed_copy_128_reg
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                let output =
                    super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                        builder,
                        copy_key,
                        place,
                        value_byte_offset,
                    )?;
                builder.emit(
                    SelectedInstructionKind::PackedCopy128Reg,
                    copy_key,
                    &[*register, output],
                    Default::default(),
                )?;
                *register = output;
                continue;
            }
            let output =
                super::super::structural::transport_register(builder, place, value_byte_offset)?;
            builder.emit_copy_i64(*register, output, Default::default())?;
            *register = output;
        }
    }
    builder.emit(
        if empty_return {
            SelectedInstructionKind::ReturnUnit
        } else if scalar_return {
            SelectedInstructionKind::ReturnScalar
        } else {
            SelectedInstructionKind::ReturnAggregate {
                fragment_count: registers.len() as u8,
            }
        },
        key,
        registers,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![returned.edge],
                work: returned.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    Ok(SelectedTerminator::Return {
        instruction: builder
            .instructions
            .last()
            .cloned()
            .ok_or_else(|| SelectedInstructionError::custody())?,
        psi_return_edge: returned.edge,
    })
}
