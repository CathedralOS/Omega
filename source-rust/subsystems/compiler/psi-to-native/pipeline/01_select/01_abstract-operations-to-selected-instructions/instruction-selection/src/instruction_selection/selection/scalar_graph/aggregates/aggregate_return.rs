use super::super::structural_case::{frame_address_pointer, memory};
use super::super::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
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
    let (place, placement, slot) =
        if let Some((place, placement, slot)) = returned_descriptor(source, &returned.value) {
            let slot = slot.filter(|slot| {
                builder
                    .transport
                    .local_slots
                    .iter()
                    .any(|home| home.id == *slot)
            });
            (place, placement, slot)
        } else if let Some((parameter, placement)) = returned_parameter(source, &returned.value) {
            let place = parameter.semantic.place;
            let slot = selected_instructions::LocalStorageSlotId::StructuralParameter { place };
            let slot = builder
                .transport
                .local_slots
                .iter()
                .any(|home| home.id == slot)
                .then_some(slot);
            (place, placement, slot)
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
            let slot = (builder
                .transport
                .local_slots
                .iter()
                .any(|home| home.id == slot)
                || (!builder
                    .transport
                    .pointers
                    .iter()
                    .any(|(owner, _)| *owner == place)
                    && !builder
                        .transport
                        .fragments
                        .iter()
                        .any(|fragment| fragment.place == place)))
            .then_some(slot);
            (place, placement, slot)
        };
    let empty_return =
        crate::instruction_selection::selection::scalar_call_abi::empty_aggregate_placement(
            placement,
        );
    let slot = slot.filter(|_| !empty_return);
    if slot.is_some_and(|slot| {
        builder
            .transport
            .local_slots
            .iter()
            .filter(|home| {
                home.id == slot
                    && home.byte_size == placement.shape.byte_size
                    && home.alignment == placement.shape.alignment
            })
            .count()
            != 1
    }) {
        return Err(SelectedInstructionError::custody());
    }
    let pointer = if let Some(slot) = slot {
        let pointer =
            frame_address_pointer(builder, block.id, place, slot, placement.shape.byte_size)?;
        Some(pointer)
    } else {
        builder
            .transport
            .pointers
            .iter()
            .find(|(owner, _)| *owner == place)
            .map(|(_, pointer)| *pointer)
    };
    if indirect_result(placement).is_some() {
        super::super::structural::indirect_results::returned(
            function,
            source,
            block,
            returned,
            place,
            pointer.ok_or_else(|| SelectedInstructionError::custody())?,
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
    let scalar_return = builder.constraints.keys.return_aggregate.is_empty()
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
        std::slice::from_ref(&builder.constraints.keys.return_unit)
    } else if scalar_return {
        std::slice::from_ref(&builder.constraints.keys.return_i64)
    } else {
        &builder.constraints.keys.return_aggregate
    };
    let key = keys.iter().find(|key| {
        row(builder.catalog, **key).is_ok_and(|row| row.operands.len() == placement.locations.len()
            && row.operands.iter().zip(&placement.locations).all(|(operand, location)| {
                matches!(location, ValueLocation::Register { register, .. }
                    if operand.fixed_view.is_some()
                        && operand.fixed_view == if placement.shape.class == calling_conventions::ValueClass::Vector128 {
                            environment.fixed_vector128_register_view(*register)
                        } else {
                            environment.fixed_register_view(*register)
                        })
            }))
    }).copied().ok_or_else(|| SelectedInstructionError::custody())?;
    let mut registers = Vec::new();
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
            if placement.shape.class == calling_conventions::ValueClass::Vector128
                && *byte_size == 16
            {
                let load128_key = builder
                    .constraints
                    .keys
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
                registers.push(register);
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
            )?;
            registers.push(register);
        }
    } else {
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
            let expect_vector128 = placement.shape.class
                == calling_conventions::ValueClass::Vector128
                && *byte_size == 16;
            let input = builder
                .transport
                .fragments
                .iter()
                .find(|fragment| {
                    let is_vector128 =
                        builder.registers[fragment.register.0 as usize].class != builder.class;
                    fragment.place == place
                        && fragment.byte_offset == offset
                        && fragment.byte_size >= *byte_size
                        && is_vector128 == expect_vector128
                })
                .map(|fragment| fragment.register)
                .ok_or_else(|| SelectedInstructionError::custody())?;
            if placement.shape.class == calling_conventions::ValueClass::Vector128
                && *byte_size == 16
            {
                let copy_key = builder
                    .constraints
                    .keys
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
                registers.push(output);
                continue;
            }
            let output = super::super::structural::transport_register(builder, place, offset)?;
            builder.emit_copy_i64(input, output, Default::default())?;
            registers.push(output);
        }
    }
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
            if placement.shape.class == calling_conventions::ValueClass::Vector128
                && byte_size == 16
            {
                let copy_key = builder
                    .constraints
                    .keys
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
        &registers,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![returned.edge],
                work: returned.work.clone(),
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
