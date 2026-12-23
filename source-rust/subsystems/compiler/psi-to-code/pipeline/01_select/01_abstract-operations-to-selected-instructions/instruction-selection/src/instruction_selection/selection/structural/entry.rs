// Function-entry structural parameter lowering: binds x86-64 hardware interrupt frames,
// incoming stack/register fragments, indirect pointers, and retained owned parameter homes.

use super::{
    Builder, IndirectPointerLocation, IntegerSign, IntegerType, PlaceId, ScalarType,
    SelectedInstructionProvenance, StructuralAccess, ValueLocation, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::aggregate_result_input::{
    inline_argument_fragments, parameter_homes,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::structural_inputs::structural_unit_input::{
    accepts_graph, owned_indirect_pointer, parameter_views,
};

pub(crate) fn entry(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let Some(signature) = &source.structural else {
        if hardware_entry == Some(terminal_psi::AssemblyHardwareEntry::IdtErrorCode) {
            return Err(SelectedInstructionError::unsupported_shape(function));
        }
        return Ok(());
    };
    if let Some(hardware_entry) = hardware_entry {
        if environment.target().architecture != target::Architecture::X86_64 {
            return Err(SelectedInstructionError::unsupported_shape(function));
        }
        builder.transport.parameter_homes = vec![false; signature.parameters.len()];
        let expected_frame_bytes = hardware_entry.hardware_frame_bytes();
        let mut saw_frame = false;
        let mut saw_ack = false;
        for parameter in &signature.parameters {
            let place = parameter.semantic.place;
            let used = crate::instruction_selection::selection::parameter_use::referent_used(
                source, place,
            );
            let is_frame = matches!(
                parameter.semantic.access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            ) && expected_frame_bytes > 0
                && parameter.target.shape.byte_size == expected_frame_bytes;
            let is_unused_linear_opaque = parameter.semantic.access == StructuralAccess::Owned
                && parameter.semantic.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                && !used;
            if is_frame && !saw_frame && !saw_ack {
                saw_frame = true;
                if used {
                    let pointer = transport_register(builder, place, 0)?;
                    builder.emit_frame_address(
                        selected_instructions::FrameStorageSlotId::ActivationBase,
                        pointer,
                        SelectedInstructionProvenance::default(),
                    )?;
                    builder.transport.pointers.push((place, pointer));
                }
            } else if is_unused_linear_opaque && !saw_ack {
                saw_ack = true;
            } else {
                return Err(SelectedInstructionError::unsupported_shape(function));
            }
        }
        if hardware_entry == terminal_psi::AssemblyHardwareEntry::IdtErrorCode && !saw_frame {
            return Err(SelectedInstructionError::unsupported_shape(function));
        }
        return Ok(());
    }
    let parameters = parameter_views(signature);
    if !accepts_graph(&source.call_plan, &parameters, source.geometry()) {
        return Err(SelectedInstructionError::unsupported_shape(function));
    }
    builder.transport.parameter_homes = parameter_homes(source, signature);
    for (parameter_index, parameter) in signature.parameters.iter().enumerate() {
        let place = parameter.semantic.place;
        let owned_pointer =
            owned_indirect_pointer(&parameter.semantic, &parameter.target.placement);
        if parameter.semantic.access == StructuralAccess::Owned
            && owned_pointer.is_none()
            && !inline_argument_fragments(&parameter.target.placement)
        {
            return Err(invalid());
        }
        let direct_slice = parameter.target.shape != parameter.target.placement.shape;
        if (parameter.semantic.access == StructuralAccess::Owned || direct_slice)
            && inline_argument_fragments(&parameter.target.placement)
        {
            if let Some(ValueLocation::Stack {
                stack_byte_offset: base,
                ..
            }) = parameter.target.placement.locations.first()
            {
                let native_parameter = source
                    .parameters
                    .len()
                    .checked_add(parameter_index)
                    .ok_or_else(|| invalid())?;
                if source.call_plan.parameters.get(native_parameter)
                    != Some(&parameter.target.placement)
                {
                    return Err(invalid());
                }
                let address = transport_register(builder, place, 0)?;
                builder.emit_frame_address(
                    selected_instructions::FrameStorageSlotId::Incoming {
                        parameter_index: native_parameter.try_into().map_err(|_| invalid())?,
                        abi_stack_byte_offset: *base,
                    },
                    address,
                    Default::default(),
                )?;
                for location in &parameter.target.placement.locations {
                    let ValueLocation::Stack {
                        stack_byte_offset,
                        value_byte_offset,
                        ..
                    } = location
                    else {
                        return Err(invalid());
                    };
                    let offset = *value_byte_offset;
                    if stack_byte_offset.checked_sub(*base) != Some(offset) {
                        return Err(invalid());
                    }
                }
                builder.transport.pointers.push((place, address));
                retain_parameter_home(source, parameter, builder)?;
                continue;
            }
            let fragment_start = builder.transport.fragments.len();
            for location in &parameter.target.placement.locations {
                let ValueLocation::Register {
                    register,
                    value_byte_offset,
                    byte_size,
                } = location
                else {
                    return Err(invalid());
                };
                if parameter.target.placement.shape.class
                    == calling_conventions::ValueClass::Vector128
                    && *value_byte_offset == 0
                    && *byte_size == 16
                {
                    let fixed = environment
                        .fixed_vector128_register_view(*register)
                        .ok_or_else(|| invalid())?;
                    let copy_key = builder
                        .constraints
                        .packed_copy_128_reg
                        .ok_or_else(|| invalid())?;
                    let vec128_class =
                        crate::instruction_selection::selection::construction::scalar_graph::row(
                            builder.catalog,
                            copy_key,
                        )?
                        .operands
                        .get(1)
                        .ok_or_else(|| invalid())?
                        .class;
                    let input = fixed_vector128_input_register(
                        builder,
                        place,
                        parameter_index,
                        fixed,
                        vec128_class,
                    )?;
                    let output = super::views_and_bytes::byte_copy::vector128_transport_register(
                        builder, copy_key, place, 0,
                    )?;
                    builder.emit(
                        selected_instructions::SelectedInstructionKind::PackedCopy128Reg,
                        copy_key,
                        &[input, output],
                        SelectedInstructionProvenance::default(),
                    )?;
                    if builder.transport.vector_ssa.spec(place).is_some() {
                        builder.transport.push_packed_vector(place, 0, 16, output);
                    } else {
                        builder.transport.fragments.push(super::TransportFragment {
                            place,
                            byte_offset: 0,
                            byte_size: 16,
                            register: output,
                        });
                    }
                    continue;
                }
                let fixed = environment
                    .fixed_register_view(*register)
                    .ok_or_else(|| invalid())?;
                let input = fixed_input_register(builder, place, parameter_index, fixed)?;
                let offset = *value_byte_offset;
                let output = transport_register(builder, place, offset)?;
                builder.emit_copy_i64(input, output, SelectedInstructionProvenance::default())?;
                builder.transport.fragments.push(super::TransportFragment {
                    place,
                    byte_offset: offset,
                    byte_size: *byte_size,
                    register: output,
                });
            }
            if direct_slice && !builder.transport.parameter_homes[parameter_index] {
                let [data, length] = &builder.transport.fragments[fragment_start..] else {
                    return Err(invalid());
                };
                if (
                    data.byte_offset,
                    data.byte_size,
                    length.byte_offset,
                    length.byte_size,
                ) != (0, 8, 8, 8)
                {
                    return Err(invalid());
                }
                builder
                    .transport
                    .direct_slices
                    .push((place, [data.register, length.register]));
                builder.transport.fragments.truncate(fragment_start);
            } else if builder.transport.vector_ssa.spec(place).is_none() {
                retain_parameter_home(source, parameter, builder)?;
            }
            continue;
        }
        let used =
            crate::instruction_selection::selection::parameter_use::referent_used(source, place);
        if owned_pointer.is_none() && !used {
            continue;
        }
        let stack_pointer_offset = match owned_pointer {
            Some(IndirectPointerLocation::Stack {
                stack_byte_offset, ..
            }) => Some(stack_byte_offset),
            _ => crate::instruction_selection::structural_inputs::structural_reference_input::stack_pointer_offset(
                &parameter.target.placement,
            ),
        };
        if let Some(abi_stack_byte_offset) = stack_pointer_offset {
            let native_parameter = source
                .parameters
                .len()
                .checked_add(parameter_index)
                .ok_or_else(|| invalid())?;
            let address = transport_register(builder, place, 0)?;
            builder.emit_frame_address(
                selected_instructions::FrameStorageSlotId::Incoming {
                    parameter_index: native_parameter.try_into().map_err(|_| invalid())?,
                    abi_stack_byte_offset,
                },
                address,
                SelectedInstructionProvenance::default(),
            )?;
            let pointer = transport_register(builder, place, 0)?;
            builder.emit_load64(
                0,
                address,
                pointer,
                SelectedInstructionProvenance::default(),
            )?;
            builder.transport.pointers.push((place, pointer));
            if parameter.semantic.access == StructuralAccess::Owned {
                retain_parameter_home(source, parameter, builder)?;
            }
            continue;
        }
        let pointer = match parameter.target.placement.locations.as_slice() {
            [
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(pointer),
                    ..
                },
            ] => pointer,
            [
                ValueLocation::Register {
                    register,
                    value_byte_offset: 0,
                    byte_size: 8,
                },
            ] if matches!(
                parameter.semantic.access,
                StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            ) =>
            {
                register
            }
            _ => return Err(invalid()),
        };
        let fixed = environment
            .fixed_register_view(*pointer)
            .ok_or_else(|| invalid())?;
        let input = fixed_input_register(builder, place, parameter_index, fixed)?;
        let output = transport_register(builder, place, 0)?;
        builder.emit_copy_i64(input, output, SelectedInstructionProvenance::default())?;
        builder.transport.pointers.push((place, output));
        if parameter.semantic.access == StructuralAccess::Owned {
            retain_parameter_home(source, parameter, builder)?;
        }
    }
    Ok(())
}

fn fixed_input_register(
    builder: &mut Builder<'_>,
    place: PlaceId,
    parameter_index: usize,
    fixed: register_model::RegisterViewId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let input = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| invalid())?);
    builder.registers.push(VirtualRegister {
        id: input,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?,
        ),
        class: builder.class,
        origin: VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: Some(fixed),
    });
    Ok(input)
}

fn fixed_vector128_input_register(
    builder: &mut Builder<'_>,
    place: PlaceId,
    parameter_index: usize,
    fixed: register_model::RegisterViewId,
    class: register_model::RegisterClassId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let input = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| invalid())?);
    builder.registers.push(VirtualRegister {
        id: input,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 128).map_err(|_| invalid())?,
        ),
        class,
        origin: VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: Some(fixed),
    });
    Ok(input)
}

// Copies an incoming owned structural parameter into a dedicated local stack slot when
// `parameter_homes` marks it as needing a stable addressable/mutable home in the function body.
fn retain_parameter_home(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    parameter: &legalized_operations::LegalizedCallUnitParameter,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let place = parameter.semantic.place;
    if !builder.transport.parameter_homes[parameter.semantic.position as usize] {
        return Ok(());
    }
    let shape = parameter.target.shape;
    let slot = selected_instructions::LocalStorageSlotId::StructuralParameter { place };
    builder
        .transport
        .local_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: shape.byte_size.max(1),
            alignment: shape.alignment,
            reason: selected_instructions::StackSlotReason::StructuralParameterHome(place),
        });
    let pointer = transport_register(builder, place, 0)?;
    crate::instruction_selection::selection::construction::scalar_graph::structural_case::memory(
        builder,
        source.entry_block,
        place,
        0,
        shape.byte_size.max(1),
        selected_instructions::SelectedMemoryAccessRole::AddressLocal { slot },
    )?;
    builder.emit_local_frame_address(slot, pointer, Default::default())?;
    if let Some(position) = builder
        .transport
        .pointers
        .iter()
        .position(|(stored, _)| *stored == place)
    {
        let incoming = builder.transport.pointers.remove(position).1;
        super::byte_copy::copy(
            builder,
            selected_instructions::SelectedMemoryAccessOrigin::Block(source.entry_block),
            Default::default(),
            super::byte_copy::CopyEnd {
                place,
                pointer: incoming,
                byte_offset: 0,
                elements: &[],
            },
            super::byte_copy::CopyEnd {
                place,
                pointer,
                byte_offset: 0,
                elements: &[],
            },
            shape.byte_size,
        )?;
        builder.transport.pointers.push((place, pointer));
        return Ok(());
    }
    for location in &parameter.target.placement.locations {
        let (offset, width) = match location {
            calling_conventions::register_or_stack_pair_pattern!(
                value_byte_offset,
                byte_size,
                ..
            ) => ((*value_byte_offset), *byte_size),
            _ => return Err(invalid()),
        };
        let value = builder
            .transport
            .fragments
            .iter()
            .find(|fragment| fragment.place == place && fragment.byte_offset == offset)
            .map(|fragment| fragment.register)
            .ok_or_else(|| invalid())?;
        if parameter.target.placement.shape.class == calling_conventions::ValueClass::Vector128
            && offset == 0
            && width == 16
        {
            let store128_key = builder
                .constraints
                .packed_store_128
                .ok_or_else(|| invalid())?;
            crate::instruction_selection::selection::construction::scalar_graph::structural_case::memory(
                builder,
                source.entry_block,
                place,
                0,
                16,
                selected_instructions::SelectedMemoryAccessRole::WritePlace,
            )?;
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                &[pointer, value],
                Default::default(),
            )?;
            continue;
        }
        store_home_range(builder, source, place, pointer, offset, width, value)?;
    }
    builder.transport.pointers.push((place, pointer));
    Ok(())
}

fn store_home_range(
    builder: &mut Builder<'_>,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: semantic_vocabulary::PlaceId,
    home: VirtualRegisterId,
    offset: u32,
    width: u32,
    value: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    let (destination, displacement) =
        super::displaced_memory_pointer(builder, place, home, offset, width, Default::default())?;
    crate::instruction_selection::selection::construction::scalar_graph::structural_case::memory(
        builder,
        source.entry_block,
        place,
        offset,
        width,
        selected_instructions::SelectedMemoryAccessRole::WritePlace,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::aggregate_memory::store(
        builder,
        destination,
        value,
        displacement,
        width,
        Default::default(),
    )
}
