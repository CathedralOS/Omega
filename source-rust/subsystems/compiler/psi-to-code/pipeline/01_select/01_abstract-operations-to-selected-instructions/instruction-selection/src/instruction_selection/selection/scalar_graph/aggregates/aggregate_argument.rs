// Marshals owned structural and descriptor call arguments into outgoing ABI
// registers, stack slots, or indirect value-copy buffers.

use super::super::{Builder, ValueLocation, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::{
    empty_aggregate_placement, outgoing_float_transfer, owned_value_shape,
};
use selected_instructions::{FrameStorageSlotId, LocalStorageSlotId, SelectedMemoryAccessRole};

pub(crate) fn argument(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl super::super::call_arguments::InvocationArgumentSource,
    argument_index: usize,
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    builder: &mut Builder<'_>,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    let place = semantic.place;
    let candidate_slot = match target.source {
        target_vocabulary::TargetStructuralArgumentSource::StructuralHome { psi_operation } => {
            Some(LocalStorageSlotId::Structural {
                operation: psi_operation,
                place,
            })
        }
        target_vocabulary::TargetStructuralArgumentSource::BlockParameter { block, place } => {
            Some(LocalStorageSlotId::StructuralBlockParameter { block, place })
        }
        target_vocabulary::TargetStructuralArgumentSource::Placement(_) => None,
        target_vocabulary::TargetStructuralArgumentSource::EstablishedPrimitiveLocal { .. }
        | target_vocabulary::TargetStructuralArgumentSource::EstablishedByteView { .. }
        | target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView { .. } => {
            return Err(SelectedInstructionError::custody());
        }
    };
    if empty_aggregate_placement(&target.destination) && target.shape == target.destination.shape {
        return Ok(Vec::new());
    }
    if target.shape.byte_size != target.destination.shape.byte_size
        || target.shape.alignment != target.destination.shape.alignment
        || !crate::instruction_selection::selection::aggregate_result_input::owned_argument_placement(
            &target.destination,
        )
    {
        return Err(SelectedInstructionError::custody());
    }
    let slot = candidate_slot.filter(|slot| {
        builder
            .transport
            .local_slots
            .iter()
            .any(|home| home.id == *slot)
            || (!builder
                .transport
                .pointers
                .iter()
                .any(|(owner, _)| *owner == place)
                && !builder
                    .transport
                    .fragments
                    .iter()
                    .any(|fragment| fragment.place == place)
                && !builder.transport.has_packed_vector(place))
    });
    let block = crate::instruction_selection::selection::scalar_call_abi::input_site::use_cut(
        source,
        operation.invocation_site(),
    )
    .ok_or_else(SelectedInstructionError::custody)?
    .0;
    let pointer = if let Some(slot) = slot {
        let root_shape = owned_value_shape(source, target.root_structural_type)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        let storage_shape =
            crate::instruction_selection::selection::activation_storage_input::local_shape(
                source, slot, root_shape,
            )
            .ok_or_else(SelectedInstructionError::custody)?;
        if builder
            .transport
            .local_slots
            .iter()
            .filter(|home| {
                home.id == slot
                    && home.byte_size == storage_shape.byte_size
                    && home.alignment == storage_shape.alignment
            })
            .count()
            != 1
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = super::super::structural_case::frame_address_pointer(
            builder,
            block,
            place,
            slot,
            root_shape.byte_size,
        )?;
        Some(pointer)
    } else {
        builder
            .transport
            .pointers
            .iter()
            .find(|(owner, _)| *owner == place)
            .map(|(_, pointer)| *pointer)
    };
    let pointer = if indices.is_empty() {
        pointer
    } else {
        Some(super::super::structural::runtime_address::scale(
            builder,
            operation,
            place,
            target.source_byte_offset,
            pointer.ok_or_else(SelectedInstructionError::custody)?,
            indices,
        )?)
    };
    transport(
        operation,
        argument_index,
        target,
        indices,
        pointer,
        0,
        None,
        block,
        builder,
    )
}

pub(crate) fn transport(
    operation: &impl super::super::call_arguments::InvocationArgumentSource,
    argument_index: usize,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    pointer: Option<VirtualRegisterId>,
    pointer_byte_offset: u32,
    descriptor_words: Option<[VirtualRegisterId; 2]>,
    block: semantic_vocabulary::BlockId,
    builder: &mut Builder<'_>,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    let place = target.place;
    let indirect =
        crate::instruction_selection::selection::aggregate_result_input::indirect_argument(
            &target.destination,
        );
    let outgoing_plan = operation
        .invocation_call_plan()
        .ok_or_else(SelectedInstructionError::custody)?;
    let mut stack_base: Option<u32> = None;
    let mut stack_max_end: Option<u32> = None;
    let mut stack_end_overflow = false;
    let mut stack_max_alignment: Option<u16> = None;
    for location in &target.destination.locations {
        if let ValueLocation::Stack {
            stack_byte_offset,
            byte_size,
            alignment,
            ..
        } = *location
        {
            stack_base = Some(
                stack_base.map_or(stack_byte_offset, |current| current.min(stack_byte_offset)),
            );
            if let Some(end) = stack_byte_offset.checked_add(byte_size) {
                stack_max_end = Some(stack_max_end.map_or(end, |current| current.max(end)));
            } else {
                stack_end_overflow = true;
            }
            stack_max_alignment =
                Some(stack_max_alignment.map_or(alignment, |current| current.max(alignment)));
        }
    }
    let outgoing_offset = indirect.map(|(_, offset)| offset).or(stack_base);
    let outgoing = if let Some(stack_byte_offset) = outgoing_offset {
        let byte_size = if indirect.is_some() {
            target.shape.byte_size
        } else if stack_end_overflow {
            return Err(SelectedInstructionError::custody());
        } else {
            stack_max_end
                .and_then(|end| end.checked_sub(stack_byte_offset))
                .ok_or_else(SelectedInstructionError::custody)?
        };
        let slot = selected_instructions::OutgoingArgumentSlotId {
            invocation_site: operation.invocation_site(),
            argument_index: argument_index
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
            role: if indirect.is_some() {
                selected_instructions::OutgoingArgumentSlotRole::ValueCopy
            } else {
                selected_instructions::OutgoingArgumentSlotRole::Argument
            },
        };
        if builder.transport.contains_outgoing_slot(slot) {
            return Err(SelectedInstructionError::custody());
        }
        let alignment = stack_max_alignment.unwrap_or(target.shape.alignment);
        // Win64 requires indirect by-value aggregate copies to be at least
        // 16-byte aligned in the caller frame.
        let alignment = if indirect.is_some()
            && outgoing_plan.policy == calling_conventions::CallingPolicy::MicrosoftX64
        {
            alignment.max(16)
        } else {
            alignment
        };
        builder
            .transport
            .push_outgoing_slot(selected_instructions::SelectedOutgoingArgumentSlot {
                id: slot,
                byte_size,
                alignment,
                abi_stack_byte_offset: stack_byte_offset,
            });
        let address = super::super::structural_case::register(builder, place, 0, 64, false)?;
        super::super::structural::memory_at_origin(
            builder,
            super::super::call_arguments::invocation_memory_origin(operation),
            place,
            0,
            byte_size,
            SelectedMemoryAccessRole::AddressOutgoing { slot },
        )?;
        builder.emit_frame_address(
            FrameStorageSlotId::Outgoing(slot),
            address,
            Default::default(),
        )?;
        Some((slot, address))
    } else {
        None
    };
    let mut registers = Vec::new();
    let copy_bytes_stack_key =
        (outgoing.is_some() && pointer.is_some() && descriptor_words.is_none())
            .then_some(builder.constraints.copy_bytes)
            .flatten();
    let vector256_stack_keys = (builder.allow_vector128_copy
        && outgoing.is_some()
        && pointer.is_some()
        && descriptor_words.is_none()
        && crate::instruction_selection::selection::extent_copy::allows_x86_vector256_copy(
            builder.environment.target().architecture,
            builder.x86_deployment_features,
        ))
    .then(|| {
        Some((
            builder.constraints.packed_load_256?,
            builder.constraints.packed_store_256?,
        ))
    })
    .flatten();
    let vector128_stack_keys = (builder.allow_vector128_copy
        && outgoing.is_some()
        && pointer.is_some()
        && descriptor_words.is_none()
        && matches!(
            builder.environment.target().architecture,
            target::Architecture::Aarch64 | target::Architecture::X86_64
        ))
    .then(|| {
        Some((
            builder.constraints.packed_load_128?,
            builder.constraints.packed_store_128?,
        ))
    })
    .flatten();
    // Tier contiguous stack copies from bulk `CopyBytes` (above
    // `INLINE_MAX_BYTES`) down through 32-byte, 16-byte, and <= 8-byte chunks.
    let push_stack_chunks = |out: &mut Vec<(u32, u32, Option<_>, Option<u32>)>,
                             value_base: u32,
                             stack_base_off: u32,
                             byte_size: u32|
     -> Result<(), SelectedInstructionError> {
        if byte_size > crate::instruction_selection::selection::extent_copy::INLINE_MAX_BYTES
            && copy_bytes_stack_key.is_some()
        {
            out.push((value_base, byte_size, None, Some(stack_base_off)));
            return Ok(());
        }
        let mut offset = 0_u32;
        let use_vec =
            byte_size >= crate::instruction_selection::selection::extent_copy::VECTOR128_MIN_BYTES;
        if use_vec && vector256_stack_keys.is_some() {
            while offset + 32 <= byte_size {
                out.push((
                    value_base
                        .checked_add(offset)
                        .ok_or_else(SelectedInstructionError::custody)?,
                    32_u32,
                    None,
                    Some(
                        stack_base_off
                            .checked_add(offset)
                            .ok_or_else(SelectedInstructionError::custody)?,
                    ),
                ));
                offset += 32;
            }
        }
        if use_vec && vector128_stack_keys.is_some() {
            while offset + 16 <= byte_size {
                out.push((
                    value_base
                        .checked_add(offset)
                        .ok_or_else(SelectedInstructionError::custody)?,
                    16_u32,
                    None,
                    Some(
                        stack_base_off
                            .checked_add(offset)
                            .ok_or_else(SelectedInstructionError::custody)?,
                    ),
                ));
                offset += 16;
            }
        }
        while offset < byte_size {
            let width = (byte_size - offset).min(8);
            out.push((
                value_base
                    .checked_add(offset)
                    .ok_or_else(SelectedInstructionError::custody)?,
                width,
                None,
                Some(
                    stack_base_off
                        .checked_add(offset)
                        .ok_or_else(SelectedInstructionError::custody)?,
                ),
            ));
            offset += width;
        }
        Ok(())
    };
    let fragments = if indirect.is_some() {
        let mut indirect_fragments = Vec::new();
        push_stack_chunks(&mut indirect_fragments, 0, 0, target.shape.byte_size)?;
        indirect_fragments
    } else {
        let mut loc_fragments = Vec::new();
        let mut pending_stack: Option<(u32, u32, u32)> = None;
        for location in &target.destination.locations {
            match location {
                ValueLocation::Register {
                    register,
                    value_byte_offset,
                    byte_size,
                } => {
                    if let Some((v_base, s_base, len)) = pending_stack.take() {
                        push_stack_chunks(&mut loc_fragments, v_base, s_base, len)?;
                    }
                    loc_fragments.push((*value_byte_offset, *byte_size, Some(*register), None));
                }
                ValueLocation::Stack {
                    value_byte_offset,
                    byte_size,
                    stack_byte_offset,
                    ..
                } => {
                    let stack_offset = stack_byte_offset
                        .checked_sub(stack_base.ok_or_else(SelectedInstructionError::custody)?)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    // Coalesce stack locations that are contiguous in both the
                    // source value and outgoing stack slot so wide vector or
                    // bulk copies can cover them in fewer instructions.
                    if let Some((v_base, s_base, len)) = pending_stack
                        && v_base.checked_add(len) == Some(*value_byte_offset)
                        && s_base.checked_add(len) == Some(stack_offset)
                    {
                        pending_stack = Some((
                            v_base,
                            s_base,
                            len.checked_add(*byte_size)
                                .ok_or_else(SelectedInstructionError::custody)?,
                        ));
                    } else {
                        if let Some((v_base, s_base, len)) = pending_stack.take() {
                            push_stack_chunks(&mut loc_fragments, v_base, s_base, len)?;
                        }
                        pending_stack = Some((*value_byte_offset, stack_offset, *byte_size));
                    }
                }
                _ => return Err(SelectedInstructionError::custody()),
            }
        }
        if let Some((v_base, s_base, len)) = pending_stack {
            push_stack_chunks(&mut loc_fragments, v_base, s_base, len)?;
        }
        loc_fragments
    };
    for (value_byte_offset, byte_size, register, stack_offset) in fragments {
        let offset = value_byte_offset;
        let source_offset = target
            .source_byte_offset
            .checked_add(offset)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        if byte_size > crate::instruction_selection::selection::extent_copy::INLINE_MAX_BYTES
            && let Some(copy_bytes_key) = copy_bytes_stack_key
            && let Some(base_ptr) = pointer.filter(|_| descriptor_words.is_none())
            && let Some(stack_offset) = stack_offset
        {
            let pointer_offset = source_offset
                .checked_sub(pointer_byte_offset)
                .ok_or_else(SelectedInstructionError::custody)?;
            let source_pointer = if pointer_offset == 0 {
                base_ptr
            } else {
                let shifted =
                    super::super::structural::transport_register(builder, place, source_offset)?;
                builder.emit_address_offset(
                    pointer_offset,
                    base_ptr,
                    shifted,
                    Default::default(),
                )?;
                shifted
            };
            let (slot, out_address) = outgoing.ok_or_else(SelectedInstructionError::custody)?;
            let destination_pointer = if stack_offset == 0 {
                out_address
            } else {
                let shifted =
                    super::super::structural::transport_register(builder, place, stack_offset)?;
                builder.emit_address_offset(
                    stack_offset,
                    out_address,
                    shifted,
                    Default::default(),
                )?;
                shifted
            };
            let count = super::super::structural::transport_register(builder, place, 0)?;
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte_size)),
                count,
                Default::default(),
            )?;
            let instruction = selected_instructions::SelectedInstructionId(
                builder
                    .instructions
                    .len()
                    .try_into()
                    .map_err(|_| SelectedInstructionError::custody())?,
            );
            let operands = crate::instruction_selection::selection::extent_copy::bulk_operands(
                instruction,
                [source_pointer, destination_pointer, count],
                copy_bytes_key,
                builder.catalog,
                &mut builder.registers,
            )?;
            if indices.is_empty() {
                super::super::structural_case::memory(
                    builder,
                    block,
                    place,
                    source_offset,
                    byte_size,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
            } else {
                super::super::structural::runtime_address::footprint(
                    builder,
                    operation,
                    place,
                    source_offset,
                    byte_size,
                    indices,
                    super::super::structural::runtime_address::Written::None,
                )?;
            }
            super::super::structural::memory_at_origin(
                builder,
                super::super::call_arguments::invocation_memory_origin(operation),
                place,
                stack_offset,
                byte_size,
                SelectedMemoryAccessRole::WriteOutgoing { slot },
            )?;
            builder.emit(
                selected_instructions::SelectedInstructionKind::CopyBytes,
                copy_bytes_key,
                &operands,
                Default::default(),
            )?;
            continue;
        }
        let prepared_pointer = if let Some(pointer) = pointer.filter(|_| descriptor_words.is_none())
        {
            let pointer_offset = source_offset
                .checked_sub(pointer_byte_offset)
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let pointer_provenance = super::super::structural::provenance_for(builder, operation);
            let (pointer, displacement) = super::super::structural::displaced_memory_pointer(
                builder,
                place,
                pointer,
                pointer_offset,
                byte_size,
                pointer_provenance,
            )?;
            Some((pointer, displacement))
        } else {
            None
        };
        if byte_size == 16
            && target.destination.shape.class == calling_conventions::ValueClass::Vector128
            && stack_offset.is_none()
            && register.is_some()
        {
            if let Some((source_pointer, src_disp)) = prepared_pointer {
                let load128_key = builder
                    .constraints
                    .packed_load_128
                    .ok_or_else(|| SelectedInstructionError::custody())?;
                let value =
                    super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                        builder,
                        load128_key,
                        place,
                        source_offset,
                    )?;
                if indices.is_empty() {
                    super::super::structural_case::memory(
                        builder,
                        block,
                        place,
                        source_offset,
                        16,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                } else {
                    super::super::structural::runtime_address::footprint(
                        builder,
                        operation,
                        place,
                        source_offset,
                        16,
                        indices,
                        super::super::structural::runtime_address::Written::None,
                    )?;
                }
                builder.emit(
                    selected_instructions::SelectedInstructionKind::PackedLoad128 {
                        byte_offset: src_disp,
                    },
                    load128_key,
                    &[source_pointer, value],
                    Default::default(),
                )?;
                registers.push(value);
                continue;
            }
            let input = builder
                .transport
                .fragments
                .iter()
                .find(|fragment| {
                    fragment.place == place
                        && fragment.byte_offset == source_offset
                        && fragment.byte_size == 16
                        && builder.registers[fragment.register.0 as usize].class != builder.class
                })
                .map(|fragment| fragment.register)
                .or_else(|| {
                    builder
                        .transport
                        .packed_vector_chunk(place, source_offset, 16)
                })
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let copy_key = builder
                .constraints
                .packed_copy_128_reg
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let output =
                super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                    builder, copy_key, place, offset,
                )?;
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedCopy128Reg,
                copy_key,
                &[input, output],
                Default::default(),
            )?;
            registers.push(output);
            continue;
        }
        if byte_size == 32
            && let Some((load256_key, store256_key)) = vector256_stack_keys
            && let Some((source_pointer, src_disp)) = prepared_pointer
            && let Some(stack_offset) = stack_offset
        {
            let value =
                super::super::structural::views_and_bytes::byte_copy::vector256_transport_register(
                    builder,
                    load256_key,
                    place,
                    source_offset,
                )?;
            if indices.is_empty() {
                super::super::structural_case::memory(
                    builder,
                    block,
                    place,
                    source_offset,
                    32,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
            } else {
                super::super::structural::runtime_address::footprint(
                    builder,
                    operation,
                    place,
                    source_offset,
                    32,
                    indices,
                    super::super::structural::runtime_address::Written::None,
                )?;
            }
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedLoad256 {
                    byte_offset: src_disp,
                },
                load256_key,
                &[source_pointer, value],
                Default::default(),
            )?;
            let (slot, address) = outgoing.ok_or_else(|| SelectedInstructionError::custody())?;
            let pointer_provenance = super::super::structural::provenance_for(builder, operation);
            let (address, destination_disp) = super::super::structural::displaced_memory_pointer(
                builder,
                place,
                address,
                stack_offset,
                32,
                pointer_provenance,
            )?;
            super::super::structural::memory_at_origin(
                builder,
                super::super::call_arguments::invocation_memory_origin(operation),
                place,
                stack_offset,
                32,
                SelectedMemoryAccessRole::WriteOutgoing { slot },
            )?;
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedStore256 {
                    byte_offset: destination_disp,
                },
                store256_key,
                &[address, value],
                Default::default(),
            )?;
            continue;
        }
        if byte_size == 16
            && let Some((load128_key, store128_key)) = vector128_stack_keys
            && let Some((source_pointer, src_disp)) = prepared_pointer
            && let Some(stack_offset) = stack_offset
        {
            let value =
                super::super::structural::views_and_bytes::byte_copy::vector128_transport_register(
                    builder,
                    load128_key,
                    place,
                    source_offset,
                )?;
            if indices.is_empty() {
                super::super::structural_case::memory(
                    builder,
                    block,
                    place,
                    source_offset,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
            } else {
                super::super::structural::runtime_address::footprint(
                    builder,
                    operation,
                    place,
                    source_offset,
                    16,
                    indices,
                    super::super::structural::runtime_address::Written::None,
                )?;
            }
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedLoad128 {
                    byte_offset: src_disp,
                },
                load128_key,
                &[source_pointer, value],
                Default::default(),
            )?;
            let (slot, address) = outgoing.ok_or_else(|| SelectedInstructionError::custody())?;
            let pointer_provenance = super::super::structural::provenance_for(builder, operation);
            let (address, destination_disp) = super::super::structural::displaced_memory_pointer(
                builder,
                place,
                address,
                stack_offset,
                16,
                pointer_provenance,
            )?;
            super::super::structural::memory_at_origin(
                builder,
                super::super::call_arguments::invocation_memory_origin(operation),
                place,
                stack_offset,
                16,
                SelectedMemoryAccessRole::WriteOutgoing { slot },
            )?;
            builder.emit(
                selected_instructions::SelectedInstructionKind::PackedStore128 {
                    byte_offset: destination_disp,
                },
                store128_key,
                &[address, value],
                Default::default(),
            )?;
            continue;
        }
        let output = super::super::structural_case::register(builder, place, offset, 64, false)?;
        if let Some(words) = descriptor_words {
            if byte_size != 8 || !matches!(value_byte_offset, 0 | 8) {
                return Err(SelectedInstructionError::custody());
            }
            builder.emit_copy_i64(
                words[(value_byte_offset / 8) as usize],
                output,
                Default::default(),
            )?;
        } else if let Some((pointer, displacement)) = prepared_pointer {
            if indices.is_empty() {
                super::super::structural_case::memory(
                    builder,
                    block,
                    place,
                    source_offset,
                    byte_size,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
            } else {
                super::super::structural::runtime_address::footprint(
                    builder,
                    operation,
                    place,
                    source_offset,
                    byte_size,
                    indices,
                    super::super::structural::runtime_address::Written::None,
                )?;
            }
            super::super::aggregate_memory::load(
                builder,
                pointer,
                output,
                displacement,
                byte_size,
                Default::default(),
            )?;
        } else {
            let (position, input) = builder
                .transport
                .fragments
                .iter()
                .find(|fragment| {
                    fragment.place == place
                        && builder.registers[fragment.register.0 as usize].class == builder.class
                        && fragment.byte_offset <= source_offset
                        && source_offset.checked_add(byte_size).is_some_and(|end| {
                            end <= fragment.byte_offset.saturating_add(fragment.byte_size)
                        })
                })
                .map(|fragment| (fragment.byte_offset, fragment.register))
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let shift_bytes = source_offset - position;
            if shift_bytes == 0 {
                builder.emit_copy_i64(input, output, Default::default())?;
            } else {
                let count =
                    super::super::structural_case::register(builder, place, offset, 64, false)?;
                let shift_provenance = super::super::structural::provenance_for(builder, operation);
                builder.emit_materialize_i64(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(shift_bytes * 8)),
                    count,
                    shift_provenance.clone(),
                )?;
                let shifted =
                    super::super::structural_case::register(builder, place, offset, 64, false)?;
                builder.emit_integer(
                    selected_instructions::SelectedInstructionKind::WrappingShiftRightU64,
                    builder.constraints.shift_i64,
                    &[input, count, shifted],
                    shift_provenance.clone(),
                )?;
                let mask =
                    super::super::structural_case::register(builder, place, offset, 64, false)?;
                builder.emit_materialize_i64(
                    semantic_vocabulary::IntegerValue::Unsigned(
                        (1_u128 << (u128::from(byte_size) * 8)) - 1,
                    ),
                    mask,
                    shift_provenance.clone(),
                )?;
                builder.emit(
                    selected_instructions::SelectedInstructionKind::BitwiseAndI64,
                    builder.constraints.subtract_i64,
                    &[shifted, mask, output],
                    shift_provenance,
                )?;
            }
        }
        if let Some(stack_offset) = stack_offset {
            let (slot, address) = outgoing.ok_or_else(|| SelectedInstructionError::custody())?;
            let pointer_provenance = super::super::structural::provenance_for(builder, operation);
            let (address, displacement) = super::super::structural::displaced_memory_pointer(
                builder,
                place,
                address,
                stack_offset,
                byte_size,
                pointer_provenance,
            )?;
            super::super::structural::memory_at_origin(
                builder,
                super::super::call_arguments::invocation_memory_origin(operation),
                place,
                stack_offset,
                byte_size,
                SelectedMemoryAccessRole::WriteOutgoing { slot },
            )?;
            super::super::aggregate_memory::store(
                builder,
                address,
                output,
                displacement,
                byte_size,
                Default::default(),
            )?;
        } else {
            let register = register.ok_or_else(|| SelectedInstructionError::custody())?;
            registers.push(argument_register(
                builder, place, offset, byte_size, register, output,
            )?);
        }
    }
    if let Some((pointer_location, _)) = indirect {
        let (_, address) = outgoing.ok_or_else(|| SelectedInstructionError::custody())?;
        match pointer_location {
            calling_conventions::IndirectPointerLocation::Register(_) => registers.push(address),
            calling_conventions::IndirectPointerLocation::Stack {
                stack_byte_offset,
                alignment,
            } => {
                let slot = selected_instructions::OutgoingArgumentSlotId {
                    invocation_site: operation.invocation_site(),
                    argument_index: argument_index
                        .try_into()
                        .map_err(|_| SelectedInstructionError::custody())?,
                    role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                };
                if builder
                    .transport
                    .slots
                    .iter()
                    .any(|existing| existing.id == slot)
                {
                    return Err(SelectedInstructionError::custody());
                }
                builder
                    .transport
                    .slots
                    .push(selected_instructions::SelectedOutgoingArgumentSlot {
                        id: slot,
                        byte_size: 8,
                        alignment,
                        abi_stack_byte_offset: stack_byte_offset,
                    });
                super::super::structural::memory_at_origin(
                    builder,
                    super::super::call_arguments::invocation_memory_origin(operation),
                    place,
                    0,
                    8,
                    SelectedMemoryAccessRole::WriteOutgoing { slot },
                )?;
                builder.emit_store64(
                    FrameStorageSlotId::Outgoing(slot),
                    0,
                    address,
                    Default::default(),
                )?;
            }
        }
    }
    Ok(registers)
}

// Move a 4- or 8-byte aggregate fragment from a GPR into an FP/SIMD register
// when the calling convention assigns that fragment to `v*` or `xmm*`.
fn argument_register(
    builder: &mut Builder<'_>,
    place: semantic_vocabulary::PlaceId,
    byte_offset: u32,
    byte_size: u32,
    register: calling_conventions::MachineRegister,
    input: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if !matches!(
        register,
        calling_conventions::MachineRegister::Aarch64V(_)
            | calling_conventions::MachineRegister::X86Xmm(_)
    ) {
        return Ok(input);
    }
    let format = match byte_size {
        4 => semantic_vocabulary::IeeeFloatFormat::Binary32,
        8 => semantic_vocabulary::IeeeFloatFormat::Binary64,
        _ => return Err(SelectedInstructionError::custody()),
    };
    let (kind, key) = outgoing_float_transfer(
        semantic_vocabulary::ScalarType::IeeeFloat(format),
        builder.constraints,
    )
    .ok_or_else(|| SelectedInstructionError::custody())?;
    let output = super::super::structural_case::register(builder, place, byte_offset, 64, false)?;
    builder.registers[output.0 as usize].class = super::super::row(builder.catalog, key)?
        .operands
        .get(1)
        .ok_or_else(|| SelectedInstructionError::custody())?
        .class;
    builder.emit(kind, key, &[input, output], Default::default())?;
    Ok(output)
}
