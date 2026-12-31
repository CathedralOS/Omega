// Lowers primitive local establishment/stores, projected scalar reads (including fragment extraction and indexed loads), address/alignment queries, and GDT/FXSAVE accesses.

use super::super::runtime_address::{
    cross_references, footprint, projection_origin, scalar_reference, scale,
};
use super::super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, SelectedMemoryAccessRole,
    VirtualRegisterId, memory,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::primitive_local_input::{
    read_geometry_parts, read_storage_codec_parts, read_storage_fragments,
};
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{LocalStorageSlotId, SelectedInstructionKind};

pub(crate) fn write(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (place, value, establishing) = match row.payload() {
        LegalizedScalarInstructionKind::EstablishPrimitiveLocal { result, value, .. } => {
            (result.place, *value, true)
        }
        LegalizedScalarInstructionKind::PrimitiveLocalStore { destination, value } => {
            (*destination, *value, false)
        }
        _ => return Err(invalid()),
    };
    let (producer, _, scalar, shape) =
        crate::instruction_selection::selection::primitive_local_input::local(source, place)
            .ok_or_else(|| invalid())?;
    if row.result.is_some() || scalar != value.scalar_type {
        return Err(invalid());
    }
    let pointer = if establishing {
        if producer != row.operation
            || builder
                .transport
                .pointers
                .iter()
                .any(|(stored, _)| *stored == place)
        {
            return Err(invalid());
        }
        let slot = LocalStorageSlotId::Structural {
            operation: producer,
            place,
        };
        builder.transport.push_structural_local_slot(
            producer,
            place,
            shape.byte_size,
            shape.alignment,
        );
        let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size, false)?;
        builder.transport.pointers.push((place, pointer));
        pointer
    } else {
        builder
            .transport
            .pointers
            .iter()
            .find(|(stored, _)| *stored == place)
            .map(|(_, pointer)| *pointer)
            .ok_or_else(|| invalid())?
    };
    if let Some((src_slot, integer)) = builder.resolve_wide(value.value) {
        if semantic_vocabulary::ClosedScalarType::Integer(integer).as_checking() != scalar {
            return Err(invalid());
        }
        return crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
            builder, row, src_slot, integer, pointer, 0,
        );
    }
    let (_, value_register, _, actual) = builder
        .resolve_or_materialize_gpr(value.value)?
        .ok_or_else(|| invalid())?;
    if actual.as_checking() != scalar {
        return Err(invalid());
    }
    let width = u8::try_from(shape.byte_size).map_err(|_| invalid())?;
    super::super::store_scalar_to_place(
        builder,
        row,
        place,
        pointer,
        0,
        width,
        value.value,
        value_register,
    )
}
pub(crate) fn read(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (place, byte_offset, pointer_slots) =
        read_geometry_parts(source, row.payload(), row.result).ok_or_else(|| invalid())?;
    let definition = row.result.ok_or_else(|| invalid())?;
    // Reading the length of a view with an empty path inspects the descriptor header
    // itself rather than dereferencing its backing data pointer.
    let observes_descriptor_home = matches!(row.payload(),
        LegalizedScalarInstructionKind::ElementViewLength { source, .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
        if source.path.is_empty());
    if observes_descriptor_home && let Some([_, length]) = builder.transport.slice_words(place) {
        let output = builder.register(
            definition.value,
            definition.definition_site,
            definition.scalar_type,
        )?;
        builder.emit_copy_i64(
            length,
            output,
            operation_provenance(row, [definition.value]),
        )?;
        return Ok(output);
    }
    if !observes_descriptor_home
        && pointer_slots.is_empty()
        && (matches!(
            row.payload(),
            LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        ) || matches!(
            row.payload(),
            LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. } if indices.is_empty()
        ))
        && let Some(spec) = builder.transport.vector_ssa.spec(place)
    {
        let chunk_offset = (byte_offset / spec.chunk_bytes) * spec.chunk_bytes;
        let offset_in_chunk = byte_offset % spec.chunk_bytes;
        if let Some(chunk_reg) =
            builder
                .transport
                .packed_vector_chunk(place, chunk_offset, spec.chunk_bytes)
        {
            let shape = calling_conventions::terminal_layout::register_storage_shape(
                definition.scalar_type,
            )
            .ok_or_else(invalid)?;
            if spec.chunk_bytes == 16
                && shape.byte_size == 8
                && matches!(
                    definition.scalar_type.as_checking(),
                    semantic_vocabulary::ScalarType::Integer(_)
                )
            {
                let direct = match offset_in_chunk {
                    0 => builder
                        .constraints
                        .packed_to_gpr64
                        .map(|key| (SelectedInstructionKind::PackedToGpr64, key)),
                    8 => builder
                        .constraints
                        .packed_high_to_gpr64
                        .map(|key| (SelectedInstructionKind::PackedHighToGpr64, key)),
                    _ => None,
                };
                if let Some((extract_kind, extract_key)) = direct {
                    let output = builder.register(
                        definition.value,
                        definition.definition_site,
                        definition.scalar_type,
                    )?;
                    builder.emit(
                        extract_kind,
                        extract_key,
                        &[chunk_reg, output],
                        operation_provenance(row, [definition.value]),
                    )?;
                    return normalize_storage_load(builder, definition, output);
                }
            }
            if spec.chunk_bytes == 16
                && let Some(lane) = constant_lane_extract(
                    builder,
                    definition.scalar_type,
                    shape.byte_size,
                    offset_in_chunk,
                )
            {
                let output = builder.register(
                    definition.value,
                    definition.definition_site,
                    definition.scalar_type,
                )?;
                builder.emit(
                    lane.kind,
                    lane.constraint,
                    &[chunk_reg, output],
                    operation_provenance(row, [definition.value]),
                )?;
                return if lane.canonical {
                    Ok(output)
                } else {
                    normalize_storage_load(builder, definition, output)
                };
            }
            if spec.chunk_bytes == 16
                && builder.environment.target().architecture == target::Architecture::Aarch64
                && matches!(shape.byte_size, 1 | 2 | 4 | 8)
                && offset_in_chunk.is_multiple_of(shape.byte_size)
                && !matches!(
                    definition.scalar_type,
                    semantic_vocabulary::ClosedScalarType::Callable(_)
                )
            {
                return Err(SelectedInstructionError::custody_because(
                    "AArch64 aligned 16-byte vector lane read fell back to stack staging",
                ));
            }
            let slot = selected_instructions::LocalStorageSlotId::Boundary {
                operation: row.operation,
            };
            let alignment = u16::try_from(spec.chunk_bytes).map_err(|_| invalid())?;
            builder
                .transport
                .local_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: spec.chunk_bytes,
                    alignment,
                    reason: selected_instructions::StackSlotReason::BoundaryStaging(row.operation),
                });
            let slot_pointer = super::super::transport_register(builder, place, 0)?;
            builder.emit_frame_address(
                selected_instructions::FrameStorageSlotId::Local(slot),
                slot_pointer,
                operation_provenance(row, []),
            )?;
            let (store_kind, store_key) = match spec.chunk_bytes {
                16 => (
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    builder.constraints.packed_store_128.ok_or_else(invalid)?,
                ),
                32 => (
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    builder.constraints.packed_store_256.ok_or_else(invalid)?,
                ),
                64 => (
                    SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
                    builder.constraints.packed_store_512.ok_or_else(invalid)?,
                ),
                _ => return Err(invalid()),
            };
            super::super::memory_at_origin(
                builder,
                selected_instructions::SelectedMemoryAccessOrigin::Operation(row.operation),
                place,
                chunk_offset,
                spec.chunk_bytes,
                selected_instructions::SelectedMemoryAccessRole::WriteLocal { slot },
            )?;
            builder.emit(
                store_kind,
                store_key,
                &[slot_pointer, chunk_reg],
                operation_provenance(row, []),
            )?;
            let output = builder.register(
                definition.value,
                definition.definition_site,
                definition.scalar_type,
            )?;
            let (load_kind, load_key) =
                crate::instruction_selection::selection::scalar_call_abi::load_transfer(
                    builder.constraints,
                    shape.byte_size,
                    offset_in_chunk,
                )
                .ok_or_else(invalid)?;
            super::super::memory_at_origin(
                builder,
                selected_instructions::SelectedMemoryAccessOrigin::Operation(row.operation),
                place,
                byte_offset,
                shape.byte_size,
                selected_instructions::SelectedMemoryAccessRole::ReadLocal { slot },
            )?;
            builder.emit(
                load_kind,
                load_key.ok_or_else(invalid)?,
                &[slot_pointer, output],
                operation_provenance(row, [definition.value]),
            )?;
            return normalize_storage_load(builder, definition, output);
        }
    }
    let (pointer, pointer_slots) = if observes_descriptor_home {
        (
            Some(super::super::place_pointer(builder, row, place, 0)?),
            pointer_slots.as_slice(),
        )
    } else {
        projection_origin(source, builder, row, place, byte_offset, &pointer_slots)?
    };
    let Some(pointer) = pointer else {
        return read_from_fragments(source, builder, row, place, byte_offset, pointer_slots);
    };
    let pointer = if matches!(row.payload(),
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { source, .. }
        if matches!(source.path.first(), Some(terminal_psi::StructuralPathSegment::Referent)))
    {
        super::super::reference::load(builder, row, place, pointer)?
    } else {
        pointer
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let indices: &[legalized_operations::LegalizedRuntimeIndexOperand] = match row.payload() {
        LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { indices, .. }
        | LegalizedScalarInstructionKind::ElementViewLength { indices, .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { indices, .. } => indices,
        _ => &[],
    };
    if !pointer_slots.last().is_some_and(|slot| slot.scalar_descriptor)
        && byte_offset == 0
        && let Some(codec) = crate::instruction_selection::selection::reference_input::uniform_block_parameter_scalar_codec(
            source,
            place,
        )
        && matches!(codec.byte_size(), 1 | 2 | 4 | 8)
        && runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())
            == Some(codec)
    {
        let address = super::super::runtime_address::scalar_reference_address(
            builder, row, place, pointer,
        )?;
        let output = builder.register(
            definition.value,
            definition.definition_site,
            definition.scalar_type,
        )?;
        let (kind, key) = crate::instruction_selection::selection::scalar_call_abi::load_transfer(
            builder.constraints,
            u32::from(codec.byte_size()),
            0,
        )
        .ok_or_else(invalid)?;
        builder.emit(
            kind,
            key.ok_or_else(invalid)?,
            &[address, output],
            operation_provenance(row, [definition.value]),
        )?;
        return normalize_storage_load(builder, definition, output);
    }
    if let Some((address, codec)) =
        scalar_reference(source, builder, row, place, pointer, indices, pointer_slots)?
    {
        if byte_offset != 0 {
            return Err(invalid());
        }
        return super::super::encoded_scalar::read(builder, row, place, address, codec);
    }
    let (pointer, leaf_index) =
        cross_references(builder, row, place, pointer, indices, pointer_slots)?;
    let indices = &indices[leaf_index..];
    if let Some(fragments) = read_storage_fragments(source, row.payload()) {
        let pointer = scale(builder, row, place, byte_offset, pointer, indices)?;
        return super::super::fragmented_scalar::read(
            builder,
            row,
            super::super::fragmented_scalar::StorageTarget::place(place, pointer, indices),
            byte_offset,
            fragments,
        );
    }
    let codec =
        read_storage_codec_parts(source, row.payload(), row.result).ok_or_else(|| invalid())?;
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())
            .ok_or_else(|| invalid())?;
    if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
        let pointer = scale(builder, row, place, byte_offset, pointer, indices)?;
        let address = super::super::encoded_scalar::backing_address(
            builder,
            row,
            place,
            pointer,
            byte_offset,
        )?;
        let codec = super::super::encoded_scalar::constant_codec(builder, row, place, codec)?;
        return super::super::encoded_scalar::read(builder, row, place, address, codec);
    }
    let shape =
        calling_conventions::terminal_layout::register_storage_shape(definition.scalar_type)
            .ok_or_else(|| invalid())?;
    if builder.scaled_loads
        && let Some((last, outer)) = indices.split_last()
        && last.stride == shape.byte_size
        && let Some(kind) = match shape.byte_size {
            1 => Some(SelectedInstructionKind::Load8Indexed),
            2 => Some(SelectedInstructionKind::Load16Indexed),
            4 => Some(SelectedInstructionKind::Load32Indexed),
            8 => Some(SelectedInstructionKind::Load64Indexed),
            _ => None,
        }
    {
        let base = scale(builder, row, place, byte_offset, pointer, outer)?;
        let base =
            super::super::encoded_scalar::backing_address(builder, row, place, base, byte_offset)?;
        let mut provenance = operation_provenance(
            row,
            indices
                .iter()
                .map(|index| index.operand.value)
                .chain([definition.value])
                .collect::<Vec<_>>(),
        );
        provenance.extend_obligations([last.obligation]);
        let index = super::super::runtime_address::index_register(
            builder,
            place,
            byte_offset,
            last,
            &provenance,
        )?;
        let output = builder.register(
            definition.value,
            definition.definition_site,
            definition.scalar_type,
        )?;
        footprint(
            builder,
            row,
            place,
            byte_offset,
            shape.byte_size,
            indices,
            super::super::runtime_address::Written::None,
        )?;
        let key = if shape.byte_size == 1 {
            builder.constraints.load8_indexed
        } else {
            builder.constraints.scaled_indexed_load
        };
        builder.emit(
            kind,
            key.ok_or_else(invalid)?,
            &[base, index, output],
            provenance,
        )?;
        return normalize_storage_load(builder, definition, output);
    }
    let pointer = scale(builder, row, place, byte_offset, pointer, indices)?;
    let (pointer, displacement) =
        super::super::memory_pointer(builder, row, place, pointer, byte_offset, shape.byte_size)?;
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let (instruction, constraint) =
        load_transfer(builder.constraints, shape.byte_size, displacement).ok_or_else(invalid)?;
    footprint(
        builder,
        row,
        place,
        byte_offset,
        shape.byte_size,
        indices,
        super::super::runtime_address::Written::None,
    )?;
    builder.emit(
        instruction,
        constraint.ok_or_else(|| invalid())?,
        &[pointer, output],
        operation_provenance(
            row,
            indices
                .iter()
                .map(|index| index.operand.value)
                .chain([definition.value])
                .collect::<Vec<_>>(),
        ),
    )?;
    normalize_storage_load(builder, definition, output)
}

fn read_from_fragments(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: semantic_vocabulary::PlaceId,
    byte_offset: u32,
    pointer_slots: &[crate::instruction_selection::structural_inputs::structural_reference_input::PointerSlot],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let eligible_read = match row.payload() {
        LegalizedScalarInstructionKind::StructuralScalarFieldRead {
            source: argument,
            case: None,
            ..
        } => argument.place == place && argument.path.is_empty(),
        LegalizedScalarInstructionKind::PrimitiveScalarRead {
            source: source_place,
            indices,
            ..
        } => *source_place == place && indices.is_empty(),
        _ => false,
    };
    if !pointer_slots.is_empty() || !eligible_read {
        return Err(invalid());
    }
    let definition = row.result.ok_or_else(invalid)?;
    if read_storage_fragments(source, row.payload()).is_some() {
        return Err(invalid());
    }
    let codec = read_storage_codec_parts(source, row.payload(), row.result).ok_or_else(invalid)?;
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())
            .ok_or_else(invalid)?;
    if codec != canonical || !matches!(codec.byte_size(), 1 | 2 | 4 | 8) {
        return Err(invalid());
    }
    let shape =
        calling_conventions::terminal_layout::register_storage_shape(definition.scalar_type)
            .ok_or_else(invalid)?;
    if shape.byte_size != u32::from(codec.byte_size()) {
        return Err(invalid());
    }
    let fragment = builder
        .transport
        .fragments
        .iter()
        .find(|fragment| {
            fragment.place == place
                && fragment.byte_offset <= byte_offset
                && byte_offset.checked_add(shape.byte_size).is_some_and(|end| {
                    end <= fragment.byte_offset.saturating_add(fragment.byte_size)
                })
        })
        .copied()
        .ok_or_else(invalid)?;
    let rel_bytes = byte_offset - fragment.byte_offset;
    let needs_extract = builder.registers[fragment.register.0 as usize].class != builder.class
        && fragment.byte_size == 16
        && rel_bytes / 8 == (rel_bytes + shape.byte_size - 1) / 8;
    let shift_bytes = if needs_extract {
        rel_bytes & 7
    } else {
        rel_bytes
    };
    let needs_shift = shift_bytes != 0;
    let needs_mask = shape.byte_size != 8 && shift_bytes + shape.byte_size != 8;
    let direct_result = !needs_storage_load_normalization(definition.scalar_type);
    let word_register = if needs_extract {
        let (extract_kind, extract_key) = if rel_bytes < 8 {
            (
                selected_instructions::SelectedInstructionKind::PackedToGpr64,
                builder.constraints.packed_to_gpr64.ok_or_else(invalid)?,
            )
        } else {
            (
                selected_instructions::SelectedInstructionKind::PackedHighToGpr64,
                builder
                    .constraints
                    .packed_high_to_gpr64
                    .ok_or_else(invalid)?,
            )
        };
        if direct_result && !needs_shift && !needs_mask {
            let output = builder.register(
                definition.value,
                definition.definition_site,
                definition.scalar_type,
            )?;
            let provenance = operation_provenance(row, [definition.value]);
            builder.emit(
                extract_kind,
                extract_key,
                &[fragment.register, output],
                provenance,
            )?;
            return Ok(output);
        }
        let half = super::super::transport_register(
            builder,
            place,
            fragment.byte_offset + (rel_bytes & !7),
        )?;
        let extract_prov = super::super::provenance_for(builder, row);
        builder.emit(
            extract_kind,
            extract_key,
            &[fragment.register, half],
            extract_prov,
        )?;
        half
    } else {
        fragment.register
    };
    let shifted = if !needs_shift {
        word_register
    } else if direct_result && !needs_mask {
        return super::super::fragmented_scalar::shift_into(
            builder,
            row,
            place,
            word_register,
            u64::from(shift_bytes) * 8,
            false,
            Some(definition),
        );
    } else {
        super::super::fragmented_scalar::shift(
            builder,
            row,
            place,
            word_register,
            u64::from(shift_bytes) * 8,
            false,
        )?
    };
    let bits = if !needs_mask {
        shifted
    } else if direct_result {
        return super::super::fragmented_scalar::mask_low_bits_into(
            builder,
            row,
            place,
            shifted,
            u64::from(shape.byte_size) * 8,
            Some(definition),
        );
    } else {
        super::super::fragmented_scalar::mask_low_bits(
            builder,
            row,
            place,
            shifted,
            u64::from(shape.byte_size) * 8,
        )?
    };
    if !direct_result {
        if row.ownership.is_empty() {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder.pending_provenance.extend_values([definition.value]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().copied());
            return normalize_storage_load(builder, definition, bits);
        }
    } else if row.ownership.is_empty()
        && let Some(reg) = builder.registers.get(bits.0 as usize)
        && reg.class == builder.class
        && reg.entry_fixed_view.is_none()
    {
        let same_carrier_type = reg.scalar_type == definition.scalar_type.as_checking();
        if (same_carrier_type
            && builder
                .conversion_alias_plan
                .can_alias_same_type(definition.value))
            || builder.conversion_alias_plan.can_alias(definition.value)
        {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder.pending_provenance.extend_values([definition.value]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().copied());
            return Ok(bits);
        }
    }
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let provenance = operation_provenance(row, [definition.value]);
    builder.emit_copy_i64(bits, output, provenance)?;
    normalize_storage_load(builder, definition, output)
}

/// A register-to-register read of one constant lane from a 128-bit
/// register-resident `VectorSsaPlan` chunk.
struct ConstantLaneExtract {
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    /// The extract already yields the canonical 64-bit carrier (`smov` of a
    /// signed lane of the same width), so no storage-load normalization follows.
    canonical: bool,
}

/// Chooses an AArch64 `umov` / `smov` lane extract for a scalar read at
/// `offset_in_chunk` of a 16-byte vector chunk, replacing the per-read
/// 128-bit stack spill and narrow reload (a store-to-load forwarding stall on
/// every lane). `None` keeps the staged-slot path: other architectures, lane
/// widths other than 1, 2, 4, or 8 bytes, unaligned or straddling offsets, and
/// callable values all refuse here.
fn constant_lane_extract(
    builder: &Builder<'_>,
    scalar: semantic_vocabulary::ClosedScalarType,
    lane_bytes: u32,
    offset_in_chunk: u32,
) -> Option<ConstantLaneExtract> {
    if builder.environment.target().architecture != target::Architecture::Aarch64 {
        return None;
    }
    let constraint = builder.constraints.packed_to_gpr64?;
    if !matches!(lane_bytes, 1 | 2 | 4 | 8)
        || !offset_in_chunk.is_multiple_of(lane_bytes)
        || offset_in_chunk.checked_add(lane_bytes)? > 16
    {
        return None;
    }
    let sign_extend = match scalar {
        semantic_vocabulary::ClosedScalarType::Integer(integer) => {
            lane_bytes < 8
                && integer.sign() == IntegerSign::Signed
                && u32::from(integer.bits()) == lane_bytes * 8
        }
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_) => false,
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | semantic_vocabulary::ClosedScalarType::Callable(_) => return None,
    };
    Some(ConstantLaneExtract {
        kind: SelectedInstructionKind::PackedLaneToGpr {
            lane_bytes: u8::try_from(lane_bytes).ok()?,
            lane_index: u8::try_from(offset_in_chunk / lane_bytes).ok()?,
            sign_extend,
        },
        constraint,
        canonical: sign_extend,
    })
}

fn needs_storage_load_normalization(scalar: semantic_vocabulary::ClosedScalarType) -> bool {
    // A Boolean load must not alias the raw byte, even for register fragments.
    if matches!(
        scalar,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
    ) {
        return true;
    }
    // Signed sub-64-bit integers need sign-extension after an unsigned load, and
    // non-byte-aligned bit widths need masking to their exact semantic width.
    matches!(scalar, semantic_vocabulary::ClosedScalarType::Integer(integer)
        if integer.bits() < 64 && (integer.sign() == IntegerSign::Signed || !integer.bits().is_multiple_of(8)))
}

pub(crate) fn normalize_storage_load(
    builder: &mut Builder<'_>,
    definition: legalized_operations::LegalizedValueDefinition,
    output: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let scalar = definition.scalar_type;
    if !needs_storage_load_normalization(scalar) {
        return Ok(output);
    }
    if let semantic_vocabulary::ClosedScalarType::BooleanBits(width) = scalar {
        let provenance =
            crate::instruction_selection::selection::construction::scalar_graph::value_provenance(
                definition.value,
            );
        // Shift padding out of the register. The nonzero test needs only
        // the value bits, so there is no need to shift them back.
        let payload = if !width.bits().is_multiple_of(8) {
            let shift = 64u16.checked_sub(width.bits()).ok_or_else(invalid)?;
            let shifted = builder.register(definition.value, definition.definition_site, scalar)?;
            builder.emit(
                super::super::SelectedInstructionKind::ShiftLeftI64Immediate { shift: shift as u8 },
                builder.constraints.extend_integer_word,
                &[output, shifted],
                provenance.clone(),
            )?;
            shifted
        } else {
            output
        };
        return builder.emit_nonzero_boolean(payload, definition, provenance);
    }
    let normalized = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let (kind, key) =
        crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
            scalar,
            builder.constraints,
        );
    builder.emit(
        kind,
        key,
        &[output, normalized],
        crate::instruction_selection::selection::construction::scalar_graph::value_provenance(
            definition.value,
        ),
    )?;
    Ok(normalized)
}

pub(crate) fn address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ObserveStorageLocation {
        query,
        source: place,
        path,
        ..
    } = row.payload()
    else {
        return Err(invalid());
    };
    let address = projected_address(source, builder, row)?;
    let result = row.result.ok_or_else(invalid)?;
    let observed = match query {
        terminal_psi::StorageLocationQuery::Address => address,
        terminal_psi::StorageLocationQuery::Alignment => {
            // Setting the limit bit caps the least-set-bit result at the
            // declared region alignment, independent of incidental placement.
            // A less aligned projected address keeps its true smaller result.
            let root =
                crate::instruction_selection::selection::reference_input::root_type(source, *place)
                    .ok_or_else(invalid)?;
            let limit = source
                .geometry()
                .location_alignment_limit(root, path)
                .ok_or_else(invalid)?;
            let top = super::super::fragmented_scalar::constant(builder, row, *place, limit)?;
            let address = super::super::fragmented_scalar::binary(
                builder,
                row,
                *place,
                SelectedInstructionKind::BitwiseOrI64,
                address,
                top,
            )?;
            let zero = super::super::fragmented_scalar::constant(builder, row, *place, 0)?;
            let negative = super::super::fragmented_scalar::binary(
                builder,
                row,
                *place,
                SelectedInstructionKind::WrappingSubtractI64,
                zero,
                address,
            )?;
            super::super::fragmented_scalar::binary(
                builder,
                row,
                *place,
                SelectedInstructionKind::BitwiseAndI64,
                address,
                negative,
            )?
        }
    };
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    let copy_prov = super::super::provenance_for(builder, row);
    builder.emit_copy_i64(observed, output, copy_prov)?;
    Ok(output)
}

fn projected_address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (place, byte_offset, slots) = read_geometry_parts(source, row.payload(), row.result)
        .ok_or_else(|| {
            SelectedInstructionError::custody_because(
                "storage address lost its checked referent geometry",
            )
        })?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let indices = match row.payload() {
        LegalizedScalarInstructionKind::ObserveStorageLocation { indices, .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { indices, .. }
        | LegalizedScalarInstructionKind::FxState { indices, .. } => indices,
        _ => return Err(invalid()),
    };
    resolve_projected_address(source, builder, row, place, byte_offset, indices, &slots)
}

pub(crate) fn borrowed_storage_address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    argument: &terminal_psi::StructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<(VirtualRegisterId, u32), SelectedInstructionError> {
    source.structural.as_ref().ok_or_else(invalid)?;
    let root =
        crate::instruction_selection::selection::reference_input::root_type(source, argument.place)
            .ok_or_else(invalid)?;
    let geometry =
        crate::instruction_selection::structural_inputs::structural_reference_input::storage_address_geometry(
            root,
            &argument.path,
            source.geometry(),
        )
        .ok_or_else(invalid)?;
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) {
        return Err(invalid());
    }
    let address = resolve_projected_address(
        source,
        builder,
        row,
        argument.place,
        geometry.byte_offset,
        indices,
        &geometry.pointer_slots,
    )?;
    Ok((address, geometry.byte_offset))
}

fn resolve_projected_address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: semantic_vocabulary::PlaceId,
    byte_offset: u32,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    slots: &[crate::instruction_selection::structural_inputs::structural_reference_input::PointerSlot],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (pointer, slots) = projection_origin(source, builder, row, place, byte_offset, slots)?;
    let pointer = match pointer {
        Some(pointer) => pointer,
        None => super::super::place_pointer(builder, row, place, 0)?,
    };
    let address = if let Some((address, _)) =
        scalar_reference(source, builder, row, place, pointer, indices, slots)?
    {
        if byte_offset != 0 {
            return Err(invalid());
        }
        address
    } else {
        let (pointer, leaf) = cross_references(builder, row, place, pointer, indices, slots)?;
        let pointer = scale(builder, row, place, byte_offset, pointer, &indices[leaf..])?;
        super::super::encoded_scalar::backing_address(builder, row, place, pointer, byte_offset)?
    };
    Ok(address)
}

pub(crate) fn global_descriptor_table(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<bool, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let Some((operation, place, key, byte_count, role)) = (match *row.payload() {
        LegalizedScalarInstructionKind::GlobalDescriptorTable {
            operation,
            source: place,
            ..
        } => {
            let key = builder
                .constraints
                .global_descriptor_table
                .ok_or_else(invalid)?;
            let role = match operation {
                terminal_psi::GlobalDescriptorTableOperation::Store => {
                    SelectedMemoryAccessRole::WritePlace
                }
                terminal_psi::GlobalDescriptorTableOperation::Load => {
                    SelectedMemoryAccessRole::ReadPlace
                }
            };
            Some((
                terminal_psi::RegisterOperation::GlobalDescriptorTable(operation),
                place,
                key,
                10,
                role,
            ))
        }
        LegalizedScalarInstructionKind::FxState {
            operation,
            source: place,
            ..
        } => {
            let key = match operation {
                terminal_psi::FxStateOperation::Save => builder.constraints.fx_state_save,
                terminal_psi::FxStateOperation::Restore => builder.constraints.fx_state_restore,
            }
            .ok_or_else(invalid)?;
            let role = match operation {
                terminal_psi::FxStateOperation::Save => SelectedMemoryAccessRole::WritePlace,
                terminal_psi::FxStateOperation::Restore => SelectedMemoryAccessRole::ReadPlace,
            };
            Some((
                terminal_psi::RegisterOperation::FxState(operation),
                place,
                key,
                512,
                role,
            ))
        }
        _ => None,
    }) else {
        return Ok(false);
    };
    if row.result.is_some() {
        return Err(invalid());
    }
    let address = projected_address(source, builder, row)?;
    let (_, offset, _) =
        read_geometry_parts(source, row.payload(), row.result).ok_or_else(invalid)?;
    memory(builder, row, place, offset, byte_count, role)?;
    let access_prov = super::super::provenance_for(builder, row);
    builder.emit(
        selected_instructions::SelectedInstructionKind::RegisterAccess { operation },
        key,
        &[address],
        access_prov,
    )?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::{
        execute, targets, with_builder,
    };
    use legalized_operations::LegalizedValueDefinition;
    use operation_evidence::provenance::ValueDefinitionSite;
    use semantic_vocabulary::{ClosedScalarType, ValueId};

    #[test]
    fn boolean_storage_loads_ignore_padding_without_changing_the_source() {
        for target in targets() {
            with_builder(target, |builder, _| {
                let definition = LegalizedValueDefinition {
                    value: ValueId::new(1).unwrap(),
                    definition_site: ValueDefinitionSite::FunctionParameter(0),
                    scalar_type: ClosedScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::new(9).unwrap(),
                    ),
                };
                let raw = builder
                    .register(
                        definition.value,
                        definition.definition_site,
                        definition.scalar_type,
                    )
                    .unwrap();
                let truth = super::normalize_storage_load(builder, definition, raw).unwrap();
                let mut registers = vec![0; builder.registers.len() + 1];
                for bits in [0u64, 0x100, 0xfe00, 0xfe01, 0xffff] {
                    registers[raw.0 as usize] = bits;
                    execute(&builder.instructions, &mut registers, &mut []);
                    assert_eq!(registers[truth.0 as usize], u64::from(bits & 0x1ff != 0));
                    assert_eq!(registers[raw.0 as usize], bits);
                }
            });
        }
    }

    #[test]
    fn boolean_storage_loads_preserve_the_byte_and_materialize_truth() {
        for target in targets() {
            with_builder(target, |builder, _| {
                let definition = LegalizedValueDefinition {
                    value: ValueId::new(1).unwrap(),
                    definition_site: ValueDefinitionSite::FunctionParameter(0),
                    scalar_type: ClosedScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                };
                let raw = builder
                    .register(
                        definition.value,
                        definition.definition_site,
                        definition.scalar_type,
                    )
                    .unwrap();
                let truth = super::normalize_storage_load(builder, definition, raw).unwrap();
                assert_ne!(raw, truth);
                let mut registers = vec![0; builder.registers.len() + 1];
                for bits in u8::MIN..=u8::MAX {
                    registers[raw.0 as usize] = u64::from(bits);
                    registers[truth.0 as usize] = u64::MAX;
                    execute(&builder.instructions, &mut registers, &mut []);
                    assert_eq!(registers[truth.0 as usize], u64::from(bits != 0));
                    assert_eq!(registers[raw.0 as usize], u64::from(bits));
                }
            });
        }
    }
}
