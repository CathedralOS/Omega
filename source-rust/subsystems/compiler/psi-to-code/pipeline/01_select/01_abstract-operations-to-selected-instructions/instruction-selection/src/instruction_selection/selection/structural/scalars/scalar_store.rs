// Lowers structural scalar field stores and write-only primitive stores into direct, encoded, wide-integer, or bit-fragmented memory writes.

use super::super::{Builder, LegalizedScalarInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::runtime_indices_match;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    field_store_geometry, primitive_store, projected_scalar_codec, scalar_field_codec,
    scalar_field_fragments,
};

fn try_direct_float_store(
    builder: &mut Builder<'_>,
    value: semantic_vocabulary::ValueId,
    scalar_type: semantic_vocabulary::ScalarType,
    storage_scalar: semantic_vocabulary::ScalarType,
    codec: runtime_abi::ScalarStorageCodec,
    byte_offset: u32,
) -> Result<
    Option<(
        selected_instructions::SelectedInstructionKind,
        register_model::RegisterConstraintKey,
        selected_instructions::VirtualRegisterId,
    )>,
    SelectedInstructionError,
> {
    let Some(canonical) = runtime_abi::ScalarStorageCodec::from_scalar(storage_scalar) else {
        return Ok(None);
    };
    if codec != canonical {
        return Ok(None);
    }
    let Some((store_kind, store_key)) = (match (scalar_type, codec.byte_size()) {
        (
            semantic_vocabulary::ScalarType::IeeeFloat(
                semantic_vocabulary::IeeeFloatFormat::Binary32,
            ),
            4,
        ) => builder.constraints.packed_store_32.map(|key| {
            (
                selected_instructions::SelectedInstructionKind::PackedStore32 { byte_offset },
                key,
            )
        }),
        (
            semantic_vocabulary::ScalarType::IeeeFloat(
                semantic_vocabulary::IeeeFloatFormat::Binary64,
            ),
            8,
        ) => builder.constraints.packed_store_64.map(|key| {
            (
                selected_instructions::SelectedInstructionKind::PackedStore64 { byte_offset },
                key,
            )
        }),
        _ => None,
    }) else {
        return Ok(None);
    };
    let Some(store_vec_class) = builder
        .catalog
        .constraint(store_key)
        .and_then(|row| row.operands.get(1))
        .map(|operand| operand.class)
    else {
        return Ok(None);
    };
    if let Some((vec_reg, _, existing_type)) = builder.live_float_registers.lookup_with_site(value)
        && existing_type.as_checking() == scalar_type
        && builder.registers[vec_reg.0 as usize].class == store_vec_class
    {
        return Ok(Some((store_kind, store_key, vec_reg)));
    }
    let Some((_, float_reg, site, scalar)) = builder.resolve_float64(value) else {
        return Ok(None);
    };
    if scalar.as_checking() != scalar_type {
        return Ok(None);
    }
    if builder.registers[float_reg.0 as usize].class == store_vec_class {
        return Ok(Some((store_kind, store_key, float_reg)));
    }
    let Some(bridge_key) = builder.constraints.float64_to_vector128 else {
        return Ok(None);
    };
    let Some(bridge_row) = builder.catalog.constraint(bridge_key) else {
        return Ok(None);
    };
    if bridge_row.operands.len() != 2
        || bridge_row.operands[0].class != builder.registers[float_reg.0 as usize].class
        || bridge_row.operands[1].class != store_vec_class
    {
        return Ok(None);
    }
    let vec_reg = builder.register(value, site, scalar)?;
    builder.registers[vec_reg.0 as usize].class = store_vec_class;
    builder.emit(
        selected_instructions::SelectedInstructionKind::Float64ToVector128,
        bridge_key,
        &[float_reg, vec_reg],
        crate::instruction_selection::selection::scalar_graph::value_provenance(value),
    )?;
    Ok(Some((store_kind, store_key, vec_reg)))
}

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (
        destination,
        value,
        storage_scalar,
        byte_offset,
        byte_size,
        indices,
        reference_destination,
        pointer_slots,
    ) = match row.payload() {
        LegalizedScalarInstructionKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            storage_scalar,
            value,
            byte_offset,
            byte_size,
            indices,
        } => {
            source.structural.as_ref().ok_or_else(|| invalid())?;
            let reference =
                crate::instruction_selection::selection::reference_input::store_destination(
                    source,
                    destination,
                    path,
                    terminal_psi::StructuralAccess::WriteOnlyBorrow,
                );
            // Callable types with distinct signatures share the same runtime pointer
            // carrier, so we allow storing one callable scalar into another callable slot.
            if *storage_scalar != value.scalar_type
                && !matches!(
                    (*storage_scalar, value.scalar_type),
                    (
                        semantic_vocabulary::ScalarType::Callable(_),
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                )
            {
                return Err(invalid());
            }
            let geometry = field_store_geometry(
                destination.structural_type(),
                path,
                *field,
                *storage_scalar,
                source.geometry(),
            )
            .ok_or_else(|| invalid())?;
            if (geometry.byte_offset, geometry.byte_size) != (*byte_offset, *byte_size)
                || !runtime_indices_match(indices, &geometry.elements)
                || path.contains(&terminal_psi::StructuralPathSegment::Referent)
                    && reference.is_none()
            {
                return Err(invalid());
            }
            (
                destination,
                value,
                *storage_scalar,
                *byte_offset,
                *byte_size,
                indices,
                reference.is_some(),
                geometry.pointer_slots,
            )
        }
        LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            byte_offset,
            byte_size,
            indices,
        } => {
            source.structural.as_ref().ok_or_else(|| invalid())?;
            let geometry = primitive_store(destination, path, value.scalar_type, source.geometry())
                .ok_or_else(|| invalid())?;
            if (geometry.byte_offset, geometry.byte_size) != (*byte_offset, u32::from(*byte_size))
                || !runtime_indices_match(indices, &geometry.elements)
            {
                return Err(invalid());
            }
            (
                destination,
                value,
                value.scalar_type,
                *byte_offset,
                u32::from(*byte_size),
                indices,
                false,
                geometry.pointer_slots,
            )
        }
        _ => return Err(invalid()),
    };
    let declared = match destination {
        operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(parameter) => {
            crate::instruction_selection::selection::arrival_parameter_input::store_destination(source, parameter)
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult {
            producer,
            result,
        } => {
            reference_destination
                || crate::instruction_selection::selection::aggregate_result_input::owned_store_destination(
                    source, *producer, result,
                )
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter,
        } => crate::instruction_selection::selection::owned_block_home_input::store_destination(
            source, *block, parameter,
        ),
    };
    if row.result.is_some() || !declared {
        return Err(invalid());
    }
    let (pointer, pointer_slots) = super::super::runtime_address::projection_origin(
        source,
        builder,
        row,
        destination.place(),
        byte_offset,
        &pointer_slots,
    )?;
    let pointer = pointer.ok_or_else(invalid)?;
    if pointer_slots
        .last()
        .map(|slot| !slot.scalar_descriptor).unwrap_or(true)
        && byte_offset == 0
        && let Some(codec) = crate::instruction_selection::selection::reference_input::uniform_block_parameter_scalar_codec(
            source,
            destination.place(),
        )
        && matches!(codec.byte_size(), 1 | 2 | 4 | 8)
    {
        if let Some((store_kind, store_key, float_reg)) = try_direct_float_store(
            builder,
            value.value,
            value.scalar_type,
            storage_scalar,
            codec,
            0,
        )? {
            let address = super::super::runtime_address::scalar_reference_address(
                builder,
                row,
                destination.place(),
                pointer,
            )?;
            let mut values = Vec::with_capacity(indices.len() + 1);
            values.extend(indices.iter().map(|index| index.operand.value));
            values.push(value.value);
            return builder.emit(
                store_kind,
                store_key,
                &[address, float_reg],
                operation_provenance(row, values),
            );
        }
        let (_, register, _, scalar) = builder
            .resolve_or_materialize_gpr(value.value)?
            .ok_or_else(invalid)?;
        if scalar.as_checking() != value.scalar_type {
            return Err(invalid());
        }
        let address = super::super::runtime_address::scalar_reference_address(
            builder,
            row,
            destination.place(),
            pointer,
        )?;
        let mut values = Vec::with_capacity(indices.len() + 1);
        values.extend(indices.iter().map(|index| index.operand.value));
        values.push(value.value);
        return builder.emit_store(
            0,
            codec.byte_size(),
            address,
            register,
            operation_provenance(row, values),
        );
    }
    if let Some((address, codec)) = super::super::runtime_address::scalar_reference(
        source,
        builder,
        row,
        destination.place(),
        pointer,
        indices,
        pointer_slots,
    )? {
        if byte_offset != 0 {
            return Err(invalid());
        }
        return super::super::encoded_scalar::write(
            builder,
            row,
            destination.place(),
            address,
            codec,
            *value,
        );
    }
    let (pointer, leaf_index) = super::super::runtime_address::cross_references(
        builder,
        row,
        destination.place(),
        pointer,
        indices,
        pointer_slots,
    )?;
    let leaf_indices = &indices[leaf_index..];
    if let Some((src_slot, integer)) = builder.resolve_wide(value.value) {
        if semantic_vocabulary::ClosedScalarType::Integer(integer).as_checking()
            != value.scalar_type
        {
            return Err(invalid());
        }
        let address = super::super::runtime_address::scale(
            builder,
            row,
            destination.place(),
            byte_offset,
            pointer,
            leaf_indices,
        )?;
        return crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
            builder,
            row,
            src_slot,
            integer,
            address,
            byte_offset,
        );
    }
    let (_, _, _, scalar) = builder
        .resolve(value.value)
        .or_else(|| builder.resolve_float64(value.value))
        .ok_or_else(invalid)?;
    if scalar.as_checking() != value.scalar_type {
        return Err(invalid());
    }
    let address = super::super::runtime_address::scale(
        builder,
        row,
        destination.place(),
        byte_offset,
        pointer,
        leaf_indices,
    )?;
    source.structural.as_ref().ok_or_else(|| invalid())?;
    let declarations = source.geometry();
    if let LegalizedScalarInstructionKind::StructuralScalarFieldStore { path, field, .. } =
        row.payload()
        && let Some(fragments) =
            scalar_field_fragments(destination.structural_type(), path, *field, declarations)
    {
        // Writing bit-packed fragments requires read-modify-write of surrounding bits,
        // so write-only parameters and non-mutable referent projections are rejected.
        if matches!(destination,
                operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(parameter)
                    if parameter.access == terminal_psi::StructuralAccess::WriteOnlyBorrow)
            || reference_destination
                && crate::instruction_selection::selection::reference_input::referent_projection(
                    source,
                    destination.place(),
                    path,
                    terminal_psi::StructuralAccess::MutableBorrow,
                )
                .is_none()
        {
            return Err(invalid());
        }
        return super::super::fragmented_scalar::write(
            builder,
            row,
            super::super::fragmented_scalar::StorageTarget::place(
                destination.place(),
                address,
                leaf_indices,
            ),
            byte_offset,
            fragments,
            value.value,
        );
    }
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let codec = match row.payload() {
        LegalizedScalarInstructionKind::StructuralScalarFieldStore { path, field, .. } => {
            scalar_field_codec(destination.structural_type(), path, *field, declarations)
        }
        LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { path, .. } => {
            projected_scalar_codec(destination.structural_type(), path, declarations)
        }
        _ => None,
    }
    .ok_or_else(|| invalid())?;
    if u32::from(codec.byte_size()) != byte_size {
        return Err(invalid());
    }
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(storage_scalar).ok_or_else(|| invalid())?;
    // Non-canonical encodings and non-power-of-two byte widths (3, 5, 6, 7) have
    // no single machine store instruction and route through encoded_scalar::write.
    if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
        let address = super::super::encoded_scalar::backing_address(
            builder,
            row,
            destination.place(),
            address,
            byte_offset,
        )?;
        let codec =
            super::super::encoded_scalar::constant_codec(builder, row, destination.place(), codec)?;
        return super::super::encoded_scalar::write(
            builder,
            row,
            destination.place(),
            address,
            codec,
            *value,
        );
    }
    let (address, displacement) = super::super::memory_pointer(
        builder,
        row,
        destination.place(),
        address,
        byte_offset,
        byte_size,
    )?;
    super::super::runtime_address::footprint(
        builder,
        row,
        destination.place(),
        byte_offset,
        byte_size,
        leaf_indices,
        super::super::runtime_address::Written::Scalar(value.value),
    )?;
    let mut values = Vec::with_capacity(indices.len() + 1);
    values.extend(indices.iter().map(|index| index.operand.value));
    values.push(value.value);
    // Non-escaping unindexed local aggregate slots are read back via scalar
    // `Load32`/`Load64` and eliminated by Stage 01 `local_slot_forwarding` +
    // dead-store elimination; keep their writes on the matching scalar `Store`
    // path so local float wrapper slots are forwarded and removed before the
    // Stage 01 register residency verifier runs.
    let non_escaping_local_slot = leaf_indices.is_empty()
        && !reference_destination
        && pointer_slots.is_empty()
        && builder.transport.local_slots.iter().any(|slot| {
            slot.id.structural_place() == Some(destination.place())
                && matches!(
                    slot.reason,
                    selected_instructions::StackSlotReason::NonRegisterAggregate(_)
                )
        });
    if !non_escaping_local_slot
        && let Some((store_kind, store_key, float_reg)) = try_direct_float_store(
            builder,
            value.value,
            value.scalar_type,
            storage_scalar,
            codec,
            displacement,
        )?
    {
        builder.emit(
            store_kind,
            store_key,
            &[address, float_reg],
            operation_provenance(row, values),
        )?;
        return Ok(());
    }
    let (_, register, _, _) = builder
        .resolve_or_materialize_gpr(value.value)?
        .ok_or_else(invalid)?;
    builder.emit_store(
        displacement,
        u8::try_from(byte_size).map_err(|_| invalid())?,
        address,
        register,
        operation_provenance(row, values),
    )?;
    Ok(())
}
