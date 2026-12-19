// Lowers structural scalar field stores and write-only primitive stores into direct, encoded, wide-integer, or bit-fragmented memory writes.

use super::super::{Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::structural_inputs::structural_reference_input::runtime_indices_match;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    field_store_geometry, primitive_store, projected_scalar_codec, scalar_field_codec,
    scalar_field_fragments,
};

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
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
    ) = match &row.kind {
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
        .is_none_or(|slot| !slot.scalar_descriptor)
        && byte_offset == 0
        && let Some(codec) = crate::instruction_selection::selection::reference_input::uniform_block_parameter_scalar_codec(
            source,
            destination.place(),
        )
        && matches!(codec.byte_size(), 1 | 2 | 4 | 8)
    {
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
    let (_, register, _, scalar) = builder
        .resolve_or_materialize_gpr(value.value)?
        .ok_or_else(|| invalid())?;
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
        &row.kind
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
    let codec = match &row.kind {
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
    builder.emit_store(
        displacement,
        u8::try_from(byte_size).map_err(|_| invalid())?,
        address,
        register,
        operation_provenance(row, values),
    )?;
    Ok(())
}
