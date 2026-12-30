// Lowers indexed byte reads from structural byte-sequence fields and resolves inline or descriptor-backed payload pointers.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    cross_references, footprint, projection_origin, scale,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, IntegerSign, IntegerType,
    LegalizedScalarInstructionKind, ScalarType, SelectedInstructionKind,
    SelectedMemoryAccessRole, VirtualRegisterId, memory,
};

pub(crate) fn read_byte(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
        source,
        field,
        index,
        length,
        obligation,
        accepted_fact,
        indices,
    } = row.payload()
    else {
        return Err(invalid());
    };
    let definition = row.result.ok_or(invalid())?;
    let geometry = crate::instruction_selection::selection::field_bytes::FieldBytes::resolve(
        function, source, *field, indices,
    )
    .ok_or_else(|| invalid())?;
    let payload_offset = geometry.offset();
    let (_, index_register, _, index_type) = builder.resolve(*index).ok_or(invalid())?;
    let (_, _, _, length_type) = builder.resolve(*length).ok_or(invalid())?;
    let count_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    if index_type.as_checking() != count_type
        || length_type.as_checking() != count_type
        || definition.scalar_type
            != semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 8)
                    .map_err(|_| invalid())?,
            )
    {
        return Err(invalid());
    }
    let payload = payload_pointer(function, builder, row, source.place, geometry, indices)?;
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    memory(
        builder,
        row,
        source.place,
        payload_offset,
        1,
        SelectedMemoryAccessRole::ReadByteSequence {
            index: *index,
            length: *length,
            obligation: *obligation,
            accepted_fact: *accepted_fact,
        },
    )?;
    builder.emit(
        SelectedInstructionKind::Load8Indexed,
        builder.constraints.load8_indexed.ok_or(invalid())?,
        &[payload, index_register, output],
        operation_provenance(row, [*index, *length, definition.value]),
    )?;
    Ok(output)
}

pub(crate) fn payload_pointer(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: semantic_vocabulary::PlaceId,
    geometry: crate::instruction_selection::selection::field_bytes::FieldBytes,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let offset = geometry.offset();
    let (root, pointer_slots) = projection_origin(
        function,
        builder,
        row,
        place,
        offset,
        &geometry.pointer_slots,
    )?;
    let root = root.ok_or_else(invalid)?;
    let (root, first_leaf_index) =
        cross_references(builder, row, place, root, indices, pointer_slots)?;
    let indices = indices.get(first_leaf_index..).ok_or_else(|| invalid())?;
    let root = scale(builder, row, place, offset, root, indices)?;
    let payload = transport_register(builder, place, offset)?;
    // Inline bounded byte fields store payload bytes directly at `root + offset`;
    // borrowed view descriptor fields store an 8-byte data pointer at `root + offset`.
    if !geometry.is_descriptor {
        builder.emit_address_offset(offset, root, payload, provenance(row))?;
    } else {
        footprint(
            builder,
            row,
            place,
            offset,
            8,
            indices,
            crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::None,
        )?;
        builder.emit_load64(offset, root, payload, provenance(row))?;
    }
    Ok(payload)
}
