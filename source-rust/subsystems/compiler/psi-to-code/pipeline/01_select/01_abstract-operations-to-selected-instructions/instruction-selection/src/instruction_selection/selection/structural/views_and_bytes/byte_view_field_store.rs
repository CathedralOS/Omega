// Lowers stores of borrowed 16-byte `(backing, length)` byte-view descriptors into structural fields or descriptor homes.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    footprint, projection_base, scale,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, LegalizedScalarInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccessRole, StructuralAccess, memory,
};
use crate::instruction_selection::selection::established_view_input::{descriptor_home, view_type};

pub(crate) fn replace(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
        destination,
        field,
        source,
        indices,
    } = row.payload()
    else {
        return Err(invalid());
    };
    let signature = function.structural.as_ref().ok_or(invalid())?;
    let root_type = match field {
        Some(_) => {
            crate::instruction_selection::selection::field_bytes::root_type(function, destination)
        }
        None => descriptor_home(function, destination.place)
            .filter(|_| destination.access == StructuralAccess::Owned)
            .map(|(_, home)| home.structural_type),
    }
    .ok_or_else(|| invalid())?;
    let geometry = crate::instruction_selection::structural_inputs::structural_reference_input::projected_view_slot(
        root_type,
        &destination.path,
        *field,
        function.geometry(),
    )
    .ok_or_else(|| invalid())?;
    if row.result.is_some()
        || !matches!(
            destination.access,
            StructuralAccess::Owned
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
        )
        || *source == destination.place
        || !view_type(function, *source).is_some_and(|identity| {
            signature
                .structural_type(identity)
                .is_some_and(|row| row.shape.is_borrowed_byte_view())
        })
        || !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
    {
        return Err(invalid());
    }
    let descriptor_offset = geometry.descriptor_offset.ok_or_else(|| invalid())?;
    let extent_offset = descriptor_offset.checked_add(8).ok_or(invalid())?;
    let descriptor = builder
        .transport
        .pointers
        .iter()
        .find(|(place, _)| place == source)
        .map(|(_, pointer)| *pointer)
        .ok_or(invalid())?;
    let root = match field {
        Some(_) => projection_base(function, builder, row, destination.place, descriptor_offset)?
            .ok_or_else(|| invalid())?,
        None => builder
            .transport
            .pointers
            .iter()
            .find(|(place, _)| *place == destination.place)
            .map(|(_, pointer)| *pointer)
            .ok_or_else(|| invalid())?,
    };
    let root = scale(
        builder,
        row,
        destination.place,
        descriptor_offset,
        root,
        indices,
    )?;
    // Copy the two 8-byte words of the borrowed byte-view descriptor: data pointer at
    // `descriptor_offset` and byte length at `descriptor_offset + 8`.
    let backing = transport_register(builder, *source, 0)?;
    memory(
        builder,
        row,
        *source,
        0,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit_load64(0, descriptor, backing, provenance(row))?;
    let extent = transport_register(builder, *source, 8)?;
    memory(
        builder,
        row,
        *source,
        8,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit_load64(8, descriptor, extent, provenance(row))?;
    footprint(
        builder,
        row,
        destination.place,
        descriptor_offset,
        8,
        indices,
        crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::Structural,
    )?;
    builder.emit_store(descriptor_offset, 8, root, backing, provenance(row))?;
    footprint(
        builder,
        row,
        destination.place,
        extent_offset,
        8,
        indices,
        crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::Structural,
    )?;
    builder.emit_store(
        extent_offset,
        8,
        root,
        extent,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                work: row.work.to_vec(),
                ..Default::default()
            },
        ),
    )
}
