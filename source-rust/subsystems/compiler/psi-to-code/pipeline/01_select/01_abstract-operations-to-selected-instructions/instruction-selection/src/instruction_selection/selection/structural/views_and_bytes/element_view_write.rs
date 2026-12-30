// Lowers indexed scalar field writes through element views, accounting for subslice byte offsets and element strides.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::add_scaled_stride_lazy;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::obligation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::scaled_element_index;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, SelectedMemoryAccessRole, memory,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use terminal_psi::StructuralTypeShape;

pub(crate) fn write(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ElementViewWrite {
        ref path,
        ref destination,
        ref indices,
        index,
        value,
        length,
        obligation,
        accepted_fact,
    } = *row.payload()
    else {
        return Err(invalid());
    };
    let (_, index_register, _, index_type) = builder.resolve(index).ok_or_else(|| invalid())?;
    let wide_value = builder.resolve_wide(value);
    let (narrow_value_register, value_type) = if let Some((_, integer)) = wide_value {
        (
            None,
            semantic_vocabulary::ClosedScalarType::Integer(integer),
        )
    } else {
        let (_, value_register, _, value_type) = builder.resolve(value).ok_or_else(|| invalid())?;
        if crate::instruction_selection::structural_inputs::structural_reference_input::scalar_shape(
            value_type,
        )
        .is_none()
        {
            return Err(invalid());
        }
        (Some(value_register), value_type)
    };
    if row.result.is_some()
        || index_type
            != semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                    .map_err(|_| invalid())?,
            )
    {
        return Err(invalid());
    }
    let Some(_) = function.structural.as_ref() else {
        return Err(invalid());
    };
    let Some((_, StructuralTypeShape::ElementView { element, .. })) =
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::source_geometry(function, destination)
    else {
        return Err(invalid());
    };
    let element_shape =
        crate::instruction_selection::structural_inputs::structural_reference_input::shape(
            element,
            function.geometry(),
        )
        .ok_or_else(invalid)?;
    let stride =
        crate::instruction_selection::structural_inputs::structural_reference_input::align(
            element_shape.byte_size,
            element_shape.alignment,
        )
        .filter(|stride| *stride != 0)
        .ok_or_else(invalid)?;
    let (byte_offset, byte_count) =
        crate::instruction_selection::structural_inputs::structural_reference_input::element_leaf_geometry(
            element,
            path,
            value_type.as_checking(),
            function.geometry(),
        )
        .ok_or_else(|| invalid())?;
    let active_view = destination
        .path
        .is_empty()
        .then(|| builder.transport.element_view(destination.place))
        .flatten()
        .copied();
    // Keep the un-offset backing pointer when `active_view` is present because
    // `scaled_element_index` adds `view.byte_offset`; otherwise scale directly from `pointer`.
    let pointer = if let Some(view) = active_view {
        view.backing_pointer
    } else if destination.path.is_empty() {
        crate::instruction_selection::selection::construction::scalar_graph::structural::element_views::element_backing_pointer(builder, row, destination.place)?
    } else {
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::backing(
            function,
            builder,
            row,
            destination,
            indices,
        )?
    };
    let address = if active_view.is_none() {
        add_scaled_stride_lazy(
            builder,
            destination.place,
            0,
            pointer,
            index_register,
            u64::from(stride),
            true,
            || obligation_provenance(row, &[index, length], &[obligation]),
            || obligation_provenance(row, &[index, length], &[obligation]),
            || obligation_provenance(row, &[index, length], &[obligation]),
        )?
    } else {
        let physical_index = scaled_element_index(
            builder,
            destination.place,
            active_view,
            stride,
            index_register,
            index,
            length,
            obligation,
            accepted_fact,
            row,
        )?;
        let address = transport_register(builder, destination.place, 0)?;
        builder.emit_byte_view_address(
            pointer,
            physical_index,
            address,
            obligation_provenance(row, &[index, length], &[obligation]),
        )?;
        address
    };
    memory(
        builder,
        row,
        destination.place,
        byte_offset,
        byte_count,
        SelectedMemoryAccessRole::WriteElementView {
            index,
            length,
            obligation,
            accepted_fact,
        },
    )?;
    if let Some((source_slot, integer)) = wide_value {
        if byte_count
            != crate::instruction_selection::selection::construction::scalar_graph::wide_integer::mem_bytes(
                integer,
            )
        {
            return Err(invalid());
        }
        return crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
            builder,
            row,
            source_slot,
            integer,
            address,
            byte_offset,
        );
    }
    let value_register = narrow_value_register.ok_or_else(invalid)?;
    crate::instruction_selection::selection::construction::scalar_graph::aggregate_memory::store(
        builder,
        address,
        value_register,
        byte_offset,
        byte_count,
        operation_provenance(row, [index, value, length]),
    )
}
