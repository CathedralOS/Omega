// Lowers indexed scalar reads and length queries on element views, reusing active subslice registers when possible.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::add_scaled_stride_lazy;
use crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::obligation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::scaled_element_index;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, PlaceId, SelectedInstructionProvenance,
    SelectedMemoryAccessRole, VirtualRegisterId, memory,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::element_leaf_geometry;
use terminal_psi::StructuralTypeShape;

pub(crate) fn element_observation(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::ElementViewRead { .. } => {
            element_view_read(function, builder, row)
        }
        LegalizedScalarInstructionKind::ElementViewLength {
            source,
            length_byte_offset,
            ..
        } => {
            if source.path.is_empty()
                && *length_byte_offset == 8
                && let Some(const_len) = builder.transport.vector_ssa.view_length(source.place)
            {
                let definition = row.result.ok_or_else(invalid)?;
                let output = builder.register(
                    definition.value,
                    definition.definition_site,
                    definition.scalar_type,
                )?;
                builder.emit_materialize_i64(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(const_len)),
                    output,
                    operation_provenance(row, [definition.value]),
                )?;
                Ok(output)
            } else if source.path.is_empty()
                && let Some(view) = builder.transport.element_view(source.place).copied()
            {
                element_view_length_from_view(builder, row, view, *length_byte_offset)
            } else {
                crate::instruction_selection::selection::construction::scalar_graph::structural::primitive_locals::read(
                    function, builder, row,
                )
            }
        }
        _ => Err(invalid()),
    }
}

pub(crate) struct ElementViewReadLocation {
    pub(crate) source: PlaceId,
    pub(crate) address: VirtualRegisterId,
    pub(crate) byte_offset: u32,
    pub(crate) byte_count: u32,
    pub(crate) index: semantic_vocabulary::ValueId,
    pub(crate) length: semantic_vocabulary::ValueId,
    pub(crate) obligation: semantic_vocabulary::ObligationId,
    pub(crate) accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    pub(crate) definition: legalized_operations::LegalizedValueDefinition,
}

pub(crate) fn element_view_read_location(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<ElementViewReadLocation, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ElementViewRead {
        source: ref descriptor,
        index,
        length,
        obligation,
        accepted_fact,
        ref path,
        ref indices,
    } = *row.payload()
    else {
        return Err(invalid());
    };
    let definition = row.result.ok_or_else(|| invalid())?;
    let (_, index_register, _, index_type) = builder.resolve(index).ok_or_else(|| invalid())?;
    if index_type
        != semantic_vocabulary::ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                .map_err(|_| invalid())?,
        )
    {
        return Err(invalid());
    }
    let source = descriptor.place;
    let Some((geometry, StructuralTypeShape::ElementView { element, .. })) =
        descriptor_operands::source_geometry(function, descriptor)
    else {
        return Err(invalid());
    };
    let active_view = descriptor
        .path
        .is_empty()
        .then(|| builder.transport.element_view(source))
        .flatten()
        .copied();
    let stride = if let Some(view) = active_view {
        view.element_stride
    } else {
        descriptor_operands::element_stride(function, descriptor).ok_or_else(invalid)?
    };
    let (byte_offset, byte_count) = element_leaf_geometry(
        element,
        path,
        definition.scalar_type.as_checking(),
        function.geometry(),
    )
    .ok_or_else(invalid)?;
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) {
        return Err(invalid());
    }
    // Use the un-offset backing pointer whenever `active_view` is present,
    // because `scaled_element_index` adds `view.byte_offset` to the element
    // offset; calling `descriptor_operands::backing` would project
    // `backing_pointer + byte_offset` and double-apply the subslice offset.
    let pointer = if let Some(view) = active_view {
        view.backing_pointer
    } else {
        descriptor_operands::backing(function, builder, row, descriptor, indices)?
    };
    let address = if active_view.is_none() {
        add_scaled_stride_lazy(
            builder,
            source,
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
            source,
            active_view,
            stride,
            index_register,
            index,
            length,
            obligation,
            accepted_fact,
            row,
        )?;
        let address = transport_register(builder, source, 0)?;
        builder.emit_byte_view_address(
            pointer,
            physical_index,
            address,
            obligation_provenance(row, &[index, length], &[obligation]),
        )?;
        address
    };
    Ok(ElementViewReadLocation {
        source,
        address,
        byte_offset,
        byte_count,
        index,
        length,
        obligation,
        accepted_fact,
        definition,
    })
}

fn element_view_read(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let location = element_view_read_location(function, builder, row)?;
    let output = builder.register(
        location.definition.value,
        location.definition.definition_site,
        location.definition.scalar_type,
    )?;
    let (address, displacement) =
        crate::instruction_selection::selection::construction::scalar_graph::structural::memory_pointer(
            builder,
            row,
            location.source,
            location.address,
            location.byte_offset,
            location.byte_count,
        )?;
    memory(
        builder,
        row,
        location.source,
        location.byte_offset,
        location.byte_count,
        SelectedMemoryAccessRole::ReadElementView {
            index: location.index,
            length: location.length,
            obligation: location.obligation,
            accepted_fact: location.accepted_fact,
        },
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::aggregate_memory::load(
        builder,
        address,
        output,
        displacement,
        location.byte_count,
        operation_provenance(
            row,
            [location.index, location.length, location.definition.value],
        ),
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::primitive_locals::normalize_storage_load(builder, location.definition, output)
}

fn element_view_length_from_view(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    view: crate::instruction_selection::selection::element_view_homes::ElementViewHomes,
    length_byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if length_byte_offset != 8 {
        return Err(invalid());
    }
    let definition = row.result.ok_or_else(|| invalid())?;
    if definition.scalar_type
        != semantic_vocabulary::ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                .map_err(|_| invalid())?,
        )
    {
        return Err(invalid());
    }
    // Alias the active view's `element_length` register directly when no ownership
    // work is attached and `conversion_alias_plan` permits, avoiding a redundant CopyI64.
    if row.ownership.is_empty()
        && let Some(reg) = builder.registers.get(view.element_length.0 as usize)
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
            builder.pending_provenance.extend_values([view.root_length]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().copied());
            return Ok(view.element_length);
        }
    }
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    builder.emit_copy_i64(
        view.element_length,
        output,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                values: vec![definition.value, view.root_length],
                ..Default::default()
            },
        ),
    )?;
    Ok(output)
}

pub(crate) fn element_backing_pointer(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some([data, _]) = builder.transport.slice_words(source) {
        return Ok(data);
    }
    if let Some(view) = builder.transport.element_view(source) {
        return Ok(view.backing_pointer);
    }
    let descriptor = builder
        .transport
        .pointers
        .iter()
        .find(|(place, _)| *place == source)
        .map(|(_, register)| *register)
        .ok_or_else(|| invalid())?;
    let pointer = transport_register(builder, source, 0)?;
    memory(
        builder,
        row,
        source,
        0,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit_load64(0, descriptor, pointer, provenance(row))?;
    Ok(pointer)
}
