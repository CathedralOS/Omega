// Extracts backing pointers, element strides, and `(backing, length)` view words from
// byte/element views and lowers `UpgradeMutability` descriptor conversions.

use super::super::runtime_address::{
    cross_references, footprint, projection_base, projection_origin, scale,
};
use super::super::{
    Builder, SelectedMemoryAccessRole, VirtualRegisterId, invalid, memory, place_pointer,
    provenance_for, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    self as geometry, ReferenceSourceGeometry,
};
use legalized_operations::LegalizedRuntimeIndexOperand;
use semantic_vocabulary::PlaceId;
use terminal_psi::{StructuralArgument, StructuralPathSegment, StructuralTypeShape};

fn source_geometry_ref<'a>(
    function: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    source: &StructuralArgument,
) -> Option<(ReferenceSourceGeometry, &'a StructuralTypeShape)> {
    function.structural.as_ref()?;
    let root = crate::instruction_selection::selection::reference_input::root_type(
        function,
        source.place,
    )?;
    let geometry = geometry::descriptor_source_geometry_at(
        root,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(
            function,
            source.place,
        ),
        &source.path,
        function.geometry(),
    )?;
    if !geometry.readable || source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    let shape = &function
        .geometry()
        .declaration(geometry.selected)
        .ok()?
        .shape;
    Some((geometry, shape))
}

pub(crate) fn source_geometry(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    source: &StructuralArgument,
) -> Option<(ReferenceSourceGeometry, StructuralTypeShape)> {
    let (geometry, shape) = source_geometry_ref(function, source)?;
    Some((geometry, shape.clone()))
}

fn element_descriptor(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    source: &StructuralArgument,
    shape: &StructuralTypeShape,
) -> bool {
    let formal_access =
        crate::instruction_selection::selection::arrival_parameter_input::parameter(
            function,
            source.place,
        )
        .filter(|_| source.path.is_empty())
        .map(|formal| formal.access);
    calling_conventions::terminal_layout::element_view_length_at(shape, formal_access) == Some(8)
}

fn completed_view_words_for_shape(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: &StructuralArgument,
    shape: &StructuralTypeShape,
) -> Result<Option<[VirtualRegisterId; 2]>, SelectedInstructionError> {
    if !source.path.is_empty() {
        return Ok(None);
    }
    if let Some(words) = builder.transport.slice_words(source.place) {
        return Ok(Some(words));
    }
    let length = if element_descriptor(function, source, shape) {
        builder
            .transport
            .element_view(source.place)
            .map(|view| view.element_length)
    } else if shape.is_borrowed_byte_carrier() {
        builder
            .transport
            .view(source.place)
            .map(|view| view.byte_length)
    } else {
        None
    };
    let Some(length) = length else {
        return Ok(None);
    };
    let backing = projection_base(function, builder, row, source.place, 0)?.ok_or_else(invalid)?;
    Ok(Some([backing, length]))
}

pub(crate) fn completed_view_words(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: &StructuralArgument,
    indices: &[LegalizedRuntimeIndexOperand],
) -> Result<Option<[VirtualRegisterId; 2]>, SelectedInstructionError> {
    if !source.path.is_empty() {
        return Ok(None);
    }
    let (geometry, shape) = source_geometry_ref(function, source).ok_or_else(invalid)?;
    if !geometry::runtime_indices_match(indices, &geometry.elements) {
        return Err(invalid());
    }
    completed_view_words_for_shape(function, builder, row, source, shape)
}

/// Preserve the current start and extent. A dynamically sized slice carries
/// its count in word one; a fixed-capacity byte view carries it in its type.
pub(crate) fn upgrade(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let legalized_operations::LegalizedScalarInstructionKind::UpgradeMutability {
        result,
        source,
        indices,
        shape,
    } = row.payload()
    else {
        return Err(invalid());
    };
    let (selected, from) = source_geometry_ref(function, source).ok_or_else(invalid)?;
    let geometry = function.geometry();
    let to = &geometry
        .declaration(result.structural_type)
        .map_err(|_| invalid())?
        .shape;
    let formal = crate::instruction_selection::selection::arrival_parameter_input::parameter(
        function,
        source.place,
    );
    let formal_access = formal
        .filter(|_| source.path.is_empty())
        .map(|param| param.access);
    let occurrence = formal_access
        .filter(|access| *access != terminal_psi::StructuralAccess::Owned)
        .or_else(|| {
            let multiplicity = formal.map(|param| param.multiplicity).or_else(|| {
                crate::instruction_selection::selection::aggregate_result_input::operation_result(
                    function,
                    source.place,
                )
                .map(|(_, source)| source.multiplicity)
            })?;
            terminal_semantics::descriptor_results::descriptor_value_access_in(
                function.declarations(),
                selected.selected,
                multiplicity,
            )
        });
    if row.result.is_some()
        || source.access != terminal_psi::StructuralAccess::SharedBorrow
        || result.multiplicity != terminal_psi::StructuralMultiplicity::Affine
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !calling_conventions::terminal_layout::is_native_view_descriptor_at(from, formal_access)
        || !calling_conventions::terminal_layout::is_native_view_descriptor(to)
        || !terminal_semantics::mutability_upgrade_shapes_match(from, occurrence, to)
        || crate::instruction_selection::structural_inputs::shape(result.structural_type, geometry)
            != Some(*shape)
        || crate::instruction_selection::selection::aggregate_result_input::home(
            function,
            result.place,
        ) != Some((row.operation, result))
    {
        return Err(invalid());
    }
    let (pointer, length) = match to {
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
            ..
        }) => (backing(function, builder, row, source, indices)?, None),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            let [pointer, length] = view_words(function, builder, row, source, indices)?;
            (pointer, Some(length))
        }
    };
    super::super::reference::write_descriptor(builder, row, result, pointer, length)
}

pub(crate) fn backing(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: &StructuralArgument,
    indices: &[LegalizedRuntimeIndexOperand],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (geometry, shape) = source_geometry_ref(function, source).ok_or(invalid())?;
    if !geometry::runtime_indices_match(indices, &geometry.elements) {
        return Err(invalid());
    }
    if let Some([backing, _]) =
        completed_view_words_for_shape(function, builder, row, source, shape)?
    {
        return Ok(backing);
    }
    let (pointer, leaf_index) = stored_address(
        function,
        builder,
        row,
        source.place,
        &source.path,
        indices,
        &geometry,
    )?;
    let leaf_indices = &indices[leaf_index..];
    let descriptor = element_descriptor(function, source, shape);
    let address_width = if !descriptor
        && matches!(
            shape,
            StructuralTypeShape::FixedArray { .. } | StructuralTypeShape::ElementView { .. }
        ) {
        0
    } else {
        8
    };
    let (pointer, displacement) = super::super::memory_pointer(
        builder,
        row,
        source.place,
        pointer,
        geometry.byte_offset,
        address_width,
    )?;
    let output = transport_register(builder, source.place, geometry.byte_offset)?;
    match shape {
        shape @ StructuralTypeShape::Opaque
        | shape @ StructuralTypeShape::BorrowingOpaque { .. }
        | shape @ StructuralTypeShape::Reference { .. }
        | shape @ StructuralTypeShape::PrimitiveScalar(_)
        | shape @ StructuralTypeShape::ByteSequence(_)
        | shape @ StructuralTypeShape::ElementView { .. }
        | shape @ StructuralTypeShape::Record { .. }
        | shape @ StructuralTypeShape::FixedArray { .. }
        | shape @ StructuralTypeShape::Sum { .. }
        | shape @ StructuralTypeShape::Mixed { .. }
        | shape @ StructuralTypeShape::TargetSum { .. }
        | shape @ StructuralTypeShape::AtomicCell(_)
        | shape @ StructuralTypeShape::TypeParameter
            if descriptor || shape.is_borrowed_byte_carrier() =>
        {
            footprint(
                builder,
                row,
                source.place,
                geometry.byte_offset,
                8,
                leaf_indices,
                super::super::runtime_address::Written::None,
            )?;
            memory(
                builder,
                row,
                source.place,
                geometry.byte_offset,
                8,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            let load_prov = provenance_for(builder, row);
            builder.emit_load64(displacement, pointer, output, load_prov)?;
        }
        StructuralTypeShape::ElementView { access: None, .. } => {
            let layout = function
                .geometry()
                .owned_sequence(geometry.selected)
                .map_err(|_| invalid())?;
            let offset = displacement
                .checked_add(layout.elements_offset)
                .ok_or_else(invalid)?;
            let offset_prov = provenance_for(builder, row);
            builder.emit_address_offset(offset, pointer, output, offset_prov)?;
        }
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            ..
        }) => {
            let offset_prov = provenance_for(builder, row);
            builder.emit_address_offset(
                displacement.checked_add(8).ok_or(invalid())?,
                pointer,
                output,
                offset_prov,
            )?;
        }
        StructuralTypeShape::FixedArray { .. }
            if function.structural.is_some()
                && terminal_semantics::fixed_byte_extent(
                    function.declarations(),
                    geometry.selected,
                )
                .is_some() =>
        {
            let offset_prov = provenance_for(builder, row);
            builder.emit_address_offset(displacement, pointer, output, offset_prov)?;
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return Err(invalid()),
    }
    Ok(output)
}

pub(crate) fn element_stride(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    source: &StructuralArgument,
) -> Option<u32> {
    let (_, StructuralTypeShape::ElementView { element, .. }) =
        source_geometry_ref(function, source)?
    else {
        return None;
    };
    function.structural.as_ref()?;
    let shape = geometry::shape(*element, function.geometry())?;
    geometry::align(shape.byte_size, shape.alignment).filter(|stride| *stride != 0)
}

pub(in super::super) fn stored_address(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    path: &[StructuralPathSegment],
    indices: &[LegalizedRuntimeIndexOperand],
    geometry: &ReferenceSourceGeometry,
) -> Result<(VirtualRegisterId, usize), SelectedInstructionError> {
    let (pointer, pointer_slots) = if path.is_empty() {
        let direct = builder
            .transport
            .pointers
            .iter()
            .find(|(source, _)| *source == place)
            .map(|(_, pointer)| *pointer);
        let pointer = match direct {
            Some(pointer) => pointer,
            None => place_pointer(builder, row, place, 0)?,
        };
        (Some(pointer), geometry.pointer_slots.as_slice())
    } else {
        projection_origin(
            function,
            builder,
            row,
            place,
            geometry.byte_offset,
            &geometry.pointer_slots,
        )?
    };
    let pointer = pointer.ok_or_else(invalid)?;
    let (pointer, leaf_index) =
        cross_references(builder, row, place, pointer, indices, pointer_slots)?;
    let leaf_indices = indices.get(leaf_index..).ok_or_else(invalid)?;
    let pointer = scale(
        builder,
        row,
        place,
        geometry.byte_offset,
        pointer,
        leaf_indices,
    )?;
    Ok((pointer, leaf_index))
}

pub(crate) fn view_words(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    source: &StructuralArgument,
    indices: &[LegalizedRuntimeIndexOperand],
) -> Result<[VirtualRegisterId; 2], SelectedInstructionError> {
    let (geometry, shape) = source_geometry_ref(function, source).ok_or_else(invalid)?;
    if !geometry::runtime_indices_match(indices, &geometry.elements) {
        return Err(invalid());
    }
    if let Some(words) = completed_view_words_for_shape(function, builder, row, source, shape)? {
        return Ok(words);
    }
    if !matches!(
        shape,
        StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            )
    ) {
        return Err(invalid());
    }
    let (pointer, leaf) = stored_address(
        function,
        builder,
        row,
        source.place,
        &source.path,
        indices,
        &geometry,
    )?;
    let (pointer, displacement) = super::super::memory_pointer(
        builder,
        row,
        source.place,
        pointer,
        geometry.byte_offset,
        16,
    )?;
    footprint(
        builder,
        row,
        source.place,
        geometry.byte_offset,
        16,
        &indices[leaf..],
        super::super::runtime_address::Written::None,
    )?;
    let backing = transport_register(builder, source.place, geometry.byte_offset)?;
    let length_offset = geometry.byte_offset.checked_add(8).ok_or_else(invalid)?;
    let length = transport_register(builder, source.place, length_offset)?;
    for (offset, output) in [(0u32, backing), (8, length)] {
        memory(
            builder,
            row,
            source.place,
            geometry
                .byte_offset
                .checked_add(offset)
                .ok_or_else(invalid)?,
            8,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        let load_prov = provenance_for(builder, row);
        builder.emit_load64(
            displacement.checked_add(offset).ok_or_else(invalid)?,
            pointer,
            output,
            load_prov,
        )?;
    }
    Ok([backing, length])
}
