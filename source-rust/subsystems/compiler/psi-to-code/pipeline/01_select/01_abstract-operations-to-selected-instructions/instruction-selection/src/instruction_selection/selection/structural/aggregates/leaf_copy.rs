// Lowers `StructuralLeafCopy`, `StoreStructuralField` (`reseat`), and owned-operand projections/copies, applying zero-copy aliasing when custody and mutability permit.

use super::super::runtime_address::{cross_references, footprint, projection_origin, scale};
use super::super::{Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::aggregate_result_input::block_home;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    ReferenceSourceGeometry, case_projection, leaf_copy_geometry, reference_formation_geometry_at,
    reference_source_geometry_at,
};
use selected_instructions::VirtualRegisterId;

// Lazily computes per-`copy()` source metadata at most once across the four
// alias checks, vector-SSA path, fallback copy body, and owned-copy check.
struct CopyLookup<'input> {
    root_type: Option<Option<semantic_vocabulary::StructuralTypeId>>,
    parameter: Option<Option<&'input terminal_psi::StructuralParameterDeclaration>>,
    ordinary_geometry: Option<Option<ReferenceSourceGeometry>>,
    source_unique_pointer: Option<Option<VirtualRegisterId>>,
}

impl<'input> CopyLookup<'input> {
    fn new() -> Self {
        Self {
            root_type: None,
            parameter: None,
            ordinary_geometry: None,
            source_unique_pointer: None,
        }
    }

    fn root_type(
        &mut self,
        function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
        source: semantic_vocabulary::PlaceId,
    ) -> Option<semantic_vocabulary::StructuralTypeId> {
        *self.root_type.get_or_insert_with(|| {
            crate::instruction_selection::selection::reference_input::root_type(function, source)
        })
    }

    fn parameter(
        &mut self,
        function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
        source: semantic_vocabulary::PlaceId,
    ) -> Option<&'input terminal_psi::StructuralParameterDeclaration> {
        *self.parameter.get_or_insert_with(|| {
            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                function, source,
            )
        })
    }

    fn ordinary_geometry(
        &mut self,
        function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
        source: semantic_vocabulary::PlaceId,
        segments: &[terminal_psi::StructuralPathSegment],
        result_type: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&ReferenceSourceGeometry> {
        if self.ordinary_geometry.is_none() {
            let root = self.root_type(function, source);
            let parameter = self.parameter(function, source);
            let computed = root.and_then(|root| {
                leaf_copy_geometry(root, parameter, segments, result_type, function.geometry())
            });
            self.ordinary_geometry = Some(computed);
        }
        self.ordinary_geometry.as_ref().and_then(Option::as_ref)
    }

    fn source_unique_pointer(
        &mut self,
        pointers: &[(semantic_vocabulary::PlaceId, VirtualRegisterId)],
        source: semantic_vocabulary::PlaceId,
    ) -> Option<VirtualRegisterId> {
        *self
            .source_unique_pointer
            .get_or_insert_with(|| unique_pointer(pointers, source))
    }
}

pub(crate) fn copy(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        shape,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    let mut lookup = CopyLookup::new();
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && shape.byte_size == vec_spec.total_bytes
        && !super::place_aliasing::is_view_descriptor(function, result.structural_type)
    {
        if indices.is_empty()
            && (*byte_offset).is_multiple_of(vec_spec.chunk_bytes)
            && builder.transport.forward_packed_vector_slice(
                *source,
                *byte_offset,
                vec_spec.total_bytes,
                result.place,
            )
        {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            return Ok(());
        }
        let resolved_load_source = match path {
            operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments)
                if !segments.is_empty() =>
            {
                let geometry = lookup
                    .ordinary_geometry(function, *source, segments, result.structural_type)
                    .filter(|candidate| candidate.readable)
                    .ok_or(invalid())?;
                let (input, remaining) = projection_origin(
                    function,
                    builder,
                    row,
                    *source,
                    *byte_offset,
                    geometry.pointer_slots.as_slice(),
                )?;
                if let Some(input) = input {
                    let (input, leaf_index) =
                        cross_references(builder, row, *source, input, indices, remaining)?;
                    let leaf_indices = indices.get(leaf_index..).ok_or(invalid())?;
                    let scaled_input =
                        scale(builder, row, *source, *byte_offset, input, leaf_indices)?;
                    Some((scaled_input, leaf_indices))
                } else {
                    None
                }
            }
            operation_operands::structural_stores::StructuralCopyPath::Ordinary(_)
            | operation_operands::structural_stores::StructuralCopyPath::Case(_) => {
                if *byte_offset == 0 && indices.is_empty() {
                    builder
                        .transport
                        .pointers
                        .iter()
                        .find(|(place, _)| *place == *source)
                        .map(|(_, pointer)| (*pointer, &[][..]))
                } else {
                    None
                }
            }
        };
        if let Some((input, leaf_indices)) = resolved_load_source {
            let load_provenance = super::super::provenance_for(builder, row);
            super::super::vector_ssa::emit_load_into_packed_vectors(
                builder,
                crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                load_provenance,
                CopyEnd {
                    place: *source,
                    pointer: input,
                    byte_offset: *byte_offset,
                    elements: leaf_indices,
                },
                result.place,
                vec_spec,
            )?;
            return Ok(());
        }
    }
    // Try four zero-copy alias paths before allocating a fresh local slot:
    // 1) shared-borrow parameter descriptors,
    // 2) immutable plain aggregates (or constant-offset sub-fields),
    // 3) register-fragment-resident immutable aggregates,
    // 4) same-block unmutated leaf copies with no intervening memory writes.
    // Whenever an alias emits zero instructions, fold the operation and its
    // work settlements into `pending_provenance` so accounting is preserved.
    if let Some(pointer) = shared_parameter_alias(function, row, builder, &mut lookup) {
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    if let Some((pointer, emitted_instruction)) =
        immutable_copy_alias(function, row, builder, &mut lookup)?
    {
        if !emitted_instruction {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
        }
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    if fragment_copy_alias(function, row, builder) {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    if let Some((pointer, emitted_instruction)) =
        same_block_leaf_copy_alias(function, row, builder, &mut lookup)?
    {
        if !emitted_instruction {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            for index in indices.iter() {
                builder
                    .pending_provenance
                    .extend_values([index.operand.value]);
                builder
                    .pending_provenance
                    .extend_obligations([index.obligation]);
            }
        }
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && indices.is_empty()
        && (*byte_offset).is_multiple_of(vec_spec.chunk_bytes)
        && (shape.byte_size == vec_spec.total_bytes
            || (*byte_offset == 0
                && builder
                    .transport
                    .vector_ssa
                    .view_length(result.place)
                    .is_some()))
    {
        if builder.transport.forward_packed_vector_slice(
            *source,
            *byte_offset,
            vec_spec.total_bytes,
            result.place,
        ) {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            return Ok(());
        }
        let referent_input = match path {
            operation_operands::structural_stores::StructuralCopyPath::Ordinary(segs)
                if !segs.is_empty() =>
            {
                let geometry = lookup
                    .ordinary_geometry(function, *source, segs, result.structural_type)
                    .filter(|grant| grant.readable)
                    .ok_or(invalid())?;
                let (input, remaining) = projection_origin(
                    function,
                    builder,
                    row,
                    *source,
                    *byte_offset,
                    geometry.pointer_slots.as_slice(),
                )?;
                if let Some(input) = input {
                    let (input, leaf_index) =
                        cross_references(builder, row, *source, input, indices, remaining)?;
                    if leaf_index == indices.len() {
                        Some(input)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            operation_operands::structural_stores::StructuralCopyPath::Ordinary(_)
            | operation_operands::structural_stores::StructuralCopyPath::Case(_) => builder
                .transport
                .pointers
                .iter()
                .find(|(place, _)| *place == *source)
                .map(|(_, pointer)| *pointer),
        };
        if let Some(input) = referent_input {
            let load_provenance = super::super::provenance_for(builder, row);
            super::super::vector_ssa::emit_load_into_packed_vectors(
                builder,
                crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                load_provenance,
                CopyEnd {
                    place: *source,
                    pointer: input,
                    byte_offset: *byte_offset,
                    elements: &[],
                },
                result.place,
                vec_spec,
            )?;
            return Ok(());
        }
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    if shape.byte_size == 0 {
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    let case_geometry = match path {
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(path)
            if !path.is_empty() =>
        {
            function.structural.as_ref().ok_or(invalid())?;
            lookup
                .ordinary_geometry(function, *source, path, result.structural_type)
                .filter(|geometry| geometry.readable)
                .ok_or(invalid())?;
            None
        }
        operation_operands::structural_stores::StructuralCopyPath::Case(path) => {
            function.structural.as_ref().ok_or(invalid())?;
            let root = lookup.root_type(function, *source).ok_or(invalid())?;
            Some(case_projection(root, path, function.geometry()).ok_or(invalid())?)
        }
        _ => None,
    };
    let has_geometry = matches!(
        path,
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments)
            if !segments.is_empty()
    ) || case_geometry.is_some();
    let pointer_slots = if let Some(ref geometry) = case_geometry {
        geometry.pointer_slots.as_slice()
    } else if has_geometry {
        lookup
            .ordinary_geometry
            .as_ref()
            .and_then(Option::as_ref)
            .map_or(&[][..], |geometry| geometry.pointer_slots.as_slice())
    } else {
        &[][..]
    };
    let (input, pointer_slots) = if has_geometry {
        projection_origin(function, builder, row, *source, *byte_offset, pointer_slots)?
    } else {
        let input = builder
            .transport
            .pointers
            .iter()
            .find(|(place, _)| *place == *source)
            .map(|(_, pointer)| *pointer);
        (input, pointer_slots)
    };
    let Some(input) = input else {
        let destination = CopyEnd {
            place: result.place,
            pointer,
            byte_offset: 0,
            elements: &[],
        };
        if *byte_offset == 0 && indices.is_empty() {
            let store_provenance = super::super::provenance_for(builder, row);
            if super::super::vector_ssa::emit_store_from_packed_vectors(
                builder,
                crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                store_provenance,
                *source,
                &destination,
                shape.byte_size,
            )? {
                builder.transport.pointers.push((result.place, pointer));
                return Ok(());
            }
        }
        copy_from_fragments(
            function,
            row,
            source,
            CopyEnd {
                place: result.place,
                pointer,
                byte_offset: 0,
                elements: &[],
            },
            *byte_offset,
            *shape,
            indices,
            builder,
        )?;
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    };
    let (input, leaf_index) =
        cross_references(builder, row, *source, input, indices, pointer_slots)?;
    let indices = indices.get(leaf_index..).ok_or(invalid())?;
    let input = scale(builder, row, *source, *byte_offset, input, indices)?;
    let start = builder.instructions.len();
    copy_bytes(
        builder,
        row,
        CopyEnd {
            place: *source,
            pointer: input,
            byte_offset: *byte_offset,
            elements: indices,
        },
        CopyEnd {
            place: result.place,
            pointer,
            byte_offset: 0,
            elements: &[],
        },
        shape.byte_size,
    )?;
    if owned_parameter_copy(function, row, &mut lookup) {
        let range = |at: usize| u32::try_from(at).map_err(|_| invalid());
        builder
            .transport
            .owned_copies
            .push(super::super::OwnedCopy {
                operation: row.operation,
                slot,
                place: result.place,
                source: input,
                instructions: range(start)?..range(builder.instructions.len())?,
            });
    }
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}

/// A whole copy of an owned block parameter of a copyable type, the
/// candidate `shared_parameters::share` may dissolve.
fn owned_parameter_copy<'input>(
    function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    row: &LegalizedScalarInstruction,
    lookup: &mut CopyLookup<'input>,
) -> bool {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return false;
    };
    let whole = matches!(
        path,
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(path)
            if path.is_empty()
    );
    if !whole
        || *byte_offset != 0
        || !indices.is_empty()
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
    {
        return false;
    }
    lookup
        .parameter(function, *source)
        .is_some_and(|parameter| {
            parameter.access == terminal_psi::StructuralAccess::Owned
                && parameter.structural_type == result.structural_type
        })
}

fn unique_pointer(
    pointers: &[(semantic_vocabulary::PlaceId, VirtualRegisterId)],
    target: semantic_vocabulary::PlaceId,
) -> Option<VirtualRegisterId> {
    let mut found: Option<VirtualRegisterId> = None;
    for &(place, pointer) in pointers {
        if place == target {
            if found.is_some() {
                return None;
            }
            found = Some(pointer);
        }
    }
    found
}

/// A whole copy of a shared-borrow parameter's descriptor reuses the
/// parameter's storage instead of copying 16 bytes into a new slot.
///
/// A loop that passes a view on unchanged (`walk(view, k + 1)`) copies the
/// view into a fresh place and then into the next state's parameter, two
/// descriptor copies per transition. Neither copy can change a byte: a
/// shared-borrow descriptor is never written by the body, and the
/// parameter's slot is written only by edges entering its own block. The
/// copy is defined in a block that block dominates, so every use of the
/// copy is reached without passing such an edge after the copy, and reads
/// through the parameter's pointer see the copied bytes. The edge that
/// passes the copy back to the same parameter then becomes an identity
/// transfer (see `descriptors::store_direct`).
fn shared_parameter_alias<'input>(
    function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    row: &LegalizedScalarInstruction,
    builder: &Builder<'_>,
    lookup: &mut CopyLookup<'input>,
) -> Option<VirtualRegisterId> {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return None;
    };
    let whole = matches!(
        path,
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(path)
            if path.is_empty()
    );
    if !whole
        || *byte_offset != 0
        || !indices.is_empty()
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
    {
        return None;
    }
    let parameter = lookup.parameter(function, *source)?;
    if parameter.access != terminal_psi::StructuralAccess::SharedBorrow
        || parameter.structural_type != result.structural_type
    {
        return None;
    }
    let _signature = function.structural.as_ref()?;
    let copied = terminal_semantics::descriptor_results::descriptor_value_access_in(
        function.declarations(),
        result.structural_type,
        result.multiplicity,
    )?;
    if copied != terminal_psi::StructuralAccess::SharedBorrow {
        return None;
    }
    lookup.source_unique_pointer(&builder.transport.pointers, *source)
}

/// A whole-place or constant-offset sub-field copy of an immutable plain
/// aggregate reuses the source's pointer (adjusted by `byte_offset` when
/// non-zero) instead of allocating a fresh stack slot and copying its bytes.
fn immutable_copy_alias<'input>(
    function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    lookup: &mut CopyLookup<'input>,
) -> Result<Option<(VirtualRegisterId, bool)>, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        shape,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return Ok(None);
    };
    let operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments) = path else {
        return Ok(None);
    };
    if shape.byte_size == 0
        || !indices.is_empty()
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        || !builder
            .transport
            .place_aliasing
            .is_immutable_result(result.place)
        || !builder
            .transport
            .place_aliasing
            .is_immutable_source(*source)
        || super::place_aliasing::is_view_descriptor(function, result.structural_type)
    {
        return Ok(None);
    }
    let Some(root) = lookup.root_type(function, *source) else {
        return Ok(None);
    };
    if super::place_aliasing::is_view_descriptor(function, root) {
        return Ok(None);
    }
    let Ok(src_shape) = function.geometry().shape(root) else {
        return Ok(None);
    };
    if segments.is_empty() {
        if *byte_offset != 0
            || src_shape.byte_size < shape.byte_size
            || src_shape.alignment < shape.alignment
        {
            return Ok(None);
        }
    } else {
        if function.structural.is_none() {
            return Ok(None);
        }
        let Some(geometry) =
            lookup.ordinary_geometry(function, *source, segments, result.structural_type)
        else {
            return Ok(None);
        };
        if !geometry.readable
            || !geometry.pointer_slots.is_empty()
            || !geometry.elements.is_empty()
            || geometry.byte_offset != *byte_offset
            || byte_offset
                .checked_add(shape.byte_size)
                .is_none_or(|end| end > src_shape.byte_size)
            || src_shape.alignment < shape.alignment
            || !byte_offset.is_multiple_of(u32::from(shape.alignment))
        {
            return Ok(None);
        }
    }
    let Some(pointer) = lookup.source_unique_pointer(&builder.transport.pointers, *source) else {
        return Ok(None);
    };
    if *byte_offset == 0 {
        return Ok(Some((pointer, false)));
    }
    let adjusted = super::super::encoded_scalar::backing_address(
        builder,
        row,
        result.place,
        pointer,
        *byte_offset,
    )?;
    Ok(Some((adjusted, true)))
}

/// A same-block `StructuralLeafCopy` whose unmutated result never escapes its
/// defining block and sees no intervening memory mutation before its last use
/// aliases the computed source projection address directly, avoiding both the
/// local stack slot and the intermediate byte copy.
fn same_block_leaf_copy_alias<'input>(
    function: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    lookup: &mut CopyLookup<'input>,
) -> Result<Option<(VirtualRegisterId, bool)>, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        shape,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return Ok(None);
    };
    let operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments) = path else {
        return Ok(None);
    };
    if shape.byte_size == 0
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        || !builder
            .transport
            .place_aliasing
            .is_same_block_unmutated_leaf_copy(row.operation, result.place)
        || function.structural.is_none()
        || super::place_aliasing::is_view_descriptor(function, result.structural_type)
    {
        return Ok(None);
    }
    let Some(root) = lookup.root_type(function, *source) else {
        return Ok(None);
    };
    let has_geometry = if segments.is_empty() {
        if *byte_offset != 0
            || !indices.is_empty()
            || super::place_aliasing::is_view_descriptor(function, root)
        {
            return Ok(None);
        }
        let Ok(src_shape) = function.geometry().shape(root) else {
            return Ok(None);
        };
        if src_shape.byte_size < shape.byte_size || src_shape.alignment < shape.alignment {
            return Ok(None);
        }
        false
    } else {
        let Some(geom) = lookup
            .ordinary_geometry(function, *source, segments, result.structural_type)
            .filter(|geom| geom.readable)
        else {
            return Ok(None);
        };
        if geom.byte_offset != *byte_offset
            || geom.pointer_slots.iter().any(|slot| slot.scalar_descriptor)
            || !crate::instruction_selection::structural_inputs::runtime_indices_match(
                indices,
                &geom.elements,
            )
            || !byte_offset.is_multiple_of(u32::from(shape.alignment))
            || !indices
                .iter()
                .all(|index| index.stride.is_multiple_of(u32::from(shape.alignment)))
        {
            return Ok(None);
        }
        let Ok(region_decl) = function.geometry().declaration(geom.region_root) else {
            return Ok(None);
        };
        let backing_alignment = match &region_decl.shape {
            terminal_psi::StructuralTypeShape::ElementView { element, .. } => {
                let Ok(elem_shape) = function.geometry().shape(*element) else {
                    return Ok(None);
                };
                elem_shape.alignment
            }
            other @ terminal_psi::StructuralTypeShape::Opaque
            | other @ terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | other @ terminal_psi::StructuralTypeShape::Reference { .. }
            | other @ terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | other @ terminal_psi::StructuralTypeShape::ByteSequence(_)
            | other @ terminal_psi::StructuralTypeShape::Record { .. }
            | other @ terminal_psi::StructuralTypeShape::FixedArray { .. }
            | other @ terminal_psi::StructuralTypeShape::Sum { .. }
            | other @ terminal_psi::StructuralTypeShape::Mixed { .. }
            | other @ terminal_psi::StructuralTypeShape::TargetSum { .. }
            | other @ terminal_psi::StructuralTypeShape::AtomicCell(_)
            | other @ terminal_psi::StructuralTypeShape::TypeParameter
                if other.is_borrowed_byte_carrier() =>
            {
                1
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::Mixed { .. }
            | terminal_psi::StructuralTypeShape::TargetSum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => {
                let Ok(region_shape) = function.geometry().shape(geom.region_root) else {
                    return Ok(None);
                };
                region_shape.alignment
            }
        };
        if backing_alignment < shape.alignment {
            return Ok(None);
        }
        true
    };

    let before_instructions = builder.instructions.len();
    let (input, pointer_slots) = if has_geometry {
        let pointer_slots = lookup
            .ordinary_geometry
            .as_ref()
            .and_then(Option::as_ref)
            .map_or(&[][..], |geom| geom.pointer_slots.as_slice());
        projection_origin(function, builder, row, *source, *byte_offset, pointer_slots)?
    } else {
        let Some(pointer) = lookup.source_unique_pointer(&builder.transport.pointers, *source)
        else {
            return Ok(None);
        };
        (Some(pointer), &[][..])
    };
    let Some(input) = input else {
        return Ok(None);
    };
    let (input, leaf_index) =
        cross_references(builder, row, *source, input, indices, pointer_slots)?;
    let leaf_indices = indices.get(leaf_index..).ok_or(invalid())?;
    let input = scale(builder, row, *source, *byte_offset, input, leaf_indices)?;
    let input = if *byte_offset == 0 {
        input
    } else {
        super::super::encoded_scalar::backing_address(
            builder,
            row,
            result.place,
            input,
            *byte_offset,
        )?
    };
    Ok(Some((
        input,
        builder.instructions.len() > before_instructions,
    )))
}

/// A whole-place copy of a fragment-resident immutable aggregate forwards the
/// source's register fragments directly when the copy itself needs no memory home.
fn fragment_copy_alias(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> bool {
    let LegalizedScalarInstructionKind::StructuralLeafCopy {
        result,
        source,
        byte_offset,
        shape,
        indices,
        path,
        ..
    } = &row.kind
    else {
        return false;
    };
    let whole = matches!(
        path,
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments)
            if segments.is_empty()
    );
    if !whole
        || *byte_offset != 0
        || shape.byte_size == 0
        || !indices.is_empty()
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        || !builder
            .transport
            .place_aliasing
            .is_fragment_eligible(result.place)
        || !builder
            .transport
            .place_aliasing
            .is_immutable_source(*source)
        || super::place_aliasing::is_view_descriptor(function, result.structural_type)
        || builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == *source)
    {
        return false;
    }
    let mut stack = [super::super::TransportFragment {
        place: *source,
        byte_offset: 0,
        byte_size: 0,
        register: VirtualRegisterId(0),
    }; 8];
    let mut stack_len = 0usize;
    let mut spill: Vec<super::super::TransportFragment> = Vec::new();
    let mut previous_offset = 0u32;
    let mut needs_sort = false;
    for &fragment in &builder.transport.fragments {
        if fragment.place != *source || fragment.byte_size == 0 {
            continue;
        }
        if builder.registers[fragment.register.0 as usize].class != builder.class {
            return false;
        }
        if (stack_len > 0 || !spill.is_empty()) && fragment.byte_offset < previous_offset {
            needs_sort = true;
        }
        previous_offset = fragment.byte_offset;
        if spill.is_empty() && stack_len < stack.len() {
            stack[stack_len] = fragment;
            stack_len += 1;
        } else {
            if spill.is_empty() {
                spill.extend_from_slice(&stack[..stack_len]);
            }
            spill.push(fragment);
        }
    }
    let fragments: &mut [super::super::TransportFragment] = if !spill.is_empty() {
        spill.as_mut_slice()
    } else if stack_len > 0 {
        &mut stack[..stack_len]
    } else {
        return false;
    };
    if needs_sort {
        fragments.sort_unstable_by_key(|fragment| fragment.byte_offset);
    }
    let mut cursor = 0u32;
    for fragment in fragments.iter() {
        let Some(end) = fragment.byte_offset.checked_add(fragment.byte_size) else {
            return false;
        };
        if fragment.byte_offset != cursor || end > shape.byte_size {
            return false;
        }
        cursor = end;
    }
    if cursor != shape.byte_size {
        return false;
    }
    for &fragment in fragments.iter() {
        builder
            .transport
            .fragments
            .push(super::super::TransportFragment {
                place: result.place,
                ..fragment
            });
    }
    true
}

pub(crate) fn reseat(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StoreStructuralField {
        streaming,
        destination,
        path,
        field,
        value,
        byte_offset,
        shape,
        indices,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    if row.result.is_some() {
        return Err(invalid());
    }
    let (destination_admits, destination_parameter) = match destination {
        operation_operands::structural_stores::StructuralWindowRoot::Parameter(destination) => {
            let parameter =
                crate::instruction_selection::selection::arrival_parameter_input::parameter(
                    source,
                    destination.place,
                );
            let admits = matches!(
                destination.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) && (parameter == Some(destination)
                || (parameter.is_none()
                    && (source.structural.as_ref().is_some_and(|signature| {
                        signature
                            .parameters
                            .iter()
                            .any(|candidate| candidate.semantic == *destination)
                    }) || source
                        .blocks
                        .iter()
                        .any(|block| block.structural_parameters.contains(destination)))));
            (admits, parameter)
        }
        operation_operands::structural_stores::StructuralWindowRoot::OwnedResult { .. } => {
            (true, None)
        }
        operation_operands::structural_stores::StructuralWindowRoot::OwnedBlockParameter {
            block,
            parameter,
        } => {
            let matched = block_home(source, parameter.place) == Some((*block, parameter));
            (matched, matched.then_some(parameter))
        }
    };
    if !destination_admits {
        return Err(invalid());
    }
    if shape.byte_size == 0 {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    if builder.transport.place_aliasing.is_deferred_store(
        row.operation,
        destination.place(),
        *value,
    ) {
        let mut matched_pointer: Option<VirtualRegisterId> = None;
        for &(place, pointer) in &builder.transport.pointers {
            if place == *value {
                if matched_pointer.is_some() {
                    return Err(invalid());
                }
                matched_pointer = Some(pointer);
            }
        }
        if let Some(pointer) = matched_pointer {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            builder
                .transport
                .pointers
                .push((destination.place(), pointer));
            return Ok(());
        }
        let existing_len = builder.transport.fragments.len();
        let mut forwarded_any = false;
        for entry_index in 0..existing_len {
            let mut fragment = builder.transport.fragments[entry_index];
            if fragment.place == *value {
                fragment.place = destination.place();
                builder.transport.fragments.push(fragment);
                forwarded_any = true;
            }
        }
        if forwarded_any {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            return Ok(());
        }
        if builder
            .transport
            .forward_packed_vectors(*value, destination.place())
        {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            return Ok(());
        }
        return Err(invalid());
    }
    source.structural.as_ref().ok_or(invalid())?;
    let types = source.geometry();
    let projection = terminal_semantics::structural_window_projection(
        types.iter(),
        destination.structural_type(),
        path,
        *field,
    )
    .ok_or(invalid())?;
    let geometry = reference_source_geometry_at(
        destination.structural_type(),
        destination_parameter,
        &projection.path,
        types,
    )
    .ok_or(invalid())?;
    if geometry.byte_offset != *byte_offset
        || !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
    {
        return Err(invalid());
    }
    // A whole descriptor store writes its own header. Only explicit
    // backing projections may load and follow the descriptor's pointer.
    let (root, leaf_index) = super::super::descriptor_operands::stored_address(
        source,
        builder,
        row,
        destination.place(),
        &projection.path,
        indices,
        &geometry,
    )?;
    let indices = indices.get(leaf_index..).ok_or_else(invalid)?;
    let destination = CopyEnd {
        place: destination.place(),
        pointer: root,
        byte_offset: *byte_offset,
        elements: indices,
    };
    let home = builder
        .transport
        .pointers
        .iter()
        .find(|(place, _)| *place == *value)
        .map(|(_, pointer)| *pointer);
    if home.is_none()
        && !*streaming
        && builder
            .transport
            .place_aliasing
            .is_direct_zero_store(row.operation, *value)
    {
        return super::super::zero_fill::zero_copy_end(builder, row, destination, shape.byte_size);
    }
    let Some(home) = home else {
        let store_provenance = super::super::provenance_for(builder, row);
        if super::super::vector_ssa::emit_store_from_packed_vectors(
            builder,
            crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
            store_provenance,
            *value,
            &destination,
            shape.byte_size,
        )? {
            return Ok(());
        }
        return copy_from_fragments(source, row, value, destination, 0, *shape, &[], builder);
    };
    let from = CopyEnd {
        place: *value,
        pointer: home,
        byte_offset: 0,
        elements: &[],
    };
    if *streaming && builder.constraints.streaming_copy.is_some() {
        let copy_provenance = super::super::provenance_for(builder, row);
        return super::super::byte_copy::bulk(
            builder,
            crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
            copy_provenance,
            from,
            destination,
            shape.byte_size,
            true,
        );
    }
    copy_bytes(builder, row, from, destination, shape.byte_size)
}

pub(crate) use super::super::byte_copy::CopyEnd;

pub(crate) fn copy_operand(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    argument: &terminal_psi::StructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    destination: CopyEnd<'_>,
    shape: calling_conventions::ValueShape,
) -> Result<(), SelectedInstructionError> {
    if argument.access != terminal_psi::StructuralAccess::Owned {
        return Err(SelectedInstructionError::custody_because(
            "aggregate operand copy requires owned input",
        ));
    }
    if shape.byte_size == 0 {
        return Ok(());
    }
    let projected = project_operand(source, row, builder, argument, indices)?;
    let Some(input) = projected.pointer else {
        if projected.byte_offset == 0 && projected.indices.is_empty() {
            let store_provenance = super::super::provenance_for(builder, row);
            if super::super::vector_ssa::emit_store_from_packed_vectors(
                builder,
                crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                store_provenance,
                argument.place,
                &destination,
                shape.byte_size,
            )? {
                return Ok(());
            }
        }
        return copy_from_fragments(
            source,
            row,
            &argument.place,
            destination,
            projected.byte_offset,
            shape,
            projected.indices,
            builder,
        );
    };
    copy_bytes(
        builder,
        row,
        CopyEnd {
            place: argument.place,
            pointer: input,
            byte_offset: projected.byte_offset,
            elements: projected.indices,
        },
        destination,
        shape.byte_size,
    )
}

pub(crate) struct ProjectedOperand<'indices> {
    pub pointer: Option<VirtualRegisterId>, // `None` when the operand lives purely in `builder.transport.fragments`.
    pub byte_offset: u32, // Constant byte displacement within the projected region.
    pub indices: &'indices [legalized_operations::LegalizedRuntimeIndexOperand], // Remaining unconsumed runtime array indices.
}

pub(crate) fn project_operand<'indices>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    argument: &terminal_psi::StructuralArgument,
    indices: &'indices [legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<ProjectedOperand<'indices>, SelectedInstructionError> {
    source.structural.as_ref().ok_or_else(invalid)?;
    let root =
        crate::instruction_selection::selection::reference_input::root_type(source, argument.place)
            .ok_or_else(invalid)?;
    let geometry = reference_formation_geometry_at(
        root,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(
            source,
            argument.place,
        ),
        &argument.path,
        source.geometry(),
    )
    .ok_or_else(invalid)?;
    if !geometry.readable
        || !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
    {
        return Err(SelectedInstructionError::custody_because(
            "aggregate operand lost its readable projection or selectors",
        ));
    }
    let referent_field_path = matches!(
        argument.path.first(),
        Some(terminal_psi::StructuralPathSegment::Referent)
    ) && argument.path[1..]
        .iter()
        .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)));
    if (geometry.pointer_slots.is_empty()
        || (referent_field_path && geometry.pointer_slots.len() == 1))
        && indices.is_empty()
        && builder.transport.has_packed_vector(argument.place)
    {
        return Ok(ProjectedOperand {
            pointer: None,
            byte_offset: geometry.byte_offset,
            indices,
        });
    }
    let (input, pointer_slots) = if argument.path.is_empty() {
        (
            builder
                .transport
                .pointers
                .iter()
                .find(|(place, _)| *place == argument.place)
                .map(|(_, pointer)| *pointer),
            &[][..],
        )
    } else {
        projection_origin(
            source,
            builder,
            row,
            argument.place,
            geometry.byte_offset,
            &geometry.pointer_slots,
        )?
    };
    let Some(input) = input else {
        return Ok(ProjectedOperand {
            pointer: None,
            byte_offset: geometry.byte_offset,
            indices,
        });
    };
    let (input, consumed) =
        cross_references(builder, row, argument.place, input, indices, pointer_slots)?;
    let indices = indices.get(consumed..).ok_or_else(invalid)?;
    let input = scale(
        builder,
        row,
        argument.place,
        geometry.byte_offset,
        input,
        indices,
    )?;
    Ok(ProjectedOperand {
        pointer: Some(input),
        byte_offset: geometry.byte_offset,
        indices,
    })
}

fn copy_bytes(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    let copy_provenance = super::super::provenance_for(builder, row);
    super::super::byte_copy::copy(
        builder,
        crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(
            row,
        ),
        copy_provenance,
        from,
        to,
        byte_size,
    )
}

fn copy_from_fragments(
    _source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    place: &semantic_vocabulary::PlaceId,
    destination: CopyEnd<'_>,
    byte_offset: u32,
    shape: calling_conventions::ValueShape,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    if !indices.is_empty() {
        return Err(invalid());
    }
    let leaf_end = byte_offset
        .checked_add(shape.byte_size)
        .ok_or_else(invalid)?;
    let mut stack = [super::super::TransportFragment {
        place: *place,
        byte_offset: 0,
        byte_size: 0,
        register: VirtualRegisterId(0),
    }; 8];
    let mut stack_len = 0usize;
    let mut spill: Vec<super::super::TransportFragment> = Vec::new();
    let mut previous_offset = 0u32;
    let mut needs_sort = false;
    for &fragment in &builder.transport.fragments {
        if fragment.place != *place {
            continue;
        }
        let Some(end) = fragment.byte_offset.checked_add(fragment.byte_size) else {
            continue;
        };
        if end <= byte_offset || fragment.byte_offset >= leaf_end {
            continue;
        }
        if (stack_len > 0 || !spill.is_empty()) && fragment.byte_offset < previous_offset {
            needs_sort = true;
        }
        previous_offset = fragment.byte_offset;
        if spill.is_empty() && stack_len < stack.len() {
            stack[stack_len] = fragment;
            stack_len += 1;
        } else {
            if spill.is_empty() {
                spill.extend_from_slice(&stack[..stack_len]);
            }
            spill.push(fragment);
        }
    }
    let fragments: &mut [super::super::TransportFragment] = if !spill.is_empty() {
        spill.as_mut_slice()
    } else if stack_len > 0 {
        &mut stack[..stack_len]
    } else {
        return Err(invalid());
    };
    if needs_sort {
        fragments.sort_unstable_by_key(|fragment| fragment.byte_offset);
    }
    let mut cursor = byte_offset;
    for fragment in fragments.iter() {
        let fragment_end = fragment
            .byte_offset
            .checked_add(fragment.byte_size)
            .ok_or_else(invalid)?;
        if fragment.byte_size == 0 || fragment.byte_offset != cursor || fragment_end > leaf_end {
            return Err(invalid());
        }
        cursor = fragment_end;
    }
    if cursor != leaf_end {
        return Err(invalid());
    }
    for &fragment in fragments.iter() {
        let fragment_offset = fragment.byte_offset;
        let width = fragment.byte_size;
        let value = fragment.register;
        let offset = destination
            .byte_offset
            .checked_add(fragment_offset - byte_offset)
            .ok_or_else(invalid)?;
        let (pointer, displacement) = super::super::memory_pointer(
            builder,
            row,
            destination.place,
            destination.pointer,
            offset,
            width,
        )?;
        footprint(
            builder,
            row,
            destination.place,
            offset,
            width,
            destination.elements,
            super::super::runtime_address::Written::Structural,
        )?;
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        crate::instruction_selection::selection::construction::scalar_graph::aggregate_memory::store(
            builder,
            pointer,
            value,
            displacement,
            width,
            Default::default(),
        )?;
    }
    Ok(())
}
