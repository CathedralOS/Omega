// Lowers byte-sequence and element-view subslices into register-tracked view homes, spilling a 16-byte descriptor only when required.

use super::super::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstructionKind, ScalarType,
    SelectedInstructionKind, SelectedInstructionProvenance, obligation_provenance,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    ByteViewHomes, invalid, scale_by_stride_lazy, transport_register,
};
use crate::instruction_selection::selection::element_view_homes::ElementViewHomes;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

/// Select a byte-sequence or element-view subslice `source[start..end]`.
/// Both views keep a backing pointer, a byte offset into it and a length;
/// an element view scales `start` by its element stride first.
pub(crate) fn create(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let (LegalizedScalarInstructionKind::ByteSequenceSubslice {
        result,
        source,
        indices,
        start,
        end,
        length,
        obligation,
        accepted_fact,
    }
    | LegalizedScalarInstructionKind::ElementViewSubslice {
        result,
        source,
        indices,
        start,
        end,
        length,
        obligation,
        accepted_fact,
    }) = row.payload()
    else {
        return Err(invalid());
    };
    let elements = matches!(
        *row.payload(),
        LegalizedScalarInstructionKind::ElementViewSubslice { .. }
    );
    let element_type = if elements {
        let signature = function.structural.as_ref().ok_or_else(|| invalid())?;
        let (geometry, _) = super::super::descriptor_operands::source_geometry(function, source)
            .ok_or_else(|| invalid())?;
        let matched_element = signature
            .structural_type(geometry.selected)
            .zip(signature.structural_type(result.structural_type))
            .and_then(|(source_decl, result_decl)| {
                match (&source_decl.shape, &result_decl.shape) {
                    (
                        terminal_psi::StructuralTypeShape::ElementView {
                            element: source_elem,
                            ..
                        },
                        terminal_psi::StructuralTypeShape::ElementView {
                            element: result_elem,
                            ..
                        },
                    ) if source_elem == result_elem => Some(*source_elem),
                    _ => None,
                }
            });
        if crate::instruction_selection::selection::established_view_input::view_access(
            function,
            result.place,
        )
        .is_none()
        {
            return Err(SelectedInstructionError::custody_because(
                "element subslice does not retain readable source descriptor access",
            ));
        }
        let Some(element) = matched_element else {
            return Err(invalid());
        };
        if result.projected_qualifications.iter().any(|row| {
            !matches!(
                row.path.first(),
                Some(terminal_psi::StructuralPathSegment::AllElements)
            )
        }) || builder.transport.element_view(result.place).is_some()
        {
            return Err(invalid());
        }
        Some(element)
    } else if super::super::descriptor_operands::source_geometry(function, source)
        .map(|(_, shape)| matches!(shape, terminal_psi::StructuralTypeShape::ByteSequence(_)))
        != Some(true)
        || crate::instruction_selection::selection::established_view_input::view_access(
            function,
            result.place,
        )
        .is_none()
        || !result.projected_qualifications.is_empty()
        || builder
            .transport
            .views
            .iter()
            .any(|view| view.place == result.place)
    {
        return Err(invalid());
    } else {
        None
    };
    if row.result.is_some()
        || !result.qualifications.is_empty()
        || !result.claims.is_empty()
        || builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == result.place)
    {
        return Err(invalid());
    }
    let integer =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?);
    let (_, start_register, _, start_type) = builder.resolve(*start).ok_or_else(|| invalid())?;
    let (_, end_register, _, end_type) = builder.resolve(*end).ok_or_else(|| invalid())?;
    let (_, _, _, length_type) = builder.resolve(*length).ok_or_else(|| invalid())?;
    if start_type.as_checking() != integer
        || end_type.as_checking() != integer
        || length_type.as_checking() != integer
    {
        return Err(invalid());
    }
    let stride = if let Some(element) = element_type {
        let elem_shape =
            crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                element,
                function.geometry(),
            )
            .ok_or_else(invalid)?;
        Some(
            crate::instruction_selection::structural_inputs::structural_reference_input::align(
                elem_shape.byte_size,
                elem_shape.alignment,
            )
            .filter(|stride| *stride != 0)
            .ok_or_else(invalid)?,
        )
    } else {
        None
    };
    if indices.is_empty()
        && source.path.is_empty()
        && source.access == terminal_psi::StructuralAccess::SharedBorrow
        && let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && {
            let slice_offset = builder.transport.vector_ssa.slice_offset(result.place);
            builder.transport.forward_packed_vector_slice(
                source.place,
                slice_offset,
                vec_spec.total_bytes,
                result.place,
            )
        }
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder.pending_provenance.extend_obligations([*obligation]);
        builder
            .pending_provenance
            .extend_values([*start, *end, *length]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    // A subslice of an established view of the same kind offsets into
    // that view's backing instead of re-deriving it from the source.
    let parent = if !source.path.is_empty() {
        None
    } else if elements {
        builder.transport.element_view(source.place).map(|parent| {
            (
                parent.backing_pointer,
                parent.byte_offset,
                parent.root_length,
                None,
            )
        })
    } else {
        builder.transport.view(source.place).map(|parent| {
            (
                parent.backing_pointer,
                parent.byte_offset,
                parent.root_length,
                Some(parent.root),
            )
        })
    };
    let backing = match parent {
        Some((backing, ..)) => backing,
        None => {
            super::super::descriptor_operands::backing(function, builder, row, source, indices)?
        }
    };
    let start_offset = match stride {
        Some(1) | None => start_register,
        Some(stride) => scale_by_stride_lazy(
            builder,
            result.place,
            0,
            start_register,
            u64::from(stride),
            true,
            || obligation_provenance(row, &[*start, *end, *length], &[*obligation]),
            || obligation_provenance(row, &[*start, *end, *length], &[*obligation]),
        )?,
    };
    let (byte_offset, root_length) = if let Some((_, parent_offset, root_length, _)) = parent {
        let byte_offset = transport_register(builder, result.place, 0)?;
        let handle = builder.payloads.exact_facts.push(*accepted_fact);
        builder.emit(
            SelectedInstructionKind::ExactAddI64 {
                obligation: *obligation,
                accepted_fact: handle,
            },
            builder.constraints.add_i64,
            &[parent_offset, start_offset, byte_offset],
            obligation_provenance(row, &[*start, *end, *length, root_length], &[*obligation]),
        )?;
        (byte_offset, root_length)
    } else {
        (start_offset, *length)
    };
    let view_length = transport_register(builder, result.place, 8)?;
    let handle = builder.payloads.exact_facts.push(*accepted_fact);
    builder.emit(
        SelectedInstructionKind::ExactSubtractI64 {
            obligation: *obligation,
            accepted_fact: handle,
        },
        builder.constraints.subtract_i64,
        &[end_register, start_register, view_length],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                values: vec![*start, *end, *length],
                obligations: vec![*obligation],
                work: row.work.to_vec(),
                ..Default::default()
            },
        ),
    )?;
    match stride {
        Some(element_stride) => builder.transport.push_element_view(ElementViewHomes {
            place: result.place,
            backing_pointer: backing,
            byte_offset,
            element_length: view_length,
            root_length,
            element_stride,
        }),
        None => builder.transport.push_view(ByteViewHomes {
            place: result.place,
            source: source.place,
            root: match parent {
                Some((.., root)) => root.flatten(),
                None => crate::instruction_selection::selection::byte_view_homes::own_view_root(
                    function,
                    source.place,
                ),
            },
            backing_pointer: backing,
            byte_offset,
            byte_length: view_length,
            root_length,
        }),
    }
    // Only allocate and populate a 16-byte stack descriptor if a downstream consumer
    // (such as a call or field store) requires the subslice's address in memory.
    if crate::instruction_selection::selection::established_view_input::requires_descriptor(
        function,
        result.place,
    ) {
        let slot = builder
            .transport
            .push_structural_local_slot(row.operation, result.place, 16, 8);
        let pointer = transport_register(builder, result.place, 0)?;
        builder.emit_byte_view_address(
            backing,
            byte_offset,
            pointer,
            obligation_provenance(row, &[*start, *end, *length, root_length], &[*obligation]),
        )?;
        super::super::local_storage::store(builder, row, slot, 0, pointer)?;
        super::super::local_storage::store(builder, row, slot, 8, view_length)?;
        let descriptor = super::super::local_storage::address(builder, row, slot, 0, 16, false)?;
        builder.transport.pointers.push((result.place, descriptor));
    }
    Ok(())
}
