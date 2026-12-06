use super::super::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    ScalarType, SelectedInstructionKind, SelectedInstructionProvenance, obligation_provenance,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::ByteViewHomes;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::element_view_homes::ElementViewHomes;
use semantic_vocabulary::IntegerValue;

/// Select a byte-sequence or element-view subslice `source[start..end]`.
/// Both views keep a backing pointer, a byte offset into it and a length;
/// an element view scales `start` by its element stride first.
pub(crate) fn create(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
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
    }) = &row.kind
    else {
        return Err(invalid());
    };
    let elements = matches!(
        row.kind,
        LegalizedScalarInstructionKind::ElementViewSubslice { .. }
    );
    if elements {
        let signature = function.structural.as_ref().ok_or_else(|| invalid())?;
        let (geometry, _) = super::super::descriptor_operands::source_geometry(function, source)
            .ok_or_else(|| invalid())?;
        let shape = |id| signature.structural_types.iter().find(|row| row.id == id);
        let same_element = shape(geometry.selected)
            .zip(shape(result.structural_type))
            .is_some_and(|(source, result)| {
                matches!((&source.shape, &result.shape),
            (terminal_psi::StructuralTypeShape::ElementView { element: source, .. },
             terminal_psi::StructuralTypeShape::ElementView { element: result, .. }) if source == result)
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
        if !same_element
            || result.projected_qualifications.iter().any(|row| {
                !matches!(
                    row.path.first(),
                    Some(terminal_psi::StructuralPathSegment::AllElements)
                )
            })
            || builder.transport.element_view(result.place).is_some()
        {
            return Err(invalid());
        }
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
    }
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
    let stride = if elements {
        Some(
            super::super::descriptor_operands::element_stride(function, source)
                .ok_or_else(|| invalid())?,
        )
    } else {
        None
    };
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
        Some(stride) => {
            let stride_register = transport_register(builder, result.place, 0)?;
            let scaled_start = transport_register(builder, result.place, 0)?;
            builder.emit_materialize_i64(
                IntegerValue::Unsigned(u128::from(stride)),
                stride_register,
                obligation_provenance(row, &[*start, *end, *length], &[*obligation]),
            )?;
            builder.emit(
                SelectedInstructionKind::WrappingMultiplyI64,
                builder.constraints.keys.multiply_i64,
                &[start_register, stride_register, scaled_start],
                obligation_provenance(row, &[*start, *end, *length], &[*obligation]),
            )?;
            scaled_start
        }
        None => start_register,
    };
    let (byte_offset, root_length) = if let Some((_, parent_offset, root_length, _)) = parent {
        let byte_offset = transport_register(builder, result.place, 0)?;
        builder.emit(
            SelectedInstructionKind::ExactAddI64 {
                obligation: *obligation,
                accepted_fact: *accepted_fact,
            },
            builder.constraints.keys.add_i64,
            &[parent_offset, start_offset, byte_offset],
            obligation_provenance(row, &[*start, *end, *length, root_length], &[*obligation]),
        )?;
        (byte_offset, root_length)
    } else {
        (start_offset, *length)
    };
    let view_length = transport_register(builder, result.place, 8)?;
    builder.emit(
        SelectedInstructionKind::ExactSubtractI64 {
            obligation: *obligation,
            accepted_fact: *accepted_fact,
        },
        builder.constraints.keys.subtract_i64,
        &[end_register, start_register, view_length],
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                values: vec![*start, *end, *length],
                obligations: vec![*obligation],
                work: row.work.clone(),
                ..Default::default()
            },
        ),
    )?;
    match stride {
        Some(element_stride) => builder.transport.element_views.push(ElementViewHomes {
            place: result.place,
            backing_pointer: backing,
            byte_offset,
            element_length: view_length,
            root_length,
            element_stride,
        }),
        None => builder.transport.views.push(ByteViewHomes {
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
