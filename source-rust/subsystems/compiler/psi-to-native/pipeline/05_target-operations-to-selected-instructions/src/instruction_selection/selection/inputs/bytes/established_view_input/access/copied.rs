use super::*;
use crate::instruction_selection::selection::aggregate_result_input::home;
use crate::instruction_selection::selection::primitive_local_input::read_parameter;
use crate::instruction_selection::structural_inputs::structural_reference_input as geometry;

pub(crate) fn shared_projection(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &legalized_operations::LegalizedScalarInstruction,
) -> Option<()> {
    let I::StructuralLeafCopy {
        result,
        source,
        path,
        byte_offset,
        shape,
        indices,
    } = &row.kind
    else {
        return None;
    };
    function.structural.as_ref()?;
    let types = function.geometry();
    let parameter = read_parameter(function, *source);
    let root = if let Some(parameter) = parameter {
        if parameter.access == A::WriteOnlyBorrow
            || parameter.multiplicity == M::Linear
            || !parameter.qualifications.is_empty()
            || !parameter.projected_qualifications.is_empty()
        {
            return None;
        }
        parameter.structural_type
    } else {
        home(function, *source)?.1.structural_type
    };
    let (selected, offset, elements, shared_field) = match path {
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(path) => {
            let geometry =
                geometry::leaf_copy_geometry(root, parameter, path, result.structural_type, types)?;
            if !geometry.readable {
                return None;
            }
            let shared_field =
                terminal_semantics::shared_byte_field_copy_predicates(types.iter(), root, path)
                    .is_some();
            (
                geometry.selected,
                geometry.byte_offset,
                geometry.elements,
                shared_field,
            )
        }
        operation_operands::structural_stores::StructuralCopyPath::Case(path) => {
            let geometry = geometry::case_projection(root, path, types)?;
            let shared_field = match path.split_last() {
                Some((
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(field),
                    parent,
                )) => terminal_semantics::observed_field_declaration(
                    types.iter(),
                    root,
                    parent,
                    *field,
                )
                .is_some_and(|field| {
                    matches!(
                        field.field_type.byte_sequence_carrier(),
                        Some(terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: None | Some(A::SharedBorrow)
                        })
                    )
                }),
                _ => false,
            };
            (
                geometry.selected,
                geometry.byte_offset,
                geometry.elements,
                shared_field,
            )
        }
    };
    if selected != result.structural_type
        || offset != *byte_offset
        || geometry::shape(selected, types)? != *shape
        || !geometry::runtime_indices_match(indices, &elements)
    {
        return None;
    }
    (shared_field
        || types.iter().any(|declaration| {
            declaration.id == selected
                && matches!(
                    declaration.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(A::SharedBorrow)
                        }
                    ) | StructuralTypeShape::ElementView {
                        access: Some(A::SharedBorrow),
                        ..
                    }
                )
        }))
    .then_some(())
}
