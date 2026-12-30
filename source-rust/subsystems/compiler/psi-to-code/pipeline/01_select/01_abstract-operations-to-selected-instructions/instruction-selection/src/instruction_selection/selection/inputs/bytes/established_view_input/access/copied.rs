// Validates projected `StructuralLeafCopy` view copies across ordinary and
// sum-case paths so `access::view_access` can trust their borrow authority.

use super::*;
use crate::instruction_selection::selection::aggregate_result_input::home;
use crate::instruction_selection::selection::primitive_local_input::read_parameter;
use crate::instruction_selection::structural_inputs::structural_reference_input as geometry;

pub(crate) fn projected_view<'op>(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    access: A,
) -> Option<()> {
    let row = row.into();
    let I::StructuralLeafCopy {
        result,
        source,
        path,
        byte_offset,
        shape,
        indices,
    } = row.structural()?
    else {
        return None;
    };
    // Copying a mutable view out of a field requires an affine result so the
    // exclusive borrow cannot be duplicated.
    if access == A::MutableBorrow && result.multiplicity != M::Affine {
        return None;
    }
    function.structural.as_ref()?;
    let types = function.geometry();
    let parameter = read_parameter(function, *source);
    let root = if let Some(parameter) = parameter {
        let allowed_source = match access {
            A::SharedBorrow => parameter.access != A::WriteOnlyBorrow,
            A::MutableBorrow => parameter.access == A::Owned,
            A::Owned | A::WriteOnlyBorrow => false,
        };
        if !allowed_source || parameter.multiplicity == M::Linear {
            return None;
        }
        parameter.structural_type
    } else {
        home(function, *source)?.1.structural_type
    };
    let field_matches = |field: &terminal_psi::StructuralFieldDeclaration| match access {
        A::SharedBorrow => matches!(
            field.field_type.byte_sequence_carrier(),
            Some(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None | Some(A::SharedBorrow)
            })
        ),
        A::MutableBorrow => matches!(
            field.field_type.byte_sequence_carrier(),
            Some(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(A::MutableBorrow)
                } | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(A::MutableBorrow),
                    ..
                }
            )
        ),
        A::Owned | A::WriteOnlyBorrow => false,
    };
    let (selected, offset, elements, matching_field) = match path {
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(path) => {
            let geometry =
                geometry::leaf_copy_geometry(root, parameter, path, result.structural_type, types)?;
            if !geometry.readable {
                return None;
            }
            let matching_field = match access {
                A::SharedBorrow => {
                    terminal_semantics::shared_byte_field_copy_predicates(types.iter(), root, path)
                        .is_some()
                }
                A::MutableBorrow => {
                    terminal_semantics::runtime_structural_field(types.iter(), root, path)
                        .is_some_and(field_matches)
                }
                A::Owned | A::WriteOnlyBorrow => false,
            };
            (
                geometry.selected,
                geometry.byte_offset,
                geometry.elements,
                matching_field,
            )
        }
        operation_operands::structural_stores::StructuralCopyPath::Case(path) => {
            let geometry = geometry::case_projection(root, path, types)?;
            let matching_field = match path.split_last() {
                Some((
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(field),
                    parent,
                )) => terminal_semantics::observed_field_declaration(
                    types.iter(),
                    root,
                    parent,
                    *field,
                )
                .is_some_and(field_matches),
                _ => false,
            };
            (
                geometry.selected,
                geometry.byte_offset,
                geometry.elements,
                matching_field,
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
    (matching_field
        || types.declaration(selected).ok().is_some_and(|declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(declared)
                    } | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(declared),
                        ..
                    }
                ) | StructuralTypeShape::ElementView {
                    access: Some(declared),
                    ..
                } if declared == access
            )
        }))
    .then_some(())
}
