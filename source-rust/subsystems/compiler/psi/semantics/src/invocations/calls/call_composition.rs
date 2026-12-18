// This module decides when a caller's structural argument can be presented to a
// callee parameter whose carrier differs by a view or fixed-extent projection:
// mutable and shared borrows of inline `BoundedOwned` byte fields as
// `BorrowedView`s (here), borrowed `BoundedOwned` owners matching capacity and
// byte predicates (`bounded_byte_owner`), and fixed-array / bounded-view window
// loans (`fixed_byte_view`).
//
// Each entry point returns `Some(capacity_or_predicates)` only when access
// modes, multiplicities, path projections, and byte-sequence predicates all
// align; any mismatch fails closed with `None`.

// Scope boundary: we only validate carrier and predicate compatibility at the
// call boundary. Loan lifetime validity and aliasing still belong to the
// descriptor analysis.

pub(crate) mod bounded_byte_owner;
pub(crate) mod fixed_byte_view;
pub use bounded_byte_owner::bounded_byte_owner_capacity;
pub use fixed_byte_view::{
    BorrowedReferentPresentation, FixedCollectionWindow, borrowed_referent_matches,
    borrowed_referent_presentation, fixed_byte_array_loan, fixed_byte_array_window,
    fixed_byte_extent, fixed_byte_storage_window, fixed_collection_storage_window,
    fixed_element_array_extent,
};

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
    StructuralTypeShape,
};

use crate::{StructuralDeclarations, runtime_structural_field};

pub fn boundary_buffer_capacity<'types>(
    types: impl StructuralDeclarations<'types>,
    root_type: StructuralTypeId,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    inline_byte_field_capacity(
        types,
        root_type,
        argument,
        expected,
        StructuralAccess::MutableBorrow,
    )
}

pub fn shared_boundary_buffer_capacity<'types>(
    types: impl StructuralDeclarations<'types>,
    root_type: StructuralTypeId,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    inline_byte_field_capacity(
        types,
        root_type,
        argument,
        expected,
        StructuralAccess::SharedBorrow,
    )
}

pub fn stored_view_field_presentation<'types>(
    types: impl StructuralDeclarations<'types>,
    root_type: StructuralTypeId,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<terminal_psi::ByteSequencePredicateSet> {
    if argument.access != StructuralAccess::SharedBorrow
        || expected.access != StructuralAccess::SharedBorrow
        || !expected.projected_qualifications.is_empty()
        || !matches!(
            argument.path.last(),
            Some(terminal_psi::StructuralPathSegment::Field(_))
        )
        || !types.any_with_id(expected.structural_type, |declaration| {
            declaration.shape.is_shared_readable_byte_view()
        })
    {
        return None;
    }
    let field = runtime_structural_field(types, root_type, &argument.path)?;
    (field.field_type.byte_sequence_carrier()?
        == ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        })
    .then(|| field.field_type.byte_predicates())
}

fn inline_byte_field_capacity<'types>(
    types: impl StructuralDeclarations<'types>,
    root_type: StructuralTypeId,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
    access: StructuralAccess,
) -> Option<u64> {
    if argument.access != access
        || expected.access != access
        || !expected.qualifications.is_empty()
        || !expected.projected_qualifications.is_empty()
    {
        return None;
    }
    if access == StructuralAccess::SharedBorrow && argument.path.is_empty() {
        if !types.any_with_id(expected.structural_type, |declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
            )
        }) {
            return None;
        }
        return types
            .find_declaration(root_type)
            .and_then(|declaration| match declaration.shape {
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity,
                }) => Some(capacity),
                _ => None,
            });
    }
    if !matches!(
        argument.path.last(),
        Some(terminal_psi::StructuralPathSegment::Field(_))
    ) || !types.any_with_id(expected.structural_type, |declaration| {
        matches!(
            declaration.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        )
    }) {
        return None;
    }
    let field = runtime_structural_field(types, root_type, &argument.path)?;
    // A mutable borrow could overwrite bytes and break a predicate that the
    // owning field's type still promises, so only shared borrows may drop
    // field-level byte predicates when presenting a raw `BorrowedView`.
    if access != StructuralAccess::SharedBorrow && !field.field_type.byte_predicates().is_empty() {
        return None;
    }
    match field.field_type.byte_sequence_carrier()? {
        ByteSequenceCarrier::BoundedOwned { capacity } => Some(capacity),
        _ => None,
    }
}
