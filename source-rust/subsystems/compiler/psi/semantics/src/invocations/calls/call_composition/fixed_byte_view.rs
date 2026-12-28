// Fixed-extent byte and element array window loans and borrowed-referent presentation matching for `call_composition`.

use crate::runtime_structural_path_tip;
use semantic_vocabulary::{IntegerSign, ScalarType};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedCollectionWindow<'path> {
    pub backing_path: &'path [StructuralPathSegment], // Path to the backing array/view, excluding any trailing `FixedRange`.
    pub backing_length: u64, // Full element count of the backing array or bounded view.
    pub offset: u64, // Start element offset within the backing; always `<= offset + length <= backing_length`.
    pub length: u64, // Element count of the borrowed window (`end - start`).
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowedReferentPresentation {
    Unchanged,
    AddressOfBacking {
        byte_count: u64, // Exact length of the fixed `u8` array whose base address is passed as a `BoundedView`.
    },
}

pub fn borrowed_referent_matches<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
) -> bool {
    borrowed_referent_presentation(types, actual, expected).is_some()
}

pub fn borrowed_referent_presentation<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
) -> Option<BorrowedReferentPresentation> {
    let expected_type = types.find_declaration(expected)?;
    if actual == expected {
        return Some(BorrowedReferentPresentation::Unchanged);
    }
    let actual_type = types.find_declaration(actual)?;
    if crate::references::reference_views::descriptor_geometry_matches(
        &actual_type.shape,
        &expected_type.shape,
    ) {
        return Some(BorrowedReferentPresentation::Unchanged);
    }
    let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView { capacity, .. }) =
        expected_type.shape
    else {
        return None;
    };
    if fixed_byte_extent_of(types, actual_type) != Some(capacity) {
        return None;
    }
    match actual_type.shape {
        StructuralTypeShape::FixedArray { .. } => {
            Some(BorrowedReferentPresentation::AddressOfBacking {
                byte_count: capacity,
            })
        }
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView { .. }) => {
            Some(BorrowedReferentPresentation::Unchanged)
        }
        _ => None,
    }
}

fn fixed_byte_extent_of<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    declaration: &StructuralTypeDeclaration,
) -> Option<u64> {
    match declaration.shape {
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity, ..
        }) => Some(capacity),
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            let element = types.find_declaration(element)?;
            matches!(element.shape,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                    if integer.sign() == IntegerSign::Unsigned
                        && integer.bits() == Some(8) && !integer.is_address())
            .then_some(length)
        }
        _ => None,
    }
}

pub fn fixed_byte_extent<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    identity: semantic_vocabulary::StructuralTypeId,
) -> Option<u64> {
    let declaration = types.find_declaration(identity)?;
    fixed_byte_extent_of(types, declaration)
}

pub fn fixed_byte_array_window<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    actual: &StructuralParameterDeclaration,
    argument: &'path StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<FixedCollectionWindow<'path>> {
    fixed_byte_array_window_with_carrier(types, actual, argument, expected)
        .map(|(window, _)| window)
}

fn fixed_byte_array_window_with_carrier<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    actual: &StructuralParameterDeclaration,
    argument: &'path StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<(
    FixedCollectionWindow<'path>,
    semantic_vocabulary::StructuralTypeId,
)> {
    if !readable_collection_loan(actual, argument, expected) {
        return None;
    }
    let expected_declaration = types.find_declaration(expected.structural_type)?;
    let bounded_capacity = match &expected_declaration.shape {
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity, ..
        }) => Some(*capacity),
        StructuralTypeShape::ByteSequence(terminal_psi::byte_sequence_view_carrier_pattern!()) => {
            None
        }
        _ => return None,
    };
    if bounded_capacity.is_some()
        && matches!(
            argument.path.last(),
            Some(StructuralPathSegment::FixedRange { .. })
        )
    {
        return None;
    }
    let (window, backing) =
        fixed_byte_storage_window_with_decl(types, actual.structural_type, &argument.path)?;
    if bounded_capacity.is_some_and(|capacity| capacity != window.length) {
        return None;
    }
    Some((window, backing.id))
}

pub fn fixed_byte_storage_window<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<FixedCollectionWindow<'path>> {
    fixed_byte_storage_window_with_decl(types, root, path).map(|(window, _)| window)
}

fn fixed_byte_storage_window_with_decl<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<(
    FixedCollectionWindow<'path>,
    &'types StructuralTypeDeclaration,
)> {
    let (window, backing) = fixed_collection_storage_window_with_decl(types.clone(), root, path)?;
    // An empty range can borrow existing backing, but an erased empty
    // array has no backing to lend (byte_views.md, fixed-array loans).
    if matches!(
        backing.shape,
        StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(0),
            ..
        }
    ) {
        return None;
    }
    (fixed_byte_extent_of(types, backing)? == window.backing_length).then_some((window, backing))
}

pub fn fixed_collection_storage_window<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<FixedCollectionWindow<'path>> {
    fixed_collection_storage_window_with_decl(types, root, path).map(|(window, _)| window)
}

fn fixed_collection_storage_window_with_decl<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<(
    FixedCollectionWindow<'path>,
    &'types StructuralTypeDeclaration,
)> {
    let (backing_path, range) = match path.split_last() {
        Some((StructuralPathSegment::FixedRange { start, end }, backing)) => {
            (backing, Some((*start, *end)))
        }
        _ => (path, None),
    };
    let declaration = runtime_structural_path_tip(types.clone(), root, backing_path)?;
    let length = match declaration.shape {
        StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } => length,
        _ => fixed_byte_extent_of(types, declaration)?,
    };
    let (start, end) = range.unwrap_or((0, length));
    if start > end || end > length {
        return None;
    }
    Some((
        FixedCollectionWindow {
            backing_path,
            backing_length: length,
            offset: start,
            length: end - start,
        },
        declaration,
    ))
}

pub fn fixed_element_array_extent<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    actual: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    if !readable_collection_loan(actual, argument, expected)
        || [actual, expected].iter().any(|parameter| {
            !parameter.qualifications.is_empty() || !parameter.projected_qualifications.is_empty()
        })
        || !argument
            .path
            .iter()
            .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
    {
        return None;
    }
    let StructuralTypeShape::ElementView {
        element: expected_element,
        ..
    } = types.find_declaration(expected.structural_type)?.shape
    else {
        return None;
    };
    let declaration =
        runtime_structural_path_tip(types.clone(), actual.structural_type, &argument.path)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = declaration.shape
    else {
        return None;
    };
    if element != expected_element {
        return None;
    }
    Some(length)
}

fn readable_collection_loan(
    actual: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> bool {
    actual.place == argument.place
        && argument.access == expected.access
        && matches!(
            (actual.access, argument.access),
            (
                terminal_psi::mutating_access_pair_pattern!(),
                terminal_psi::reading_borrow_pair_pattern!()
            ) | (
                StructuralAccess::SharedBorrow,
                StructuralAccess::SharedBorrow
            )
        )
        && matches!(
            actual.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        && expected.multiplicity == StructuralMultiplicity::Unrestricted
}

pub fn fixed_byte_array_loan<'types, 'domain, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    actual: &StructuralParameterDeclaration,
    argument: &'path StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<FixedCollectionWindow<'path>> {
    let (window, carrier) =
        fixed_byte_array_window_with_carrier(types, actual, argument, expected)?;
    if !window.backing_path.is_empty() && !actual.qualifications.is_empty() {
        return None;
    }
    let (whole, projected) = terminal_psi::StructuralPathQualification::select(
        &actual.qualifications,
        &actual.projected_qualifications,
        window.backing_path,
    );
    if !projected.is_empty() {
        return None;
    }
    let original = crate::byte_qualification_predicates_in(domains.clone(), carrier, &whole)?;
    let required = crate::byte_parameter_predicates_in(domains, expected)?;
    // A subslice drops whole-buffer predicates that do not hold on arbitrary
    // sub-ranges; mutable loans still require equivalence with `original` so
    // writes through the window cannot break the backing's predicates.
    let offered = if window.offset != 0 || window.length != window.backing_length {
        original.subslice()
    } else {
        original
    };
    (offered.implies(required)
        && (argument.access == StructuralAccess::SharedBorrow || required.implies(original)))
    .then_some(window)
}
