//! Translate field coordinates between two already-matched argument types.

use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarReadProjection, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralTypeDeclaration, StructuralTypeShape};

/// Formation checks that an argument supplies its formal type. Two
/// instantiations can have different field IDs for the same declaration.
/// Translate the path before checking the observation at its own place.
pub fn translate(
    types: &[StructuralTypeDeclaration],
    source: StructuralTypeId,
    destination: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    walk(types, source, destination, path, |segment| {
        Step::Segment(*segment, |translated| translated)
    })
}

/// The same translation for a contract's scalar read, whose path may select
/// an element with a runtime index term or end in an extent or alignment
/// observation. A runtime index keeps its term; the caller still checks it
/// against the actual collection's own extent.
pub fn translate_read(
    types: &[StructuralTypeDeclaration],
    source: StructuralTypeId,
    destination: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<Vec<ScalarReadProjection>> {
    walk(
        types,
        source,
        destination,
        path,
        |projection| match projection {
            ScalarReadProjection::Static(segment) => {
                Step::Segment(*segment, ScalarReadProjection::Static)
            }
            ScalarReadProjection::Referent => {
                Step::Segment(CanonicalStructuralPathSegment::Referent, |_| {
                    ScalarReadProjection::Referent
                })
            }
            ScalarReadProjection::Index(_) => Step::Element,
            ScalarReadProjection::Extent | ScalarReadProjection::Alignment => Step::Terminal,
        },
    )
}

/// How one path element moves through the matched type pair.
enum Step<T> {
    /// A static segment, and how to write its translation back.
    Segment(
        CanonicalStructuralPathSegment,
        fn(CanonicalStructuralPathSegment) -> T,
    ),
    /// An element selected by a runtime term, which is kept as written.
    Element,
    /// A final observation of the storage reached so far.
    Terminal,
}

fn walk<T: Clone>(
    types: &[StructuralTypeDeclaration],
    mut source: StructuralTypeId,
    mut destination: StructuralTypeId,
    path: &[T],
    classify: impl Fn(&T) -> Step<T>,
) -> Option<Vec<T>> {
    use CanonicalStructuralPathSegment::{Case, Field, FixedIndex, Referent};
    use StructuralTypeShape::{ElementView, FixedArray, Reference};

    let access_compatible = |formal: StructuralAccess, actual: StructuralAccess| {
        matches!(
            (formal, actual),
            (
                StructuralAccess::SharedBorrow,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            ) | (
                StructuralAccess::MutableBorrow,
                StructuralAccess::MutableBorrow
            )
        )
    };
    // Both sides step to their elements when they are arrays, or element
    // views whose access the formal's covers.
    let elements = |left: &StructuralTypeShape, right: &StructuralTypeShape| match (left, right) {
        (
            FixedArray {
                element: left_element,
                ..
            },
            FixedArray {
                element: right_element,
                ..
            },
        ) => Some((*left_element, *right_element)),
        (
            ElementView {
                element: left_element,
                access: left_access,
            },
            ElementView {
                element: right_element,
                access: right_access,
            },
        ) => {
            let compatible = match (*left_access, *right_access) {
                (None, None) => true,
                (None, Some(actual)) => actual != StructuralAccess::WriteOnlyBorrow,
                (Some(StructuralAccess::SharedBorrow), None) => true,
                (Some(formal), Some(actual)) => access_compatible(formal, actual),
                _ => false,
            };
            compatible.then_some((*left_element, *right_element))
        }
        _ => None,
    };

    let mut translated = Vec::with_capacity(path.len());
    let mut payload = None;
    for (position, item) in path.iter().enumerate() {
        if source == destination && payload.is_none() {
            translated.extend_from_slice(&path[position..]);
            return Some(translated);
        }
        let left = terminal_psi::find_structural_type(types, source)?;
        let right = terminal_psi::find_structural_type(types, destination)?;
        let same_declaration = !left.declaration_identity.is_absent()
            && left.declaration_identity == right.declaration_identity;
        let (segment, rebuilt) = match classify(item) {
            Step::Terminal if payload.is_none() && position + 1 == path.len() => {
                translated.push(item.clone());
                return Some(translated);
            }
            Step::Terminal => return None,
            Step::Element if payload.is_none() => {
                (source, destination) = elements(&left.shape, &right.shape)?;
                translated.push(item.clone());
                continue;
            }
            Step::Element => return None,
            Step::Segment(segment, rebuilt) => (segment, rebuilt),
        };
        let rebuild = |segment| Some(rebuilt(segment));
        match segment {
            Field(field) if same_declaration => {
                let (left_fields, right_fields) = match payload.take() {
                    Some(fields) => fields,
                    None => (left.shape.direct_fields()?, right.shape.direct_fields()?),
                };
                let field = left_fields.iter().find(|candidate| candidate.id == field)?;
                if field.declaration_identity.is_absent() || field.relevance.is_erased() {
                    return None;
                }
                let mut matching = right_fields.iter().filter(|candidate| {
                    candidate.declaration_identity == field.declaration_identity
                        && candidate.relevance == field.relevance
                });
                let corresponding = matching.next()?;
                if matching.next().is_some() {
                    return None;
                }
                translated.push(rebuild(Field(corresponding.id))?);
                if position + 1 < path.len() {
                    source = field.field_type.as_structural().or(field.inline_carrier)?;
                    destination = corresponding
                        .field_type
                        .as_structural()
                        .or(corresponding.inline_carrier)?;
                }
            }
            Case(case) if same_declaration && payload.is_none() => {
                let case = left
                    .shape
                    .sum_cases()?
                    .iter()
                    .find(|candidate| candidate.id == case)?;
                if case.declaration_identity.is_absent() {
                    return None;
                }
                let mut matching = right.shape.sum_cases()?.iter().filter(|candidate| {
                    candidate.declaration_identity == case.declaration_identity
                });
                let corresponding = matching.next()?;
                if matching.next().is_some() {
                    return None;
                }
                translated.push(rebuild(Case(corresponding.id))?);
                payload = Some((case.fields.as_slice(), corresponding.fields.as_slice()));
            }
            FixedIndex(index) if payload.is_none() => {
                if let (
                    StructuralTypeShape::ByteSequence(left_carrier),
                    StructuralTypeShape::ByteSequence(right_carrier),
                ) = (&left.shape, &right.shape)
                {
                    let view_compatible =
                        |left_access, right_access| match (left_access, right_access) {
                            (None, None) => true,
                            (None, Some(actual)) => actual != StructuralAccess::WriteOnlyBorrow,
                            (Some(StructuralAccess::SharedBorrow), None) => true,
                            (Some(formal), Some(actual)) => access_compatible(formal, actual),
                            _ => false,
                        };
                    let compatible = position + 1 == path.len()
                        && match (left_carrier, right_carrier) {
                            (
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: left_access,
                                },
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: right_access,
                                },
                            ) => view_compatible(*left_access, *right_access),
                            (
                                terminal_psi::ByteSequenceCarrier::BoundedView {
                                    capacity: left_capacity,
                                    access: left_access,
                                },
                                terminal_psi::ByteSequenceCarrier::BoundedView {
                                    capacity: right_capacity,
                                    access: right_access,
                                },
                            ) => {
                                index < *left_capacity
                                    && index < *right_capacity
                                    && view_compatible(*left_access, *right_access)
                            }
                            _ => false,
                        };
                    if !compatible {
                        return None;
                    }
                    translated.push(rebuild(FixedIndex(index))?);
                    continue;
                }
                if let (
                    FixedArray {
                        length: left_length,
                        ..
                    },
                    FixedArray {
                        length: right_length,
                        ..
                    },
                ) = (&left.shape, &right.shape)
                    && (index >= left_length.literal()? || index >= right_length.literal()?)
                {
                    return None;
                }
                (source, destination) = elements(&left.shape, &right.shape)?;
                translated.push(rebuild(FixedIndex(index))?);
            }
            Referent if payload.is_none() => {
                let (
                    Reference {
                        referent: left_referent,
                        access: left_access,
                    },
                    Reference {
                        referent: right_referent,
                        access: right_access,
                    },
                ) = (&left.shape, &right.shape)
                else {
                    return None;
                };
                if !access_compatible(*left_access, *right_access) {
                    return None;
                }
                translated.push(rebuild(Referent)?);
                source = *left_referent;
                destination = *right_referent;
            }
            _ => return None,
        }
    }
    Some(translated)
}
