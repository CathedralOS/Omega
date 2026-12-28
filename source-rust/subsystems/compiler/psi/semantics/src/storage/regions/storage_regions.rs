// Map runtime and canonical structural paths to static storage regions for
// write-invalidation and frame-crossing checks.

use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, live_field_by_id,
};

// A leading `Referent` dereferences the root borrow itself; only a later
// `Referent` crosses through a nested reference into separate storage.
pub(crate) fn crosses_unaliased_reference(path: &[StructuralPathSegment]) -> bool {
    path.iter()
        .skip(1)
        .any(|segment| *segment == StructuralPathSegment::Referent)
}

/// The first runtime selector bounds the write to its enclosing storage.
/// Still check the entire path for crossings that invalidate the frame.
pub(crate) fn projected_storage_region(
    actual: &[StructuralPathSegment],
    mut relative: Vec<StructuralPathSegment>,
) -> Option<Vec<StructuralPathSegment>> {
    let mut static_length = actual.len() + relative.len();
    for (position, segment) in actual.iter().chain(&relative).enumerate() {
        match segment {
            StructuralPathSegment::Referent | StructuralPathSegment::RepresentationView { .. } => {
                return None;
            }
            StructuralPathSegment::RuntimeIndex { .. } => {
                static_length = static_length.min(position);
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::FixedRange { .. } => {}
        }
    }

    if static_length <= actual.len() {
        return Some(actual[..static_length].to_vec());
    }
    relative.truncate(static_length - actual.len());
    if actual.is_empty() {
        return Some(relative);
    }
    let mut region = Vec::with_capacity(static_length);
    region.extend_from_slice(actual);
    region.extend(relative);
    Some(region)
}

#[test]
fn write_regions_match_the_joined_path_for_every_split() {
    use semantic_vocabulary::{ObligationId, StructuralCaseId, ValueId};
    use terminal_psi::TerminalIdentityIndex;

    let segments = [
        StructuralPathSegment::Field(TerminalIdentityIndex(1)),
        StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
        StructuralPathSegment::FixedIndex(3),
        StructuralPathSegment::FixedRange { start: 1, end: 4 },
        StructuralPathSegment::AllElements,
        StructuralPathSegment::RuntimeIndex {
            index: ValueId::new(1).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        },
        StructuralPathSegment::Referent,
        StructuralPathSegment::RepresentationView {
            structural_type: StructuralTypeId::new(1).unwrap(),
            stored_scalar: None,
        },
    ];
    assert_eq!(projected_storage_region(&[], Vec::new()), Some(Vec::new()));
    for mut combination in 0..segments.len().pow(3) {
        let path: [_; 3] = std::array::from_fn(|_| {
            let segment = segments[combination % segments.len()].clone();
            combination /= segments.len();
            segment
        });
        let unsupported = path.iter().any(|step| {
            matches!(
                step,
                StructuralPathSegment::Referent | StructuralPathSegment::RepresentationView { .. }
            )
        });
        let expected = (!unsupported).then(|| {
            path.iter()
                .take_while(|step| !matches!(step, StructuralPathSegment::RuntimeIndex { .. }))
                .cloned()
                .collect::<Vec<_>>()
        });
        for split in 0..=path.len() {
            let (actual, relative) = path.split_at(split);
            assert_eq!(
                projected_storage_region(actual, relative.to_vec()),
                expected,
                "path {path:?} split at {split}"
            );
        }
    }
}

pub(crate) fn canonical_field_storage_region<'a>(
    declarations: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Vec<StructuralPathSegment> {
    let mut region = Vec::with_capacity(path.len() + 1);
    let mut current = Some(root);
    for segment in path {
        match segment {
            CanonicalStructuralPathSegment::Case(_) | CanonicalStructuralPathSegment::Referent => {
                return Vec::new();
            }
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                region.push(StructuralPathSegment::FixedIndex(*index));
                current = current
                    .and_then(|id| declarations.unique(id))
                    .and_then(|declaration| match &declaration.shape {
                        StructuralTypeShape::FixedArray { element, length }
                            if length.literal().is_some_and(|length| *index < length) =>
                        {
                            Some(*element)
                        }
                        StructuralTypeShape::ElementView { element, .. } => Some(*element),
                        _ => None,
                    });
            }
            CanonicalStructuralPathSegment::Field(field_id) => {
                let Some(declaration) = current.and_then(|id| declarations.unique(id)) else {
                    return Vec::new();
                };
                let Some(fields) = declaration.shape.record_fields() else {
                    return Vec::new();
                };
                let Some(found) = live_field_by_id(fields, *field_id) else {
                    return Vec::new();
                };
                region.push(StructuralPathSegment::Field(found.identity));
                current = match &found.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => Some(*child),
                    leaf if leaf.byte_sequence_carrier().is_some() => {
                        declarations.inline_carrier(found).map(|row| row.id)
                    }
                    leaf => leaf
                        .canonical_leaf_type()
                        .and_then(|kind| declarations.leaf_declaration(&kind))
                        .map(|row| row.id),
                };
            }
        }
    }
    let Some(declaration) = current.and_then(|id| declarations.unique(id)) else {
        return Vec::new();
    };
    let Some(fields) = declaration.shape.record_fields() else {
        return Vec::new();
    };
    let Some(found) = live_field_by_id(fields, field) else {
        return Vec::new();
    };
    region.push(StructuralPathSegment::Field(found.identity));
    region
}

/// Convert a canonical field/case/fixed-index path from `root` into runtime
/// `StructuralPathSegment`s, resolving each field against either the active
/// sum case's payload fields or the current record's direct fields.
pub(crate) fn canonical_storage_region(
    declarations: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<Vec<StructuralPathSegment>> {
    let mut region = Vec::with_capacity(path.len());
    let mut tip = Some(root);
    let mut active_case: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for segment in path {
        match segment {
            CanonicalStructuralPathSegment::Referent => return None,
            CanonicalStructuralPathSegment::Case(case_id) => {
                if active_case.is_some() {
                    return None;
                }
                let declaration =
                    terminal_psi::unique_structural_declaration(declarations, tip?, &[])?;
                let mut matching = declaration
                    .shape
                    .sum_cases()?
                    .iter()
                    .filter(|case| case.id == *case_id);
                let (Some(case), None) = (matching.next(), matching.next()) else {
                    return None;
                };
                region.push(StructuralPathSegment::Case(*case_id));
                active_case = Some(case.fields.as_slice());
            }
            CanonicalStructuralPathSegment::Field(field_id) => {
                let fields = if let Some(payload) = active_case.take() {
                    payload
                } else {
                    let declaration =
                        terminal_psi::unique_structural_declaration(declarations, tip?, &[])?;
                    declaration.shape.direct_fields()?
                };
                let field = live_field_by_id(fields, *field_id)?;
                region.push(StructuralPathSegment::Field(field.identity));
                tip = field.field_type.as_structural().or(field.inline_carrier);
            }
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                if active_case.is_some() {
                    return None;
                }
                let declaration =
                    terminal_psi::unique_structural_declaration(declarations, tip?, &[])?;
                let StructuralTypeShape::FixedArray { element, .. } = &declaration.shape else {
                    return None;
                };
                region.push(StructuralPathSegment::FixedIndex(*index));
                tip = Some(*element);
            }
        }
    }
    if active_case.is_some() {
        return None;
    }
    Some(region)
}
