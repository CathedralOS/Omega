use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, live_field_by_id,
};

pub(crate) struct StorageRegion {
    pub path: Vec<StructuralPathSegment>,
    pub indirect: bool,
}

pub(crate) fn crosses_unaliased_reference(path: &[StructuralPathSegment]) -> bool {
    path.iter()
        .skip(1)
        .any(|segment| *segment == StructuralPathSegment::Referent)
}

pub(crate) fn projected_storage_region<'a>(
    declarations: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> StorageRegion {
    let static_length = path
        .iter()
        .position(|segment| {
            matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent
            )
        })
        .unwrap_or(path.len());
    let mut region = path[..static_length].to_vec();
    if static_length == path.len()
        && let Some(field) = field
        && let Some(declaration) = crate::runtime_structural_path_tip(declarations, root, &region)
        && let StructuralTypeShape::Record { fields, .. } = &declaration.shape
        && let Some(field) = live_field_by_id(fields, field)
    {
        region.push(StructuralPathSegment::Field(field.identity));
    }
    StorageRegion {
        path: region,
        indirect: crosses_unaliased_reference(path),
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
