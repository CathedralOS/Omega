// Support module for `structural`: validates structural window origins,
// child-selection predicates, and admitted projection steps.

use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};
use terminal_psi::{StructuralPathSegment, StructuralTypeShape};

use super::record_field::StructuralCarrier;

pub fn structural_window_origins<'parameters>(
    parameters: impl Iterator<Item = &'parameters terminal_psi::StructuralParameterDeclaration> + Clone,
    origins: impl IntoIterator<Item = PlaceId>,
    required_access: terminal_psi::StructuralAccess,
    mut live_storage: impl FnMut(PlaceId) -> bool,
) -> bool {
    let mut found_origin = false;
    for root in origins {
        found_origin = true;
        if !live_storage(root)
            && !parameters.clone().any(|parameter| {
                parameter.place == root
                    && required_access.admits_referent(parameter.access)
                    && parameter.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            })
        {
            return false;
        }
    }
    found_origin
}

pub fn structural_window_selects_child(
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> bool {
    field.is_some()
        || path
            .iter()
            .rev()
            .take_while(|segment| !matches!(segment, StructuralPathSegment::Referent))
            .any(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RuntimeIndex { .. }
                )
            })
}

pub fn structural_window_projection<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> Option<StructuralCarrier> {
    let extra_field = match field {
        Some(identity) => {
            let field = crate::projected_field_declaration(types.clone(), root, path, identity)?;
            field.field_type.as_structural()?;
            Some(StructuralPathSegment::Field(field.identity))
        }
        None => None,
    };
    let mut complete = Vec::with_capacity(path.len() + usize::from(extra_field.is_some()));
    complete.extend_from_slice(path);
    if let Some(segment) = extra_field {
        complete.push(segment);
    }
    let structural_type = crate::structural::primitive_place::projection_tip_with_policy(
        types.clone(),
        root,
        &complete,
        |current, segment| structural_window_step_admitted(&types, current, segment),
    )??;
    Some(StructuralCarrier {
        path: complete,
        structural_type,
    })
}

pub(crate) fn structural_window_step_admitted<'types>(
    types: &impl crate::StructuralDeclarations<'types>,
    current: Option<StructuralTypeId>,
    segment: &StructuralPathSegment,
) -> bool {
    match segment {
        StructuralPathSegment::Field(_)
        | StructuralPathSegment::Case(_)
        | StructuralPathSegment::Referent => true,
        StructuralPathSegment::FixedIndex(_) => current.is_some_and(|current| {
            types.any_with_id(current, |declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Literal(_),
                        ..
                    }
                )
            })
        }),
        StructuralPathSegment::RuntimeIndex { .. } => current.is_some_and(|current| {
            types.any_with_id(current, |declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::ElementView { .. }
                )
            })
        }),
        _ => false,
    }
}

#[test]
fn window_origins_keep_full_place_identity() {
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};
    let low = PlaceId::new(7).unwrap();
    let high = PlaceId::new((1_u64 << 32) + 7).unwrap();
    let parameter = StructuralParameterDeclaration {
        place: high,
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::MutableBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let admits = |origins: &[PlaceId], live| {
        structural_window_origins(
            std::iter::once(&parameter),
            origins.iter().copied(),
            StructuralAccess::SharedBorrow,
            |place| Some(place) == live,
        )
    };
    assert!(admits(&[high], None));
    assert!(!admits(&[low], None));
    assert!(!admits(&[high, low], None));
    assert!(admits(&[high, low], Some(low)));
    assert!(!admits(&[], Some(low)));
}
