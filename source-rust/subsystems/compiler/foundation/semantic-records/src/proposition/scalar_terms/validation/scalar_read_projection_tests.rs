// Unit tests verifying that `ScalarReadProjection` canonicalizes reference
// steps to `Referent` and rejects the duplicate `Static(Referent)` spelling.

use super::*;
use crate::{CanonicalStructuralPathSegment, PlaceId, ScalarReadProjection};

#[test]
fn predicate_reference_step_becomes_one_explicit_scalar_read_step() {
    let projection = ScalarReadProjection::from(CanonicalStructuralPathSegment::Referent);
    assert_eq!(projection, ScalarReadProjection::Referent);
    ScalarTerm::structural_read(
        PlaceId::new(1).unwrap(),
        vec![projection],
        ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
    )
    .unwrap();
}

#[test]
fn scalar_read_rejects_the_duplicate_static_reference_spelling() {
    let term = ScalarTerm::StructuralRead {
        version: crate::ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![ScalarReadProjection::Static(
            CanonicalStructuralPathSegment::Referent,
        )],
        scalar_type: ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
    };
    assert_eq!(
        term.validate(),
        Err(PropositionError::NonCanonicalScalarReadProjection)
    );
}
