// Resolves a representation view (`StructuralTypeId`) against the module's structural type
// declarations and its optional stored scalar codec. `declaration()` requires a unique
// matching `StructuralTypeDeclaration` (returning `None` on missing or duplicate IDs) and
// checks that a stored scalar view targets a compatible `PrimitiveScalar`, while an
// aggregate view (`stored == None`) targets a `Record` or `FixedArray`.

// Scope boundary: this module only checks declaration uniqueness and scalar bit-compatibility.
// Physical layout geometry, alignment, and byte-span bounds are verified by layout stages.

// Provenance: scalar view-pair classification, bit reinterpretation, and totality predicates
// live in `scalars.rs`.

mod scalars;
pub use scalars::{
    ScalarRepresentationViewPair, ScalarViewValue, reference_storage_byte_width,
    reference_storage_view_is_compatible, scalar_reference_view_is_total,
    scalar_reference_view_value,
};

use crate::{StructuralTypeDeclaration, StructuralTypeShape};
use semantic_vocabulary::{ScalarType, StructuralTypeId};

/// A view needs one declaration of the requested type. A stored scalar must fit
/// the declared scalar view. Aggregate views name a record or fixed array.
pub fn declaration<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration>,
    view: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Option<&'types StructuralTypeDeclaration> {
    let mut matching = types.filter(|declaration| declaration.id == view);
    let declaration = matching.next()?;
    if matching.next().is_some() {
        return None;
    }
    match (stored, &declaration.shape) {
        (Some(stored), StructuralTypeShape::PrimitiveScalar(logical))
            if reference_storage_view_is_compatible(stored, *logical) => {}
        (None, StructuralTypeShape::Record { storage, .. })
            if !matches!(
                storage,
                crate::StructuralRecordStorage::AccessView(_)
                    | crate::StructuralRecordStorage::Accessor(_)
            ) => {}
        (None, StructuralTypeShape::FixedArray { .. }) => {}
        _ => return None,
    }
    Some(declaration)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{StructuralMultiplicity, TerminalIdentityIndex};

    #[test]
    fn a_stored_scalar_view_needs_one_compatible_declaration() {
        let view = StructuralTypeId::new(1).unwrap();
        let declared = StructuralTypeDeclaration {
            id: view,
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let rows = [&declared];
        assert_eq!(
            declaration(
                rows.into_iter(),
                view,
                Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE
                ))
            ),
            Some(&declared)
        );
        assert_eq!(declaration(rows.into_iter(), view, None), None);
        assert_eq!(
            declaration(
                rows.into_iter(),
                view,
                Some(ScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32
                ))
            ),
            None
        );
        assert_eq!(
            declaration(
                [&declared, &declared].into_iter(),
                view,
                Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE
                ))
            ),
            None
        );
    }

    #[test]
    fn access_view_and_accessor_records_cannot_be_aggregate_representation_views() {
        let storage_decl = |raw, storage| StructuralTypeDeclaration {
            id: StructuralTypeId::new(raw).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage,
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let authored = semantic_vocabulary::AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        };
        let packed = storage_decl(1, crate::StructuralRecordStorage::Packed);
        let access_view = storage_decl(2, crate::StructuralRecordStorage::AccessView(authored));
        let accessor = storage_decl(3, crate::StructuralRecordStorage::Accessor(authored));
        let rows = [&packed, &access_view, &accessor];
        assert_eq!(
            declaration(rows.into_iter(), packed.id, None),
            Some(&packed)
        );
        assert_eq!(declaration(rows.into_iter(), access_view.id, None), None);
        assert_eq!(declaration(rows.into_iter(), accessor.id, None), None);
    }
}
