// Validate vacant structural local declarations so they declare storage shape
// without introducing value custody.

use terminal_psi::{
    StructuralOperationResult, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

/// Validate a vacant structural local directly against its already-resolved
/// `StructuralTypeDeclaration` in O(1) type-lookup work.
pub fn validate_vacant_structural_local_declaration(
    declaration: &StructuralTypeDeclaration,
    result: &StructuralOperationResult,
) -> Result<(), &'static str> {
    if !result.claims.is_empty() || !result.qualification_establishments.is_empty() {
        return Err("vacant structural local introduces value custody");
    }
    let byte_view = declaration.shape.is_borrowed_byte_view();
    let record = matches!(
        declaration.shape,
        StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
    );
    let projected = &result.projected_qualifications;
    let declares_contents = record
        || match declaration.shape {
            StructuralTypeShape::Reference { .. } => projected
                .iter()
                .all(|row| row.path.first() == Some(&StructuralPathSegment::Referent)),
            StructuralTypeShape::FixedArray { .. } | StructuralTypeShape::ElementView { .. } => {
                projected.iter().all(|row| row.is_element_membership())
            }
            _ => projected.is_empty(),
        };
    if !declares_contents || (!result.qualifications.is_empty() && !byte_view && !record) {
        return Err("vacant structural local has invalid declared qualifications");
    }
    Ok(())
}

/// A vacant home holds nothing, so the memberships a record home
/// declares grant nothing: they are the type of the value a later store
/// must deliver, which the structural qualification judgment holds that
/// store to. A reference home declares such memberships beneath its
/// referent. A byte view keeps its whole-value byte domains.
pub fn validate_vacant_structural_local<'a>(
    declarations: impl IntoIterator<Item = &'a StructuralTypeDeclaration>,
    result: &StructuralOperationResult,
) -> Result<(), &'static str> {
    let mut matching = declarations
        .into_iter()
        .filter(|item| item.id == result.structural_type);
    let declaration = matching
        .next()
        .ok_or("structural local has no declared storage type")?;
    if matching.next().is_some() {
        return Err("structural local repeats its storage type declaration");
    }
    validate_vacant_structural_local_declaration(declaration, result)
}

#[cfg(test)]
mod tests {
    use super::validate_vacant_structural_local_declaration;
    use semantic_vocabulary::{PlaceId, StructuralDomainId, StructuralTypeId};
    use terminal_psi::{
        LayoutApplicationId, StructuralMultiplicity, StructuralOperationResult,
        StructuralPathQualification, StructuralPathSegment, StructuralSumStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn vacant_structural_local_accepts_target_sum_qualifications_and_rejects_custody() {
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: structural_type_id,
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: Vec::new(),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let domain = StructuralDomainId::new(1).unwrap();
        let mut result = StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type: structural_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: vec![domain].into(),
            projected_qualifications: vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(TerminalIdentityIndex(2))].into(),
                domain,
            }]
            .into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        };
        assert_eq!(
            validate_vacant_structural_local_declaration(&declaration, &result),
            Ok(())
        );
        result
            .claims
            .push(terminal_psi::StructuralResultClaimBinding {
                claim: semantic_vocabulary::ClaimId::new(1).unwrap(),
                path: [].into(),
            });
        assert!(validate_vacant_structural_local_declaration(&declaration, &result).is_err());
    }
}
