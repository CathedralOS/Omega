// Unit tests for `call_validation::external_completion_provider_result`
// verifying empty logical result custody, multiplicity, normal-return
// rejection, and boundary-established qualification routes.

use super::*;
use semantic_vocabulary::{
    BoundaryCompletion, ExternalCompletionKind, PlaceId, Proposition, StructuralTypeId,
};
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, StructuralMultiplicity,
    StructuralResultDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalMachineResult,
};

#[test]
fn installed_external_provider_keeps_the_exact_empty_logical_result() {
    let required_type = StructuralTypeId::new(1).unwrap();
    let unrelated_type = StructuralTypeId::new(2).unwrap();
    let types = [required_type, unrelated_type].map(|id| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
        scalar_restriction: None,
        requires: vec![Proposition::Falsehood],
    });
    let required = BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
        structural_type: required_type,
        multiplicity: StructuralMultiplicity::Affine,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    });
    let supplied = |structural_type| {
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(1).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        })
    };
    let completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
    assert_eq!(
        external_completion_provider_result(
            completion,
            &required,
            &supplied(required_type),
            &types,
            terminal_psi::TerminalIdentityIndex::ABSENT,
            None,
            &[],
        ),
        Ok(())
    );
    // Empty types with identical geometry keep distinct declaration custody.
    let mut wrong_multiplicity = supplied(required_type);
    let TerminalMachineResult::Structural(result) = &mut wrong_multiplicity else {
        unreachable!()
    };
    result.multiplicity = StructuralMultiplicity::Unrestricted;
    for candidate in [
        supplied(unrelated_type),
        TerminalMachineResult::Unit,
        wrong_multiplicity,
    ] {
        assert!(
            external_completion_provider_result(
                completion,
                &required,
                &candidate,
                &types,
                terminal_psi::TerminalIdentityIndex::ABSENT,
                None,
                &[]
            )
            .unwrap_err()
            .contains("declared logical result")
        );
    }
    assert!(
        external_completion_provider_result(
            BoundaryCompletion::NormalReturn,
            &required,
            &supplied(required_type),
            &types,
            terminal_psi::TerminalIdentityIndex::ABSENT,
            None,
            &[],
        )
        .unwrap_err()
        .contains("normal return contract")
    );
    let requirement = terminal_psi::TerminalIdentityIndex(1);
    let owner =
        terminal_psi::NominalDeclarationIdentity::new(terminal_psi::TerminalIdentityIndex(2));
    let domain = terminal_psi::StructuralDomainDeclaration {
        subject_identity: Default::default(),
        access_policy: None,
        id: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
        semantic_domain: semantic_vocabulary::DomainSemanticId::new(1).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(3),
        carrier: required_type,
        required_memberships: Some(Vec::new()),
        complete_predicate_theory: false,
        predicate: None,
        content_projection: None,
        byte_predicate: None,
        establishment_routes: Some(vec![
            terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                requirement_identity: requirement,
                declaration: owner.clone(),
            },
        ]),
    };
    let mut refined = required.clone();
    let BoundaryMachineResult::Structural(result) = &mut refined else {
        unreachable!()
    };
    result.qualifications.push(domain.id);
    let domains = [domain];
    // The selected boundary may establish this result membership even
    // when it is absent from the provider's ordinary direct-call result.
    assert_eq!(
        external_completion_provider_result(
            completion,
            &refined,
            &supplied(required_type),
            &types,
            requirement,
            Some(&owner),
            &domains,
        ),
        Ok(())
    );
    let foreign_owner =
        terminal_psi::NominalDeclarationIdentity::new(terminal_psi::TerminalIdentityIndex(4));
    for (wrong_requirement, wrong_owner) in [
        (terminal_psi::TerminalIdentityIndex(4), Some(&owner)),
        (requirement, Some(&foreign_owner)),
    ] {
        assert!(
            external_completion_provider_result(
                completion,
                &refined,
                &supplied(required_type),
                &types,
                wrong_requirement,
                wrong_owner,
                &domains,
            )
            .unwrap_err()
            .contains("declared logical result")
        );
    }
}
