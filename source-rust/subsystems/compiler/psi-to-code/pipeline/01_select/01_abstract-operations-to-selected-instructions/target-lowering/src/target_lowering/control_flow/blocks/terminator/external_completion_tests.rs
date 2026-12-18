// Unit tests verifying that `validate_external_completion_result` requires a proved-uninhabited logical result rather than merely a zero-byte type.

use super::*;
use semantic_vocabulary::{BoundaryCompletion, ExternalCompletionKind, Proposition};
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape,
};

#[test]
fn external_completion_retains_its_exact_empty_logical_result() {
    let boundary = BoundaryMachineId::new(13).unwrap();
    let empty = StructuralTypeId::new(1).unwrap();
    let inhabited = StructuralTypeId::new(2).unwrap();
    let kind = ExternalCompletionKind::ProcessExit;
    let completion = BoundaryCompletion::External(kind);
    let types = [empty, inhabited].map(|id| StructuralTypeDeclaration {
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
        requires: if id == empty {
            vec![Proposition::Falsehood]
        } else {
            Vec::new()
        },
    });
    let result = |structural_type| {
        BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        })
    };
    assert_eq!(
        validate_external_completion_result(boundary, completion, kind, &result(empty), &types),
        Ok(())
    );
    // Identical zero-byte geometry does not prove the other type empty.
    assert!(
        validate_external_completion_result(boundary, completion, kind, &result(inhabited), &types)
            .unwrap_err()
            .to_string()
            .contains("not proved uninhabited")
    );
    assert!(
        validate_external_completion_result(
            boundary,
            completion,
            kind,
            &BoundaryMachineResult::Unit,
            &types
        )
        .unwrap_err()
        .to_string()
        .contains("logical result")
    );
    assert!(
        validate_external_completion_result(
            boundary,
            BoundaryCompletion::NormalReturn,
            kind,
            &result(empty),
            &types
        )
        .unwrap_err()
        .to_string()
        .contains("declared completion contract")
    );
}
