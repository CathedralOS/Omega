// Tests that `StructuralTypeShape::Opaque` round-trips cleanly without permitting zero construction, child path projection, or visible quotient carriers.

use super::entry_tests::identity_table;
use crate::{decode_module, encode_module};
use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
use terminal_psi::{
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    TerminalModule,
};

#[test]
fn opaque_values_round_trip_without_granting_construction_or_contents() {
    // A supplied opaque value can cross the artifact boundary as a whole.
    // Its presence grants neither zero construction nor readable children.
    let mut module = TerminalModule::declarations();
    let identity = StructuralTypeId::new(1).unwrap();
    module.identities = identity_table(1);
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: identity,
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Opaque,
        });
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
    assert!(!terminal_semantics::zeroed_structural_shape(
        decoded.types.structural_types.iter(),
        identity,
    ));
    assert_eq!(
        crate::foundation_validation::validate_structural_path(&decoded, identity, &[]).unwrap(),
        identity,
    );
    for child in [
        StructuralPathSegment::Field(TerminalIdentityIndex(1)),
        StructuralPathSegment::FixedIndex(0),
        StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
        StructuralPathSegment::Referent,
        StructuralPathSegment::AllElements,
        StructuralPathSegment::RepresentationView {
            structural_type: identity,
            stored_scalar: None,
        },
    ] {
        assert!(
            crate::foundation_validation::validate_structural_path(&decoded, identity, &[child],)
                .is_err()
        );
    }
    module.types.structural_types[0].quotient_carrier = Some(identity);
    assert!(
        encode_module(&module)
            .unwrap_err()
            .to_string()
            .contains("opaque data cannot supply a visible carrier")
    );
}
