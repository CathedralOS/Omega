// We test that structural field inline carriers, nominal cleanup selections,
// declared multiplicity, and owned cleanup coordinates produce distinct
// canonical encodings.

use super::*;
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{
    OwnedCleanupInvocation, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TerminalAffineCleanupAction,
};

#[test]
fn exact_inline_carrier_changes_field_identity() {
    let encodings = [None, Some(2), Some(3)].map(|identity| {
        let field = terminal_psi::StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            relevance: terminal_psi::BindingRelevance::Relevant,
            storage: None,
            field_type: terminal_psi::StructuralFieldType::Scalar(
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
            inline_carrier: identity.map(|identity| StructuralTypeId::new(identity).unwrap()),
        };
        let mut encoder = CanonicalBytes::collect();
        encode_structural_field(&mut encoder, &field);
        encoder.finish()
    });
    for (position, encoding) in encodings.iter().enumerate() {
        assert!(!encodings[..position].contains(encoding));
    }
}

#[test]
fn selected_cleanup_changes_structural_identity() {
    let mut encodings = Vec::new();
    for selected in [None, Some((2, 3)), Some((4, 3)), Some((2, 5))] {
        let declaration = StructuralTypeDeclaration {
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: selected.map(|(identity, machine)| {
                let machine_id = MachineId::new(machine).unwrap();
                terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        terminal_psi::TerminalIdentityIndex(identity),
                    ),
                    cleanup_machine: Some(machine_id),
                    authorized_consumers: vec![machine_id],
                }
            }),
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            scalar_restriction: None,
            id: StructuralTypeId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            declaration_identity: terminal_psi::TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        };
        let mut encoder = CanonicalBytes::collect();
        encode_structural_type(&mut encoder, &declaration);
        let bytes = encoder.finish();
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}

#[test]
fn declared_multiplicity_changes_encoded_identity() {
    let mut encodings = Vec::new();
    for multiplicity in [
        terminal_psi::StructuralMultiplicity::Unrestricted,
        terminal_psi::StructuralMultiplicity::Affine,
        terminal_psi::StructuralMultiplicity::Linear,
    ] {
        let declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            multiplicity,
            scalar_restriction: None,
            id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        };
        let mut encoder = CanonicalBytes::collect();
        encode_structural_type(&mut encoder, &declaration);
        let bytes = encoder.finish();
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}

#[test]
fn owned_cleanup_identity_distinguishes_sources_paths_and_claim_transfers() {
    let original = OwnedCleanupInvocation {
        subject: StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::Owned),
        structural_type: StructuralTypeId::new(2).unwrap(),
        cleanup_machine: MachineId::new(3).unwrap(),
        claim_transfers: Vec::new(),
        requirement_obligations: Vec::new(),
    };
    let mut encodings = Vec::new();
    for change in 0..6 {
        let mut cleanup = original.clone();
        match change {
            0 => {}
            1 => cleanup.subject.place = PlaceId::new(2).unwrap(),
            2 => cleanup.subject.path.push(StructuralPathSegment::Field(
                terminal_psi::TerminalIdentityIndex(1),
            )),
            3 => cleanup.cleanup_machine = MachineId::new(4).unwrap(),
            4 | 5 => cleanup.claim_transfers.push(terminal_psi::ClaimTransfer {
                claim: semantic_vocabulary::ClaimId::new(1).unwrap(),
                argument_index: 0,
                path: if change == 5 {
                    vec![StructuralPathSegment::FixedIndex(1)].into()
                } else {
                    Vec::new().into()
                },
            }),
            _ => unreachable!(),
        }
        let action = TerminalAffineCleanupAction::InvokeOwned(cleanup);
        let mut bytes = CanonicalBytes::collect();
        encode_cleanup(&mut bytes, &action);
        let encoded = bytes.finish();
        assert!(!encodings.contains(&encoded));
        encodings.push(encoded);
    }
}
