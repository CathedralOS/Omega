// Tests verifying that structural cleanup and reference-result identity encodings distinguish owned subtrees and custody metadata.

use super::*;
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{
    OwnedCleanupInvocation, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralPathSegment, StructuralReferenceResultSource, TerminalAffineCleanupAction,
};

#[test]
fn nominal_cleanup_identity_distinguishes_owned_subtrees() {
    let mut previous_encoding = None;
    for path in [
        Vec::new(),
        vec![StructuralPathSegment::Field(
            terminal_psi::TerminalIdentityIndex(1),
        )],
        vec![
            StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(1)),
            StructuralPathSegment::FixedIndex(1),
        ],
    ] {
        let action = TerminalAffineCleanupAction::InvokeOwned(OwnedCleanupInvocation {
            subject: StructuralArgument {
                place: PlaceId::new(1).unwrap(),
                path: path.into(),
                access: StructuralAccess::Owned,
            },
            structural_type: StructuralTypeId::new(2).unwrap(),
            cleanup_machine: MachineId::new(3).unwrap(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
        });
        let mut encoded = Vec::new();
        encode_cleanup_action(&mut encoded, &action);
        if let Some(previous) = previous_encoding {
            assert_ne!(encoded, previous);
        }
        previous_encoding = Some(encoded);
    }
}

fn parameter(
    source: &mut terminal_psi::StructuralReferenceOrigin,
) -> &mut terminal_psi::ReferenceOriginSource {
    match source {
        terminal_psi::StructuralReferenceOrigin::Parameter(source)
        | terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source) => source,
        terminal_psi::StructuralReferenceOrigin::Invocation { .. } => {
            panic!("expected parameter origin")
        }
    }
}

#[test]
fn reference_result_identity_retains_exact_origin_and_leaf_path() {
    let result = StructuralResultDeclaration {
        place: PlaceId::new(1).unwrap(),
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: vec![StructuralReferenceResultSource {
            path: Vec::new(),
            sources: vec![
                StructuralArgument {
                    place: PlaceId::new(2).unwrap(),
                    path: Vec::new().into(),
                    access: StructuralAccess::MutableBorrow,
                }
                .into(),
                StructuralArgument {
                    place: PlaceId::new(4).unwrap(),
                    path: Vec::new().into(),
                    access: StructuralAccess::MutableBorrow,
                }
                .into(),
            ],
        }]
        .into(),
    };
    let identity = |result: &StructuralResultDeclaration| {
        let mut bytes = Vec::new();
        encode_result(&mut bytes, result);
        bytes
    };
    let original = identity(&result);
    for mutation in 0..13 {
        let mut changed = result.clone();
        match mutation {
            0 => changed.reference_sources.clear(),
            1 => {
                parameter(&mut changed.reference_sources[0].sources[0]).place =
                    PlaceId::new(3).unwrap()
            }
            2 => parameter(&mut changed.reference_sources[0].sources[0])
                .path
                .push(terminal_psi::ReferenceOriginProjection::Exact(
                    StructuralPathSegment::Referent,
                )),
            3 => changed.reference_sources[0]
                .path
                .push(StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(2),
                )),
            4 => {
                parameter(&mut changed.reference_sources[0].sources[0]).access =
                    StructuralAccess::SharedBorrow
            }
            5 => {
                parameter(&mut changed.reference_sources[0].sources[1]).place =
                    PlaceId::new(5).unwrap()
            }
            6 => changed.reference_sources[0].sources.swap(0, 1),
            7 => {
                changed.reference_sources[0].sources.pop();
            }
            8 => parameter(&mut changed.reference_sources[0].sources[0])
                .path
                .push(terminal_psi::ReferenceOriginProjection::Element),
            9 => {
                parameter(&mut changed.reference_sources[0].sources[0]).extent =
                    semantic_vocabulary::ReferenceOriginExtent::WithinRegion
            }
            10..13 => {
                changed.reference_sources[0].sources[0] =
                    terminal_psi::StructuralReferenceOrigin::Invocation {
                        carrier_type: StructuralTypeId::new(if mutation == 11 { 3 } else { 2 })
                            .unwrap(),
                        path: if mutation == 12 {
                            vec![terminal_psi::ReferenceOriginProjection::Element]
                        } else {
                            Vec::new()
                        },
                        extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                        access: StructuralAccess::MutableBorrow,
                    };
            }
            _ => unreachable!(),
        }
        assert_ne!(identity(&changed), original, "custody mutation {mutation}");
    }
}
