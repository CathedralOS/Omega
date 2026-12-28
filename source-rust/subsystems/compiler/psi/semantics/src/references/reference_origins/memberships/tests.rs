// Unit tests for reference-origin publication, unknown-contents custody
// packets, unresolved view slots, and lazy graph demand in `memberships`.

use super::*;
use semantic_vocabulary::{BlockId, ScalarType, StructuralTypeId};
use std::cell::Cell;
use terminal_psi::{StructuralArgument, StructuralMultiplicity, TerminalIdentityIndex};

fn declarations(
    access: StructuralAccess,
) -> (
    Vec<StructuralTypeDeclaration>,
    StructuralOperationResult,
    StructuralResultDeclaration,
) {
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let types = [
        (
            scalar,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        (
            reference,
            StructuralTypeShape::Reference {
                referent: scalar,
                access,
            },
        ),
    ]
    .into_iter()
    .map(|(id, shape)| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    })
    .collect();
    let result = StructuralOperationResult {
        place: PlaceId::new(99).unwrap(),
        structural_type: reference,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };
    let declaration = StructuralResultDeclaration {
        place: result.place,
        structural_type: reference,
        multiplicity: result.multiplicity,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    };
    (types, result, declaration)
}

#[test]
fn returned_loans_distinguish_storage_grants_from_stored_references() {
    use crate::descriptor_results::{
        DescriptorResultContents, DescriptorResultSlot, DescriptorStoredOrigin,
    };
    use crate::storage::borrowed_storage::Projection;
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow, WriteOnlyBorrow};

    let modes = [Owned, SharedBorrow, MutableBorrow, WriteOnlyBorrow];
    for requested in modes {
        let (mut types, _, result) = declarations(requested);
        let mut stored = types[1].clone();
        stored.id = StructuralTypeId::new(3).unwrap();
        let scalar = types[0].id;
        let stored_id = stored.id;
        types.push(stored);
        for granted in modes {
            types[2].shape = StructuralTypeShape::Reference {
                referent: scalar,
                access: granted,
            };
            let publish = |structural_type, access, projection| {
                let input = terminal_psi::StructuralParameterDeclaration {
                    place: PlaceId::new(1).unwrap(),
                    position: 0,
                    structural_type,
                    multiplicity: result.multiplicity,
                    access,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                };
                let contents = DescriptorResultContents {
                    slots: vec![DescriptorResultSlot {
                        path: Vec::new(),
                        origins: vec![DescriptorStoredOrigin::Parameter {
                            position: 0,
                            projection,
                        }],
                    }],
                    unknown_contents: Vec::new(),
                    unresolved_slots: Vec::new(),
                    package_referents: Default::default(),
                    case_facts: Default::default(),
                };
                crate::reference_result_contents(&types, &[input], &result, &contents)
            };
            let mut region = Projection::new(&[]);
            region.forget_address();
            assert_eq!(
                publish(scalar, granted, region).is_ok(),
                requested.admits(granted),
                "region {granted:?} -> {requested:?}"
            );
            let projected = publish(stored_id, MutableBorrow, Projection::new(&[]));
            assert_eq!(
                projected.is_ok(),
                requested.admits_referent(granted),
                "stored {granted:?} -> {requested:?}: {projected:?}"
            );
            if let Ok(mappings) = projected {
                assert_eq!(
                    mappings[0].sources[0].path(),
                    &[terminal_psi::ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent
                    )]
                );
            }
        }
    }
}

#[test]
fn returned_reference_extent_follows_the_retained_selector() {
    use crate::descriptor_results::{
        DescriptorResultContents, DescriptorResultSlot, DescriptorStoredOrigin,
    };
    use crate::storage::borrowed_storage::Projection;
    use terminal_psi::ReferenceOriginProjection::{Element, Exact};

    let shared = StructuralAccess::SharedBorrow;
    let (mut types, _, result) = declarations(shared);
    let mut array = types[0].clone();
    array.id = StructuralTypeId::new(3).unwrap();
    array.shape = StructuralTypeShape::FixedArray {
        element: types[0].id,
        length: terminal_psi::ArrayExtent::Literal(4),
    };
    let input = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: array.id,
        multiplicity: result.multiplicity,
        access: shared,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    types.push(array);
    let publish = |projection| {
        let contents = DescriptorResultContents {
            slots: vec![DescriptorResultSlot {
                path: Vec::new(),
                origins: vec![DescriptorStoredOrigin::Parameter {
                    position: 0,
                    projection,
                }],
            }],
            unknown_contents: Vec::new(),
            unresolved_slots: Vec::new(),
            package_referents: Default::default(),
            case_facts: Default::default(),
        };
        let mappings = crate::reference_result_contents(
            &types,
            std::slice::from_ref(&input),
            &result,
            &contents,
        )
        .unwrap();
        let source = mappings[0].sources[0].parameter().unwrap();
        (source.extent, source.path.clone())
    };
    let selector = StructuralPathSegment::RuntimeIndex {
        index: semantic_vocabulary::ValueId::new(1).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let stripped = Projection::new(&[selector])
        .at((BlockId::new(1).unwrap(), 0))
        .without_runtime_coordinates();
    assert_eq!(
        publish(stripped),
        (ReferenceOriginExtent::Projected, vec![Element])
    );
    let fixed = StructuralPathSegment::FixedIndex(0);
    assert_eq!(
        publish(Projection::new(std::slice::from_ref(&fixed))),
        (ReferenceOriginExtent::Projected, vec![Exact(fixed)])
    );
    let mut forgotten = Projection::new(&[]);
    forgotten.forget_address();
    assert_eq!(
        publish(forgotten),
        (ReferenceOriginExtent::WithinRegion, Vec::new())
    );
}

#[test]
fn literal_views_require_an_exact_unique_slot_and_a_shared_region_for_each_leaf() {
    use crate::descriptor_lifetimes::DescriptorPathSegment;
    use crate::descriptor_results::{DescriptorResultSlot, DescriptorStoredOrigin};
    use terminal_psi::{TerminalDynamicReferenceOrigin, TerminalDynamicReferenceRegion};

    let shared = StructuralAccess::SharedBorrow;
    let (mut types, _, result) = declarations(shared);
    let view = types[0].id;
    types[0].shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(shared),
        });
    types[1].shape = StructuralTypeShape::FixedArray {
        element: view,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let input = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: view,
        multiplicity: result.multiplicity,
        access: shared,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let region = |index| TerminalDynamicReferenceRegion {
        path: vec![StructuralPathSegment::FixedIndex(index)],
        origin: TerminalDynamicReferenceOrigin::Parameter { argument_index: 0 },
        source_path: Vec::new(),
        access: shared,
    };
    let slot = |index| DescriptorResultSlot {
        path: vec![DescriptorPathSegment::FixedIndex(index)],
        origins: (1..=2)
            .map(|place| DescriptorStoredOrigin::Literal {
                machine: MachineId::new(1).unwrap(),
                place: PlaceId::new(place).unwrap(),
            })
            .collect(),
    };
    let check = |regions: &[TerminalDynamicReferenceRegion], slots: &[DescriptorResultSlot]| {
        super::super::descriptor_regions::validate_descriptor_result_regions(
            &types,
            std::slice::from_ref(&input),
            &result,
            regions,
            slots,
        )
    };
    let regions = [region(1), region(0)];
    assert_eq!(check(&regions, &[slot(0), slot(1)]), Ok(()));
    assert_eq!(check(&regions, &[slot(1), slot(0)]), Ok(()));
    assert_eq!(
        check(&regions, &[slot(0), slot(2)]),
        Err("dynamic row has no complete returned view origins")
    );
    let ambiguous = Err("dynamic row has ambiguous or unknown returned view origins");
    assert_eq!(check(&regions, &[slot(0), slot(1), slot(1)]), ambiguous);
    assert_eq!(check(&regions, &[slot(1), slot(0), slot(1)]), ambiguous);
    let mut empty = slot(0);
    empty.origins.clear();
    assert_eq!(check(&regions, &[empty, slot(1)]), ambiguous);
    assert_eq!(
        check(&[region(0), region(0)], &[slot(0), slot(1)]),
        Err("dynamic literal view has no public input-region contract")
    );
    let mut exclusive = region(1);
    exclusive.access = StructuralAccess::MutableBorrow;
    assert_eq!(
        check(&[region(0), region(1), exclusive], &[slot(0), slot(1)]),
        Err("dynamic literal view exceeds its public access")
    );
}

#[test]
fn a_returned_borrowing_opaque_preserves_its_hidden_contents() {
    use crate::descriptor_lifetimes::DescriptorPathSegment::UnknownContents;
    use crate::descriptor_results::{
        DescriptorResultContents, DescriptorResultSlot, DescriptorStoredOrigin,
    };

    let (mut types, _, result) = declarations(StructuralAccess::SharedBorrow);
    types[1].shape = StructuralTypeShape::BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32::MIN,
    };
    let input = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: result.structural_type,
        multiplicity: result.multiplicity,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let mut contents = DescriptorResultContents {
        slots: Vec::new(),
        unknown_contents: vec![DescriptorResultSlot {
            path: vec![UnknownContents],
            origins: vec![DescriptorStoredOrigin::IncomingSlot {
                position: 0,
                path: vec![UnknownContents],
            }],
        }],
        unresolved_slots: Vec::new(),
        package_referents: Default::default(),
        case_facts: Default::default(),
    };
    let inputs = std::slice::from_ref(&input);
    assert_eq!(
        crate::reference_result_contents(&types, inputs, &result, &contents),
        Ok(Vec::new())
    );
    contents.unknown_contents.clear();
    assert!(crate::reference_result_contents(&types, inputs, &result, &contents).is_err());
    types[1].shape = StructuralTypeShape::Opaque;
    assert_eq!(
        crate::reference_result_contents(&types, inputs, &result, &contents),
        Ok(Vec::new())
    );
}

#[test]
fn unknown_result_packets_match_each_array_carrier_once_in_any_order() {
    use crate::descriptor_lifetimes::DescriptorPathSegment::{FixedIndex, UnknownContents};
    use crate::descriptor_results::{
        DescriptorResultContents, DescriptorResultSlot, DescriptorStoredOrigin,
    };

    let (mut types, _, result) = declarations(StructuralAccess::SharedBorrow);
    let element = types[0].id;
    types[0].shape = StructuralTypeShape::TypeParameter;
    types[0].multiplicity = StructuralMultiplicity::Unrestricted;
    types[1].shape = StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(3),
    };
    let input = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: result.structural_type,
        multiplicity: result.multiplicity,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let packet = |index| DescriptorResultSlot {
        path: vec![FixedIndex(index), UnknownContents],
        origins: vec![DescriptorStoredOrigin::IncomingSlot {
            position: 0,
            path: vec![FixedIndex(index), UnknownContents],
        }],
    };
    let check = |unknown_contents| {
        let contents = DescriptorResultContents {
            slots: Vec::new(),
            unknown_contents,
            unresolved_slots: Vec::new(),
            package_referents: Default::default(),
            case_facts: Default::default(),
        };
        crate::reference_result_contents(&types, std::slice::from_ref(&input), &result, &contents)
    };
    assert_eq!(check(vec![packet(0), packet(1), packet(2)]), Ok(Vec::new()));
    assert_eq!(check(vec![packet(2), packet(0), packet(1)]), Ok(Vec::new()));
    assert_eq!(
        check(vec![packet(2), packet(0), packet(2)]),
        Err("unknown result contents repeat or omit their origins")
    );
    let mut missing_marker = packet(1);
    missing_marker.path.pop();
    assert_eq!(
        check(vec![packet(0), missing_marker, packet(2)]),
        Err("unknown result contents lost their custody packet")
    );
    let mut address = packet(2);
    address.origins.push(DescriptorStoredOrigin::IncomingSlot {
        position: 0,
        path: vec![FixedIndex(2)],
    });
    assert_eq!(
        check(vec![packet(0), packet(1), address]),
        Err("a reference address cannot stand for unknown value contents")
    );
}

#[test]
fn unresolved_view_paths_match_exact_array_slots_in_any_order() {
    use crate::descriptor_lifetimes::DescriptorPathSegment::{Field, FixedIndex};
    use crate::descriptor_results::DescriptorResultContents;

    let shared = StructuralAccess::SharedBorrow;
    let (mut types, _, declaration) = declarations(shared);
    types[0].shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(shared),
        });
    types[1].shape = StructuralTypeShape::FixedArray {
        element: types[0].id,
        length: terminal_psi::ArrayExtent::Literal(4),
    };
    let check = |unresolved_slots| {
        let contents = DescriptorResultContents {
            slots: Vec::new(),
            unknown_contents: Vec::new(),
            unresolved_slots,
            package_referents: Default::default(),
            case_facts: Default::default(),
        };
        crate::reference_result_contents(&types, &[], &declaration, &contents)
    };
    let index = |position| vec![FixedIndex(position)];
    assert_eq!(
        check(vec![index(0), index(2), index(2), index(3)]),
        Ok(Vec::new())
    );
    assert_eq!(check(vec![index(3), index(0), index(2)]), Ok(Vec::new()));
    let missing = Err("reference result retains an unresolved spatial origin");
    assert_eq!(check(vec![index(0), index(4)]), missing);
    assert_eq!(check(vec![index(4), index(0)]), missing);
    assert_eq!(check(vec![vec![FixedIndex(0), FixedIndex(1)]]), missing);
    let field = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    assert_eq!(check(vec![vec![Field(field)]]), missing);
}

#[test]
fn unresolved_views_keep_loans_without_becoming_reference_authority() {
    let (mut types, _, declaration) = declarations(StructuralAccess::SharedBorrow);
    let contents = crate::descriptor_results::DescriptorResultContents {
        slots: vec![crate::descriptor_results::DescriptorResultSlot {
            path: Vec::new(),
            origins: Vec::new(),
        }],
        unknown_contents: Vec::new(),
        unresolved_slots: vec![Vec::new()],
        package_referents: Default::default(),
        case_facts: Default::default(),
    };
    assert_eq!(
        crate::reference_result_contents(&types, &[], &declaration, &contents),
        Err("reference result retains an unresolved spatial origin")
    );
    types[1].shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        });
    assert_eq!(
        crate::reference_result_contents(&types, &[], &declaration, &contents),
        Ok(Vec::new())
    );
}

#[test]
fn returning_an_indexed_generic_value_requires_read_access_to_its_backing() {
    use crate::descriptor_lifetimes::DescriptorPathSegment::UnknownContents;
    use crate::descriptor_results::{
        DescriptorContentsStep, DescriptorResultContents, DescriptorResultSlot,
        DescriptorStoredOrigin,
    };
    use crate::storage::borrowed_storage::Projection;

    let (mut types, _, mut result) = declarations(StructuralAccess::SharedBorrow);
    let element = types[0].id;
    types[0].shape = StructuralTypeShape::TypeParameter;
    types[0].multiplicity = StructuralMultiplicity::Unrestricted;
    types[1].shape = StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(3),
    };
    result.structural_type = element;
    let mut input = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: types[1].id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let contents = DescriptorResultContents {
        slots: Vec::new(),
        unknown_contents: vec![DescriptorResultSlot {
            path: vec![UnknownContents],
            origins: vec![DescriptorStoredOrigin::IncomingContents {
                position: 0,
                steps: vec![
                    DescriptorContentsStep::any_element(element),
                    DescriptorContentsStep::Address(UnknownContents),
                ],
                projection: Projection::new(&[]),
            }],
        }],
        unresolved_slots: Vec::new(),
        package_referents: Default::default(),
        case_facts: Default::default(),
    };
    let check = |types: &[StructuralTypeDeclaration],
                 input: &terminal_psi::StructuralParameterDeclaration| {
        crate::reference_result_contents(types, std::slice::from_ref(input), &result, &contents)
    };
    assert_eq!(check(&types, &input), Ok(Vec::new()));
    input.access = StructuralAccess::WriteOnlyBorrow;
    let denied = Err("unknown contents were transferred without owned access");
    assert_eq!(check(&types, &input), denied);

    input.access = StructuralAccess::Owned;
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        types[1].shape = StructuralTypeShape::ElementView {
            element,
            access: Some(access),
        };
        assert_eq!(
            check(&types, &input),
            if access == StructuralAccess::WriteOnlyBorrow {
                denied.clone()
            } else {
                Ok(Vec::new())
            }
        );
    }
    types[1].shape = StructuralTypeShape::ElementView {
        element,
        access: Some(StructuralAccess::SharedBorrow),
    };
    types[0].multiplicity = StructuralMultiplicity::Affine;
    assert!(
        check(&types, &input).is_err(),
        "a shared element view cannot return an affine value by copy"
    );
}

fn mapping(extent: ReferenceOriginExtent) -> ReferenceCallResult {
    ReferenceCallResult {
        path: Vec::new(),
        sources: vec![super::super::ReferenceCallSource {
            origin: ReferenceCallOrigin::Parameter {
                source: StructuralArgument {
                    place: PlaceId::new(3).unwrap(),
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                },
                transfers_existing: false,
                upgraded_mutability: false,
            },
            suffix: Vec::new(),
            endpoint: StructuralTypeId::new(1).unwrap(),
            extent,
        }],
    }
}

fn observe(
    types: &[StructuralTypeDeclaration],
    result: &StructuralOperationResult,
    declaration: &StructuralResultDeclaration,
    mappings: &[ReferenceCallResult],
) -> (
    Result<Vec<StructuralPathQualification>, &'static str>,
    usize,
) {
    let builds = Cell::new(0);
    let outcome = preserve_call_memberships(
        types,
        &[],
        || {
            builds.set(builds.get() + 1);
            &[]
        },
        MachineId::new(1).unwrap(),
        (BlockId::new(1).unwrap(), 0),
        result,
        declaration,
        mappings,
        &|_| {
            Some(PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: StructuralTypeId::new(1).unwrap(),
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            })
        },
    );
    (outcome, builds.get())
}

#[test]
fn undemanded_rows_still_reject_malformed_mappings_without_a_graph() {
    let (types, mut result, declaration) = declarations(StructuralAccess::MutableBorrow);
    let repeated = [
        mapping(ReferenceOriginExtent::Projected),
        mapping(ReferenceOriginExtent::Projected),
    ];
    assert_eq!(
        observe(&types, &result, &declaration, &repeated),
        (
            Err("returned reference membership repeats an output leaf"),
            0
        )
    );
    let mut invalid = mapping(ReferenceOriginExtent::Projected);
    invalid.path.push(StructuralPathSegment::FixedIndex(0));
    assert_eq!(
        observe(&types, &result, &declaration, &[invalid]),
        (Err("returned reference membership has no typed leaf"), 0)
    );
    result.structural_type = StructuralTypeId::new(1).unwrap();
    assert_eq!(
        observe(&types, &result, &declaration, &[]),
        (
            Err("preserved reference result has a different declared carrier"),
            0
        )
    );
}

#[test]
fn only_a_projected_shared_referent_demands_the_graph() {
    for access in [
        StructuralAccess::MutableBorrow,
        StructuralAccess::SharedBorrow,
    ] {
        let (types, result, declaration) = declarations(access);
        assert_eq!(
            observe(&types, &result, &declaration, &[]),
            (Ok(Vec::new()), 0)
        );
        assert_eq!(
            observe(
                &types,
                &result,
                &declaration,
                &[mapping(ReferenceOriginExtent::WithinRegion)]
            ),
            (Ok(Vec::new()), 0)
        );
        assert_eq!(
            observe(
                &types,
                &result,
                &declaration,
                &[mapping(ReferenceOriginExtent::Projected)]
            ),
            (
                Ok(Vec::new()),
                usize::from(access == StructuralAccess::SharedBorrow)
            )
        );
    }
}
