// Unit tests for custody frontiers, sibling coalescing, owned moves, claim transfers, decomposition, and aliasing rules.

use super::{bind_structural_arguments, transfer_claims};
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::LiveClaim;
use crate::storage::flat_ordered_map::FlatOrderedMap;
use semantic_vocabulary::{ClaimId, PlaceId, StructuralTypeId};
use terminal_psi::{
    ClaimTransfer, EntryClaim, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment,
};

fn place(raw: u64) -> PlaceId {
    PlaceId::new(raw).unwrap()
}

fn claim(raw: u64) -> ClaimId {
    ClaimId::new(raw).unwrap()
}

fn structural_type(raw: u64) -> StructuralTypeId {
    StructuralTypeId::new(raw).unwrap()
}

#[test]
fn retiring_a_returned_place_preserves_neighboring_roots_and_projections() {
    use super::{frontier_place_range, remove_affine_root};
    use terminal_psi::StructuralAffineDiscard;

    let row = |owner, path| StructuralAffineDiscard {
        place: place(owner),
        path,
        structural_type: structural_type(1),
    };
    let first = row(2, vec![]);
    let left = row(5, vec![field("left")]);
    let right = row(5, vec![field("right")]);
    let last = row(u64::MAX, vec![]);
    let mut frontier =
        crate::SortedIdSet::from([last.clone(), right.clone(), first.clone(), left.clone()]);
    for missing in [1, 3, 6] {
        assert!(frontier_place_range(&frontier, place(missing)).is_empty());
    }
    assert!(!remove_affine_root(&mut frontier, place(5)));
    let source = frontier_place_range(&frontier, place(5));
    assert_eq!(&frontier.as_slice()[source.clone()], &[left, right]);
    frontier.remove_range(source);
    assert_eq!(frontier.as_slice(), &[first, last]);
    assert_eq!(frontier_place_range(&frontier, place(u64::MAX)), 1..2);
    assert!(remove_affine_root(&mut frontier, place(u64::MAX)));
    assert_eq!(frontier_place_range(&frontier, place(2)), 0..1);
    assert!(remove_affine_root(&mut frontier, place(2)));
    assert!(frontier_place_range(&frontier, place(2)).is_empty());
}

fn field(name: &str) -> StructuralPathSegment {
    let index = match name {
        "left" => 1,
        "right" => 2,
        "middle" => 3,
        _ => 0,
    };
    StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(index))
}

fn parameter(
    raw_place: u64,
    position: u32,
    raw_type: u64,
    multiplicity: StructuralMultiplicity,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place: place(raw_place),
        position,
        structural_type: structural_type(raw_type),
        multiplicity,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn value(
    opaque_identity: u64,
    raw_type: u64,
    path: Vec<StructuralPathSegment>,
) -> TerminalStructuralValue {
    TerminalStructuralValue {
        opaque_identity,
        structural_type: structural_type(raw_type),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        path,
    }
}

fn linear(raw_place: u64, path: Vec<StructuralPathSegment>) -> LiveClaim {
    LiveClaim {
        place: Some(place(raw_place)),
        path,
        multiplicity: Some(StructuralMultiplicity::Linear),
    }
}

fn affine_declaration(
    id: u64,
    shape: terminal_psi::StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    terminal_psi::StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id: structural_type(id),
        identity: terminal_psi::TerminalIdentityIndex(u32::try_from(id).unwrap()),
        declaration_identity: terminal_psi::TerminalIdentityIndex(u32::try_from(id).unwrap()),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    }
}

#[test]
fn store_collapses_only_complete_typed_siblings_at_the_selected_place() {
    use super::field_stores::{Sibling, take_complete_siblings};
    use terminal_psi::{StructuralAffineDiscard, StructuralPathSegment::FixedIndex};

    let entry = |owner, index, ty| StructuralAffineDiscard {
        place: place(owner),
        path: vec![field("left"), FixedIndex(index)],
        structural_type: structural_type(ty),
    };
    let mut parent = StructuralAffineDiscard {
        place: place(2),
        path: vec![field("left")],
        structural_type: structural_type(1),
    };
    let mut frontier = crate::SortedIdSet::from([entry(1, 0, 2), entry(3, 0, 2), entry(2, 1, 3)]);
    let elements = || {
        (0..64).map(|index| {
            Ok(Sibling {
                case: None,
                segment: FixedIndex(index),
                structural_type: structural_type(2),
            })
        })
    };
    assert!(!take_complete_siblings(&mut frontier, &mut parent, std::iter::empty()).unwrap());
    frontier.extend(
        (0..64)
            .filter(|&index| index != 1)
            .map(|index| entry(2, index, 2)),
    );
    let incomplete = frontier.clone();
    assert!(!take_complete_siblings(&mut frontier, &mut parent, elements()).unwrap());
    assert_eq!(frontier, incomplete);
    frontier.remove(&entry(2, 1, 3));
    frontier.insert(entry(2, 1, 2));
    assert!(take_complete_siblings(&mut frontier, &mut parent, elements()).unwrap());
    assert_eq!(parent.path, [field("left")]);
    assert_eq!(
        frontier,
        crate::SortedIdSet::from([entry(1, 0, 2), entry(3, 0, 2)])
    );
}

#[test]
fn store_checks_payload_and_common_fields_before_removing_any_siblings() {
    use super::field_stores::{Sibling, take_complete_siblings};
    use terminal_psi::{StructuralAffineDiscard, StructuralPathSegment::Case};

    let case = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
    let entry = |path| StructuralAffineDiscard {
        place: place(1),
        path,
        structural_type: structural_type(1),
    };
    let mut parent = entry(vec![]);
    let other = entry(vec![field("right")]);
    let mut frontier = crate::SortedIdSet::from([
        entry(vec![field("left")]),
        other.clone(),
        entry(vec![field("middle")]),
        entry(vec![Case(case), field("right")]),
    ]);
    let member = |case, name| {
        Ok(Sibling {
            case,
            segment: field(name),
            structural_type: structural_type(1),
        })
    };
    let malformed = [
        member(Some(case), "left"),
        Err(TerminalInterpretError::AffineFrontierMismatch),
    ];
    let original = frontier.clone();
    assert_eq!(
        take_complete_siblings(&mut frontier, &mut parent, malformed.into_iter()),
        Err(TerminalInterpretError::AffineFrontierMismatch)
    );
    assert_eq!(frontier, original);
    let members = [
        member(None, "middle"),
        member(None, "left"),
        member(Some(case), "right"),
    ];
    assert!(take_complete_siblings(&mut frontier, &mut parent, members.into_iter()).unwrap());
    assert_eq!(frontier, crate::SortedIdSet::from([other]));
}

#[test]
fn an_intact_owned_move_preserves_runtime_memberships_and_cannot_create_them() {
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{OperationId, StructuralDomainId};
    use terminal_psi::{
        BoundaryParameterKind, Operation, OperationKind, OperationResult,
        StructuralOperationResult, StructuralPathQualification, StructuralTypeShape,
    };

    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let parent = affine_declaration(
        1,
        StructuralTypeShape::FixedArray {
            element: structural_type(2),
            length: 1.into(),
        },
    );
    let child = affine_declaration(
        2,
        StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );
    module.types.structural_types = vec![parent, child];
    let machine = &mut module.machines[0];
    let input = parameter(1, 0, 1, StructuralMultiplicity::Affine);
    machine
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    machine.structural_parameters.push(input.clone());
    machine
        .structural_places
        .push(terminal_psi::StructuralPlaceDeclaration {
            id: input.place,
            kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
        });

    let whole = StructuralDomainId::new(1).unwrap();
    let projected = StructuralPathQualification {
        path: [StructuralPathSegment::FixedIndex(0)].into(),
        domain: StructuralDomainId::new(2).unwrap(),
    };
    let run = |argument: &TerminalStructuralValue| {
        TerminalExecution::start_with_program(
            program.clone(),
            &[],
            crate::TerminalStructuralInputs {
                arguments: std::slice::from_ref(argument),
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap()
    };
    let destination = place(2);
    let moved = |qualifications, projected_qualifications| {
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: destination,
                structural_type: input.structural_type,
                multiplicity: input.multiplicity,
                qualifications,
                projected_qualifications,
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::MoveStructuralValue {
                source: StructuralArgument::whole(input.place, StructuralAccess::Owned),
            },
        )
    };

    let mut owner = value(9, 1, Vec::new());
    let mut raw = run(&owner);
    for refused in [
        moved(vec![whole].into(), vec![].into()),
        moved(vec![].into(), vec![projected.clone()].into()),
    ] {
        assert!(raw.execute_move_structural_value(&refused).is_err());
        assert_eq!(raw.structural_value(input.place).unwrap(), &owner);
        assert!(!raw.result_place_in_use(destination));
    }

    owner.qualifications.push(whole);
    owner.projected_qualifications.push(projected);
    let mut qualified = run(&owner);
    qualified
        .execute_move_structural_value(&moved(vec![].into(), vec![].into()))
        .unwrap();
    assert!(!qualified.result_place_in_use(input.place));
    let retained = qualified.structural_value(destination).unwrap();
    assert_eq!(retained.qualifications, owner.qualifications);
    assert_eq!(
        retained.projected_qualifications,
        owner.projected_qualifications
    );
}

#[test]
fn component_claims_keep_only_overlapping_linear_paths_at_the_place() {
    use super::complete_values::component_claims;

    let region = [field("left"), field("middle")];
    let prefix = &region[..1];
    let exact = linear(4, region.to_vec());
    let component = linear(4, prefix.to_vec());
    let sibling = linear(4, vec![field("left"), field("right")]);
    let other = linear(7, Vec::new());
    let ancestor = LiveClaim {
        multiplicity: Some(StructuralMultiplicity::Affine),
        ..linear(4, Vec::new())
    };

    let claims = [&exact, &component, &sibling, &other];
    let (selected, held) = component_claims(place(4), &region, prefix, claims.into_iter());
    assert_eq!(selected, prefix);
    assert_eq!(held, [&region[..], prefix]);

    // A later non-linear ancestor blocks the component without contributing
    // a linear path. The order in which claims arrive does not matter.
    let (selected, held) = component_claims(
        place(4),
        &region,
        prefix,
        claims.into_iter().chain([&ancestor]),
    );
    assert!(selected.is_empty());
    assert_eq!(held, [&region[..], prefix]);
    let root_claim = linear(4, Vec::new());
    let (selected, held) =
        component_claims(place(4), &region, prefix, [&root_claim, &exact].into_iter());
    assert!(selected.is_empty());
    assert_eq!(held, [&[][..], &region[..]]);
}

#[test]
fn projected_case_tags_follow_the_nested_storage_home() {
    use crate::boundary::structural_inputs::case_membership::{
        StructuralCaseContents, case_projection_in_value_is_active, stored_case_at_projection,
    };
    use crate::boundary::values::StructuralRuntimePlace;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralTypeShape, TerminalIdentityIndex,
    };

    let first = StructuralCaseId::new(1).unwrap();
    let wide = StructuralCaseId::new((1 << 32) + 1).unwrap();
    let sum = |fields| StructuralTypeShape::Sum {
        cases: vec![
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                identity: TerminalIdentityIndex(2),
                id: first,
                fields: Vec::new(),
            },
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                identity: TerminalIdentityIndex(3),
                id: wide,
                fields,
            },
        ],
    };
    let payload = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(structural_type(2)),
        storage: None,
    };
    let declarations = [
        affine_declaration(1, sum(vec![payload])),
        affine_declaration(2, sum(Vec::new())),
    ];
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    let root = value(77, 1, vec![StructuralPathSegment::FixedIndex(4)]);
    let path = [
        StructuralPathSegment::Case(wide),
        field("left"),
        StructuralPathSegment::Case(first),
    ];
    let outer = StructuralRuntimePlace::from(&root);
    let mut inner = outer.clone();
    inner.path.extend_from_slice(&path[..2]);
    let tag = |identity, case| StructuralCaseContents {
        structural_type: structural_type(identity),
        case,
    };
    let mut cases = FlatOrderedMap::from([
        (outer.clone(), tag(1, wide)),
        (inner.clone(), tag(2, first)),
    ]);
    let active = |cases: &FlatOrderedMap<_, _>| {
        case_projection_in_value_is_active(&types, &root, cases, &path)
    };
    let stored =
        |cases: &FlatOrderedMap<_, _>| stored_case_at_projection(&types, &root, cases, &path[..2]);

    assert_eq!(stored(&cases), Some(first));
    assert!(active(&cases).unwrap());
    cases.insert(inner.clone(), tag(2, wide));
    assert!(!active(&cases).unwrap());
    for invalid in [tag(1, first), tag(2, StructuralCaseId::new(9).unwrap())] {
        cases.insert(inner.clone(), invalid);
        assert_eq!(stored(&cases), None);
        assert!(active(&cases).is_err());
    }
    cases.remove(&inner);
    assert!(active(&cases).is_err());
    // An inactive outer payload does not need a nested tag.
    cases.insert(outer, tag(1, first));
    assert!(!active(&cases).unwrap());
}

#[test]
fn omission_cleans_up_the_occupied_member_in_its_own_namespace() {
    for authored_layout in [false, true] {
        check_omitted_member_cleanup(authored_layout);
    }
}

fn check_omitted_member_cleanup(authored_layout: bool) {
    use terminal_psi::{
        BindingRelevance, RecordFieldInitializer, RecordFieldValue, StructuralAffineDiscard,
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralTypeShape, TerminalIdentityIndex,
    };
    let case = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
    let member_id = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let member = StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(1),
        inline_carrier: None,
        id: member_id,
        identity: TerminalIdentityIndex(1),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(structural_type(2)),
        storage: None,
    };
    let fields = vec![member.clone()];
    let cases = vec![StructuralCaseDeclaration {
        id: case,
        identity: TerminalIdentityIndex(3),
        declaration_identity: TerminalIdentityIndex(3),
        fields: vec![member],
    }];
    let shape = if authored_layout {
        let byte = layout_plans::StorageGeometry {
            byte_size: 1,
            byte_alignment: 1,
        };
        let mut geometry =
            layout_plans::packing::conventional_sum_geometry(byte, [byte], [[byte]]).unwrap();
        geometry.case_tag_values = Some(vec![42]);
        StructuralTypeShape::TargetSum {
            fields,
            cases,
            storage: terminal_psi::StructuralSumStorage::Resolved(std::sync::Arc::new(geometry)),
        }
    } else {
        StructuralTypeShape::Mixed { fields, cases }
    };
    let declarations = [
        affine_declaration(1, shape),
        affine_declaration(2, StructuralTypeShape::Opaque),
    ];
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    let root = StructuralAffineDiscard {
        place: place(1),
        path: vec![],
        structural_type: structural_type(1),
    };
    let home = value(77, 1, vec![]);
    let cases = FlatOrderedMap::from([(
        crate::boundary::values::StructuralRuntimePlace::from(&home),
        crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
            structural_type: root.structural_type,
            case,
        },
    )]);
    let values =
        crate::storage::runtime_rows::DensePlaceRows::from_rows(None, [(root.place, home)])
            .unwrap();
    for omit_payload in [false, true] {
        let members = [!omit_payload, omit_payload].map(|omitted| RecordFieldInitializer {
            field: member_id,
            value: if omitted {
                RecordFieldValue::Uninitialized
            } else {
                RecordFieldValue::Structural(StructuralArgument::whole(
                    place(2),
                    StructuralAccess::Owned,
                ))
            },
        });
        let mut frontier = crate::SortedIdSet::from([root.clone()]);
        super::exclude_uninitialized_fields(
            &types,
            &mut frontier,
            &root,
            (Some(case), &members),
            &|_| Some(case),
        )
        .unwrap();
        let direct = vec![field("left")];
        let payload = vec![StructuralPathSegment::Case(case), field("left")];
        for (member, vacant) in [(&direct, !omit_payload), (&payload, omit_payload)] {
            assert_eq!(
                terminal_psi::uninitialized_constructor_member(
                    &declarations[0].shape,
                    Some(case),
                    &members,
                    member
                ),
                vacant
            );
        }
        let (retained, omitted) = if omit_payload {
            (direct, payload)
        } else {
            (payload, direct)
        };
        let discard = |frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>, path| {
            super::consume_affine_discard(
                &types,
                &values,
                &cases,
                frontier,
                std::iter::empty(),
                &StructuralAffineDiscard {
                    place: root.place,
                    path,
                    structural_type: structural_type(2),
                },
            )
        };
        assert_eq!(
            discard(&mut frontier, omitted),
            Err(TerminalInterpretError::AffineFrontierMismatch)
        );
        discard(&mut frontier, retained.clone()).unwrap();
        assert!(frontier.is_empty());
        assert_eq!(
            discard(&mut frontier, retained),
            Err(TerminalInterpretError::AffineFrontierMismatch)
        );
    }
}

#[test]
fn decomposition_partitions_custody_without_moving_its_home() {
    use terminal_psi::{
        BindingRelevance, StructuralAffineDiscard, StructuralFieldDeclaration, StructuralFieldType,
        StructuralRecordStorage, StructuralTypeShape,
    };
    let declarations = [
        affine_declaration(
            1,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: vec![StructuralFieldDeclaration {
                    inline_carrier: None,
                    storage: None,
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: terminal_psi::TerminalIdentityIndex(1),
                    declaration_identity: terminal_psi::TerminalIdentityIndex(1),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(structural_type(2)),
                }],
            },
        ),
        affine_declaration(2, StructuralTypeShape::Opaque),
    ];
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    let home = value(77, 1, Vec::new());
    let values =
        crate::storage::runtime_rows::DensePlaceRows::from_rows(None, [(place(1), home.clone())])
            .unwrap();
    let subject = StructuralArgument {
        place: place(1),
        path: Vec::new().into(),
        access: StructuralAccess::Owned,
    };
    let wrapper = StructuralAffineDiscard {
        place: place(1),
        path: Vec::new(),
        structural_type: structural_type(1),
    };
    let mut frontier = crate::SortedIdSet::from([wrapper.clone()]);
    let empty_refs = FlatOrderedMap::new();
    let empty_cases = FlatOrderedMap::new();
    let decompose = |types: &crate::embedding::program::ProgramDeclarations<'_, _>,
                     frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
                     claims: &mut crate::SortedIdMap<ClaimId, LiveClaim>| {
        super::decompose_owned_subject(
            types,
            &values,
            &empty_refs,
            &empty_cases,
            frontier,
            claims,
            &subject,
            structural_type(1),
        )
    };
    let validate_frontier =
        |types: &crate::embedding::program::ProgramDeclarations<'_, _>,
         frontier: &crate::SortedIdSet<StructuralAffineDiscard>,
         claims: &crate::SortedIdMap<ClaimId, LiveClaim>| {
            super::validate_complete_affine_frontier(
                types,
                &values,
                &empty_cases,
                frontier,
                claims.values(),
                &subject,
                structural_type(1),
            )
        };
    // Independent claims must remain settled by an explicit correspondence.
    assert!(
        decompose(
            &types,
            &mut frontier,
            &mut crate::SortedIdMap::from([(claim(1), linear(1, Vec::new()))]),
        )
        .is_err()
    );
    assert_eq!(frontier, crate::SortedIdSet::from([wrapper]));
    decompose(&types, &mut frontier, &mut crate::SortedIdMap::new()).unwrap();
    assert_eq!(values.get(&place(1)), Some(&home));
    assert_eq!(
        frontier,
        crate::SortedIdSet::from([StructuralAffineDiscard {
            place: place(1),
            path: vec![field("left")],
            structural_type: structural_type(2),
        }])
    );
    assert!(decompose(&types, &mut frontier, &mut crate::SortedIdMap::new()).is_err());
    assert!(
        super::consume_affine_projection(&types, &values, &empty_cases, &mut frontier, &subject)
            .is_err()
    );

    for has_sibling in [false, true] {
        let mut declarations = declarations.to_vec();
        declarations[1].multiplicity = StructuralMultiplicity::Linear;
        declarations[1].owns_linear_claim = true;
        if has_sibling {
            let sibling = affine_declaration(3, StructuralTypeShape::Opaque);
            declarations.push(sibling);
            let StructuralTypeShape::Record { fields, .. } = &mut declarations[0].shape else {
                panic!("record wrapper");
            };
            let mut sibling = fields[0].clone();
            sibling.id = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
            sibling.identity = terminal_psi::TerminalIdentityIndex(2);
            sibling.declaration_identity = sibling.identity;
            sibling.field_type = StructuralFieldType::Structural(structural_type(3));
            fields.push(sibling);
        }
        let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
        let mut claims = crate::SortedIdMap::from([(claim(1), linear(1, vec![field("left")]))]);
        let retained_claims = claims.clone();
        let mut frontier = super::whole_value_frontier(
            &types,
            place(1),
            structural_type(1),
            StructuralMultiplicity::Affine,
            claims.values().map(|claim| claim.path.as_slice()),
            &|_| None,
        )
        .unwrap();
        assert_eq!(frontier.len(), usize::from(has_sibling));
        validate_frontier(&types, &frontier, &claims).unwrap();
        decompose(&types, &mut frontier, &mut claims).unwrap();
        assert_eq!(claims, retained_claims);
        assert_eq!(frontier.len(), 1 + usize::from(has_sibling));
        let retained_frontier = frontier.clone();
        // A whole-parent move uses this same validator when no component
        // covers its root. Its separately owned child cannot stand in for it.
        assert!(
            !frontier
                .iter()
                .any(|entry| subject.path.starts_with(&entry.path))
        );
        assert_eq!(
            validate_frontier(&types, &frontier, &claims),
            Err(TerminalInterpretError::AffineFrontierMismatch)
        );
        assert_eq!(
            decompose(&types, &mut frontier, &mut claims),
            Err(TerminalInterpretError::AffineFrontierMismatch)
        );
        assert_eq!(claims, retained_claims);
        assert_eq!(frontier, retained_frontier);
    }
}

fn guarded_types() -> [terminal_psi::StructuralTypeDeclaration; 2] {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let case = |n| StructuralCaseId::new(n).unwrap();
    let selected_field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(structural_type(2)),
        storage: None,
    };
    let alternatives = [case(1), case(2)]
        .into_iter()
        .map(|id| StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex(id.get() as u32 + 1),
            fields: if id == case(2) {
                vec![selected_field.clone()]
            } else {
                Vec::new()
            },
        })
        .collect();
    let sum = StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id: structural_type(1),
        identity: TerminalIdentityIndex(4),
        declaration_identity: Default::default(),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Linear,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: alternatives,
        },
    };
    let leaf = StructuralTypeDeclaration {
        id: structural_type(2),
        identity: TerminalIdentityIndex(5),
        owns_linear_claim: true,
        shape: StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
        ..sum.clone()
    };
    [sum, leaf]
}

fn guarded_argument_program(
    types: &[terminal_psi::StructuralTypeDeclaration],
    parameter: &StructuralParameterDeclaration,
    ordinary: EntryClaim,
) -> std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'static>> {
    let mut program = crate::engine::calls::frames::tests::empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    for name in ["left", "Left", "Right", "Either", "Resource"] {
        identities.intern(name);
    }
    module.identities = identities.build();
    module.types.structural_types = types.to_vec();
    let machine = &mut module.machines[0];
    machine.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
    machine.structural_parameters = vec![parameter.clone()];
    machine.structural_places = vec![terminal_psi::StructuralPlaceDeclaration {
        id: parameter.place,
        kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
    }]
    .into();
    machine.entry_claims = vec![ordinary];
    program
}

#[test]
fn a_linear_move_consumes_an_empty_case_but_requires_the_selected_payload() {
    use crate::boundary::structural_inputs::contents::TerminalStructuralContents;
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{OperationId, StructuralCaseId};
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralOperationResult,
        StructuralResultClaimBinding,
    };

    let empty = StructuralCaseId::new(1).unwrap();
    let full = StructuralCaseId::new(2).unwrap();
    let input = parameter(2, 0, 1, StructuralMultiplicity::Linear);
    let path = vec![StructuralPathSegment::Case(full), field("left")];
    let program = guarded_argument_program(
        &guarded_types(),
        &input,
        EntryClaim {
            claim: claim(1),
            input: input.place,
            path: path.clone().into(),
        },
    );
    let start = |selected| {
        TerminalExecution::start_with_program(
            program.clone(),
            &[],
            crate::TerminalStructuralInputs {
                arguments: &[value(9, 1, Vec::new())],
                contents: &[TerminalStructuralContents {
                    argument_index: 0,
                    values: vec![crate::TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: crate::TerminalStorageContents::Case(selected),
                    }],
                }],
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap()
    };
    let source = StructuralArgument::whole(input.place, StructuralAccess::Owned);
    let destination = place(3);
    let operation = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: destination,
            structural_type: input.structural_type,
            multiplicity: input.multiplicity,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: vec![StructuralResultClaimBinding {
                claim: claim(1),
                path: path.into(),
            }]
            .into(),
        })),
        OperationKind::MoveStructuralValue {
            source: source.clone(),
        },
    );

    let mut vacant = start(empty);
    let mut consumed = Vec::new();
    let mut frontier = vacant.live_affine_frontier.clone();
    assert!(
        vacant
            .stage_constructor_operand(&source, &mut frontier, &mut consumed)
            .unwrap()
    );
    assert_eq!(consumed, std::slice::from_ref(&source));
    assert_eq!(
        vacant.stage_constructor_operand(&source, &mut frontier, &mut consumed),
        Err(TerminalInterpretError::ClaimTransferMismatch)
    );
    vacant.execute_move_structural_value(&operation).unwrap();
    assert!(!vacant.result_place_in_use(input.place));
    let moved = vacant.structural_value(destination).unwrap();
    assert_eq!(vacant.stored_case_at_value(moved, &[]), Some(empty));
    assert!(vacant.live_claims.is_empty());

    let mut missing = start(full);
    assert!(missing.live_claims.remove(&claim(1)).is_some());
    assert!(missing.execute_move_structural_value(&operation).is_err());
    assert!(missing.structural_value(input.place).is_ok());
    assert!(!missing.result_place_in_use(destination));
}

#[test]
fn entry_content_follows_the_active_argument_claim() {
    use crate::boundary::structural_inputs::TerminalStructuralInputs;
    use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
    use crate::boundary::structural_inputs::contents::TerminalStructuralContents;
    use crate::boundary::values::StructuralRuntimePlace;
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentPlaceSegment, ContentPlaceVersion,
        ContentProjectionIdentity, ContentStructuralPlace, StructuralCaseId,
    };
    use terminal_psi::{ClaimContentProjection, ContentEntryClaim};

    let case = |n| StructuralCaseId::new(n).unwrap();
    let types = guarded_types();
    let value = value(9, 1, Vec::new());
    let param = parameter(2, 0, 1, StructuralMultiplicity::Linear);
    let values = crate::storage::runtime_rows::DensePlaceRows::from_rows(
        None,
        [(param.place, value.clone())],
    )
    .unwrap();
    let home = StructuralRuntimePlace::from(&value);
    let path = vec![StructuralPathSegment::Case(case(2)), field("left")];
    let ordinary = EntryClaim {
        claim: claim(1),
        input: param.place,
        path: path.clone().into(),
    };
    let make_content = |claim| ContentEntryClaim {
        claim,
        input: ContentStructuralPlace {
            version: ContentPlaceVersion::Entry,
            root: param.place,
            segments: vec![
                ContentPlaceSegment::Case("Right".into()),
                ContentPlaceSegment::Field("left".into()),
            ],
        },
        projections: vec![ClaimContentProjection {
            projection: ContentProjectionIdentity {
                domain: semantic_vocabulary::ContentDomainId::new(1).unwrap(),
                projection_report_fingerprint: 7,
            },
            algebra: ContentAlgebra {
                kind: ContentAlgebraKind::Quantity,
                parameter: "Bytes".into(),
            },
        }],
    };
    let attached = make_content(claim(1));
    let mut independent = make_content(claim(2));
    independent.input.segments.clear();
    let argument = StructuralArgument {
        place: place(5),
        path: Vec::new().into(),
        access: StructuralAccess::Owned,
    };
    let transfer = ClaimTransfer {
        claim: claim(5),
        argument_index: 0,
        path: path.clone().into(),
    };
    let mut program = guarded_argument_program(&types, &param, ordinary.clone());
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let machine = &mut module.machines[0];
    machine.content_entry_claims = vec![attached.clone(), independent.clone()];
    let start = |contents: &[TerminalStructuralContents]| {
        crate::engine::execution::TerminalExecution::start_with_program(
            program.clone(),
            &[],
            TerminalStructuralInputs {
                arguments: std::slice::from_ref(&value),
                contents,
                ..Default::default()
            },
            None,
            None,
        )
    };
    assert!(
        start(&[]).is_err(),
        "a guarded entry needs actual case membership"
    );
    for selected in [case(1), case(2)] {
        let active = selected == case(2);
        let execution = start(&[TerminalStructuralContents {
            argument_index: 0,
            values: vec![crate::TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: crate::TerminalStorageContents::Case(selected),
            }],
        }])
        .unwrap();
        assert_eq!(execution.live_claims.contains_key(&claim(1)), active);
        assert!(execution.live_claims.contains_key(&claim(2)));
        let caller = if active {
            crate::SortedIdMap::from([(claim(5), linear(5, path.clone()))])
        } else {
            crate::SortedIdMap::new()
        };
        let (_, received) = transfer_claims(
            &crate::embedding::program::ProgramDeclarations::new(&types),
            &FlatOrderedMap::from([(
                home.clone(),
                StructuralCaseContents {
                    structural_type: structural_type(1),
                    case: selected,
                },
            )]),
            &caller,
            std::slice::from_ref(&argument),
            std::slice::from_ref(&transfer),
            std::slice::from_ref(&param),
            std::slice::from_ref(&ordinary),
            &[attached.clone(), independent.clone()],
            &values,
        )
        .unwrap();
        assert_eq!(received.contains_key(&claim(1)), active);
        assert!(
            received.contains_key(&claim(2)),
            "independent content-only input"
        );
    }
}

fn pair_transfer(
    caller_claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
) -> Result<
    (
        crate::SortedIdMap<ClaimId, LiveClaim>,
        crate::SortedIdMap<ClaimId, LiveClaim>,
    ),
    TerminalInterpretError,
> {
    let callee = parameter(2, 0, 1, StructuralMultiplicity::Affine);
    let callee_values = crate::storage::runtime_rows::DensePlaceRows::from_rows(
        None,
        [(callee.place, value(9, 1, Vec::new()))],
    )
    .unwrap();
    transfer_claims(
        &crate::embedding::program::ProgramDeclarations::new(&[]),
        &FlatOrderedMap::new(),
        caller_claims,
        &[StructuralArgument {
            place: place(5),
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        }],
        &[
            ClaimTransfer {
                claim: claim(2),
                argument_index: 0,
                path: vec![field("right")].into(),
            },
            ClaimTransfer {
                claim: claim(3),
                argument_index: 0,
                path: vec![field("left")].into(),
            },
        ],
        std::slice::from_ref(&callee),
        &[
            EntryClaim {
                claim: claim(1),
                input: callee.place,
                path: vec![field("left")].into(),
            },
            EntryClaim {
                claim: claim(2),
                input: callee.place,
                path: vec![field("right")].into(),
            },
        ],
        &[],
        &callee_values,
    )
}

#[test]
fn a_borrow_keeps_its_claim_while_an_owned_sibling_transfers() {
    let claims = crate::SortedIdMap::from([
        (claim(1), linear(5, vec![field("left")])),
        (claim(2), linear(5, vec![field("right")])),
    ]);
    let receipt = terminal_psi::CompletionReceipt {
        claim: claim(2),
        argument_index: 1,
        path: vec![].into(),
    };
    let forged = terminal_psi::CompletionReceipt {
        claim: claim(1),
        argument_index: 0,
        path: vec![].into(),
    };
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        let arguments = [
            StructuralArgument {
                place: place(5),
                path: vec![field("left")].into(),
                access,
            },
            StructuralArgument {
                place: place(5),
                path: vec![field("right")].into(),
                access: StructuralAccess::Owned,
            },
        ];
        assert_eq!(
            super::complete_claims(&claims, &arguments, std::slice::from_ref(&receipt)).unwrap(),
            crate::SortedIdMap::from([(claim(1), linear(5, vec![field("left")]))])
        );
        assert_eq!(
            super::complete_claims(&claims, &arguments, &[forged.clone(), receipt.clone()]),
            Err(TerminalInterpretError::CompletionReceiptMismatch)
        );
    }
}

#[test]
fn completion_receipts_cover_each_projected_claim_once() {
    let claims = crate::SortedIdMap::from([
        (claim(1), linear(5, vec![field("left")])),
        (claim(2), linear(5, vec![field("right")])),
    ]);
    let arguments = [StructuralArgument {
        place: place(5),
        path: vec![field("right")].into(),
        access: StructuralAccess::Owned,
    }];
    let receipt = terminal_psi::CompletionReceipt {
        claim: claim(2),
        argument_index: 0,
        path: Vec::new().into(),
    };
    let complete = |receipts: &[terminal_psi::CompletionReceipt]| {
        super::complete_claims(&claims, &arguments, receipts)
    };
    assert_eq!(
        complete(std::slice::from_ref(&receipt)).unwrap(),
        crate::SortedIdMap::from([(claim(1), linear(5, vec![field("left")]))])
    );
    let mismatch = Err(TerminalInterpretError::CompletionReceiptMismatch);
    assert_eq!(complete(&[]), mismatch);
    assert_eq!(complete(&[receipt.clone(), receipt.clone()]), mismatch);
    assert_eq!(
        complete(&[terminal_psi::CompletionReceipt {
            claim: claim(1),
            ..receipt
        }]),
        mismatch
    );
}

#[test]
fn claim_transfers_join_entry_claims_by_path_not_position() {
    let caller = crate::SortedIdMap::from([
        (claim(2), linear(5, vec![field("right")])),
        (claim(3), linear(5, vec![field("left")])),
    ]);
    let (remaining, callee) = pair_transfer(&caller).unwrap();
    assert!(remaining.is_empty());
    assert_eq!(callee[&claim(1)], linear(2, vec![field("left")]));
    assert_eq!(callee[&claim(2)], linear(2, vec![field("right")]));
}

#[test]
fn claim_transfer_without_its_entry_path_refuses() {
    let caller = crate::SortedIdMap::from([
        (claim(2), linear(5, vec![field("right")])),
        (claim(3), linear(5, vec![field("middle")])),
    ]);
    assert_eq!(
        pair_transfer(&caller),
        Err(TerminalInterpretError::ClaimTransferMismatch)
    );
}

#[test]
fn claim_transfers_cannot_match_one_entry_claim_twice() {
    let caller = crate::SortedIdMap::from([
        (claim(2), linear(5, vec![field("right")])),
        (claim(3), linear(5, vec![field("right")])),
    ]);
    assert_eq!(
        pair_transfer(&caller),
        Err(TerminalInterpretError::ClaimTransferMismatch)
    );
}

#[test]
fn disjoint_projections_of_one_root_bind_as_separate_arguments() {
    let parameters = [
        parameter(1, 0, 3, StructuralMultiplicity::Affine),
        parameter(2, 1, 3, StructuralMultiplicity::Affine),
    ];
    let bound = bind_structural_arguments(
        &parameters,
        &[
            value(7, 3, vec![field("right")]),
            value(7, 3, vec![field("left")]),
        ],
        None,
    )
    .unwrap();
    assert_eq!(bound.len(), 2);
}

#[test]
fn overlapping_custody_bearing_arguments_still_alias() {
    let parameters = [
        parameter(1, 0, 3, StructuralMultiplicity::Affine),
        parameter(2, 1, 3, StructuralMultiplicity::Affine),
    ];
    assert_eq!(
        bind_structural_arguments(
            &parameters,
            &[
                value(7, 3, vec![field("left")]),
                value(7, 3, vec![field("left")]),
            ],
            None,
        )
        .unwrap_err(),
        TerminalInterpretError::StructuralArgumentAliasing(7)
    );
}

#[test]
fn active_qualifications_preserve_case_and_argument_error_order() {
    let required = terminal_psi::StructuralPathQualification {
        path: [field("left")].into(),
        domain: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
    };
    let mut parameters = [
        parameter(1, 0, 3, StructuralMultiplicity::Affine),
        parameter(2, 1, 3, StructuralMultiplicity::Affine),
    ];
    for input in &mut parameters {
        input.projected_qualifications.push(required.clone());
    }
    let sources = [50, 51].map(|raw| StructuralArgument {
        place: place(raw),
        path: Vec::new().into(),
        access: StructuralAccess::Owned,
    });
    let types = crate::embedding::program::ProgramDeclarations::new(&[]);
    let bind = |arguments: &[TerminalStructuralValue], active: [Option<bool>; 2]| {
        super::bind_active_retained_arguments(
            &parameters,
            &sources,
            arguments,
            &[Default::default(), Default::default()],
            &|index, path| {
                assert_eq!(path, required.path.as_ref());
                active[index].ok_or_else(super::malformed)
            },
            &types,
            None,
        )
    };
    let mut values = [value(7, 3, vec![]), value(8, 3, vec![])];
    assert_eq!(bind(&values, [Some(false); 2]).unwrap().len(), 2);
    assert!(matches!(
        bind(&values, [Some(true), None]),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    assert_eq!(
        bind(&values, [Some(true); 2]).unwrap_err(),
        TerminalInterpretError::StructuralQualificationMissing(place(1))
    );
    assert_eq!(
        bind(&values, [Some(false), Some(true)]).unwrap_err(),
        TerminalInterpretError::StructuralQualificationMissing(place(2))
    );
    values[0].projected_qualifications.push(required.clone());
    assert_eq!(bind(&values, [Some(true), Some(false)]).unwrap().len(), 2);
    values[0].structural_type = structural_type(4);
    assert!(matches!(
        bind(&values, [Some(true); 2]),
        Err(TerminalInterpretError::StructuralArgumentType { .. })
    ));
    values[0].projected_qualifications.push(required.clone());
    assert_eq!(
        bind(&values, [Some(true); 2]).unwrap_err(),
        TerminalInterpretError::StructuralQualificationsNonCanonical
    );
}

#[test]
fn primitive_binding_uses_structural_slots_and_preserves_error_order() {
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::scalar_storage::ScalarStorageRows;
    use crate::{TerminalScalarValue, TerminalStructuralPrimitiveValue};
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let machine = &mut module.machines[0];
    machine.structural_parameters = vec![
        parameter(1, 0, 2, StructuralMultiplicity::Affine),
        parameter(2, 1, 1, StructuralMultiplicity::Affine),
        parameter(3, 2, 2, StructuralMultiplicity::Affine),
    ];
    let declarations = [
        affine_declaration(1, boolean_array()),
        affine_declaration(
            2,
            terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
        ),
    ];
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    let mut values = crate::storage::runtime_rows::DensePlaceRows::new(None);
    for id in [1, 3] {
        values.insert(place(id), value(id, 2, Vec::new())).unwrap();
    }
    let argument = |argument_index| TerminalStructuralPrimitiveValue {
        argument_index,
        value: TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
    };
    let bind = |arguments: &[TerminalStructuralPrimitiveValue], initialized: &[u32], storage| {
        super::bind_structural_primitive_values(
            machine,
            &types,
            &values,
            arguments,
            storage,
            initialized,
            None,
        )
    };
    let empty = || ScalarStorageRows::new(None);
    let (_, places) = bind(&[argument(2), argument(0)], &[], empty()).unwrap();
    assert_eq!(places.get(&2).unwrap().opaque_identity, 3);
    assert_eq!(places.get(&0).unwrap().opaque_identity, 1);
    for index in [1, 2, u32::MAX] {
        assert_eq!(
            bind(&[argument(2), argument(index)], &[], empty()).unwrap_err(),
            TerminalInterpretError::StructuralPrimitiveValueInvalid {
                argument_index: index
            }
        );
    }
    let initialized = [1, 0, 0];
    assert_eq!(
        bind(&[], &initialized, empty()).unwrap_err(),
        TerminalInterpretError::StructuralPrimitiveValueCount {
            expected: 1,
            actual: 0
        }
    );
    assert!(matches!(
        bind(&[argument(2)], &initialized, empty()),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    let mut storage = empty();
    storage
        .insert(
            places.get(&0).unwrap().clone(),
            TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
        )
        .unwrap();
    let (_, places) = bind(&[argument(2)], &initialized, storage).unwrap();
    assert_eq!(places.len(), 2);
    assert_eq!(places.get(&0).unwrap().opaque_identity, 1);
}

#[test]
fn retained_lender_requires_the_exact_projected_child_for_distinct_sources() {
    let mut parameters = [
        parameter(1, 0, 1, StructuralMultiplicity::Affine),
        parameter(2, 1, 2, StructuralMultiplicity::Unrestricted),
    ];
    parameters[1].access = StructuralAccess::SharedBorrow;
    let values = [value(7, 1, Vec::new()), value(7, 2, vec![field("left")])];
    let sources = [
        StructuralArgument {
            place: place(50),
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        },
        StructuralArgument {
            place: place(51),
            path: vec![StructuralPathSegment::Referent].into(),
            access: StructuralAccess::SharedBorrow,
        },
    ];
    let bind = |identity, path| {
        let provenance = [
            super::StructuralArgumentProvenance::default(),
            super::StructuralArgumentProvenance {
                parameter: None,
                reference_projection: Some(super::StructuralRuntimePlace {
                    opaque_identity: identity,
                    path,
                }),
            },
        ];
        super::bind_active_retained_arguments(
            &parameters,
            &sources,
            &values,
            &provenance,
            &|_, _| Ok(true),
            &crate::embedding::program::ProgramDeclarations::new(&[]),
            None,
        )
    };
    assert_eq!(bind(7, vec![field("left")]).unwrap().len(), 2);
    for (identity, path) in [
        (8, vec![field("left")]),
        (7, vec![field("right")]),
        (7, Vec::new()),
    ] {
        assert_eq!(
            bind(identity, path).unwrap_err(),
            TerminalInterpretError::StructuralArgumentAliasing(7)
        );
    }
}

fn mutable_lender_pair(
    root_shape: terminal_psi::StructuralTypeShape,
    child_path: Vec<StructuralPathSegment>,
    admitted_parent_access: StructuralAccess,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    let declarations = [
        terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: structural_type(1),
            identity: terminal_psi::TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: root_shape,
            scalar_restriction: None,
        },
        terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: structural_type(2),
            identity: terminal_psi::TerminalIdentityIndex(2),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
            scalar_restriction: None,
        },
    ];
    let mut parameters = [
        parameter(1, 0, 1, StructuralMultiplicity::Unrestricted),
        parameter(2, 1, 2, StructuralMultiplicity::Unrestricted),
    ];
    for parameter in &mut parameters {
        parameter.access = StructuralAccess::MutableBorrow;
    }
    let values = [value(7, 1, Vec::new()), value(7, 2, child_path)];
    let sources = [50, 51].map(|raw| StructuralArgument {
        place: place(raw),
        path: Vec::new().into(),
        access: StructuralAccess::MutableBorrow,
    });
    let mut source_parameters = parameters.clone();
    source_parameters[0].place = place(50);
    source_parameters[0].access = admitted_parent_access;
    source_parameters[1].place = place(51);
    let provenance =
        source_parameters
            .each_ref()
            .map(|parameter| super::StructuralArgumentProvenance {
                parameter: Some(parameter),
                reference_projection: None,
            });
    assert_eq!(
        bind_structural_arguments(&parameters, &values, None).unwrap_err(),
        TerminalInterpretError::StructuralArgumentAliasing(7),
    );
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    super::bind_active_retained_arguments(
        &parameters,
        &sources,
        &values,
        &provenance,
        &|argument_index, path| {
            crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                &types,
                &values[argument_index],
                &FlatOrderedMap::new(),
                path,
            )
        },
        &types,
        None,
    )
}

fn boolean_array() -> terminal_psi::StructuralTypeShape {
    terminal_psi::StructuralTypeShape::FixedArray {
        element: structural_type(2),
        length: terminal_psi::ArrayExtent::Literal(2),
    }
}

#[test]
fn internal_call_retains_admitted_mutable_parent_and_inline_child() {
    let values = mutable_lender_pair(
        boolean_array(),
        vec![StructuralPathSegment::FixedIndex(0)],
        StructuralAccess::MutableBorrow,
    )
    .unwrap();
    assert_eq!(values.len(), 2);
    assert_eq!(
        values.get(&place(2)).unwrap().path,
        vec![StructuralPathSegment::FixedIndex(0)]
    );
}

#[test]
fn retained_mutable_parent_does_not_admit_duplicate_extent_or_shared_source() {
    for (path, access) in [
        (Vec::new(), StructuralAccess::MutableBorrow),
        (
            vec![StructuralPathSegment::FixedIndex(0)],
            StructuralAccess::SharedBorrow,
        ),
    ] {
        assert_eq!(
            mutable_lender_pair(boolean_array(), path, access).unwrap_err(),
            TerminalInterpretError::StructuralArgumentAliasing(7),
        );
    }
}

#[test]
fn stored_pointer_cannot_supply_inline_child_lineage() {
    assert_eq!(
        mutable_lender_pair(
            terminal_psi::StructuralTypeShape::Reference {
                referent: structural_type(2),
                access: StructuralAccess::MutableBorrow,
            },
            vec![StructuralPathSegment::Referent],
            StructuralAccess::MutableBorrow,
        )
        .unwrap_err(),
        TerminalInterpretError::StructuralArgumentAliasing(7),
    );
}
