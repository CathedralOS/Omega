// Tests for descriptor_results::payload::history: exercises incremental cut reuse, join meets, copy-on-write detachment, content-independent grant retirement, and runtime-indexed element stores.

use super::*;
use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorPathSegment,
};
use semantic_vocabulary::{
    BlockId, IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType, ValueId,
};

fn position(block: u64) -> DescriptorPosition {
    (BlockId::new(block).unwrap(), 0)
}

fn condition(value: u64) -> Proposition {
    Proposition::Equal(
        ScalarTerm::Boolean(true),
        ScalarTerm::value(
            ValueId::new(value).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    )
}

fn forked_history(branches: &[u64]) -> (DescriptorMachine, PayloadMembershipContract) {
    let root = PlaceId::new(1).unwrap();
    let carrier = StructuralTypeId::new(1).unwrap();
    let step = |targets: &[u64]| DescriptorFlowStep {
        successors: targets
            .iter()
            .map(|target| DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::from([]),
                edge: None,
                effects: Vec::new(),
                definitions: Vec::new(),
                target: position(*target),
                parameters: Vec::new(),
                bindings: Vec::new(),
            })
            .collect(),
        ..Default::default()
    };
    let machine = DescriptorMachine {
        places: vec![DescriptorPlace::parameter(
            root,
            0,
            StructuralAccess::Owned,
            carrier,
        )],
        place_types: FlatIdMap::from([(root, carrier)]),
        flow: FlatIdMap::from([
            (position(1), step(branches)),
            (position(2), step(&[4])),
            (position(3), step(&[4])),
            (position(4), step(&[])),
        ])
        .into(),
        payload_entry_predicates: Some((
            semantic_vocabulary::PropositionContext::from_value_types([
                (
                    ValueId::new(1).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                (
                    ValueId::new(2).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
            ])
            .unwrap(),
            vec![condition(2)],
        )),
        payload_scalar_postconditions: crate::descriptors::descriptor_results::FlatIdSlices::from(
            [(position(2), vec![condition(1)])],
        ),
        normal_exits: vec![position(4)],
        ..DescriptorMachine::empty(MachineId::new(1).unwrap(), position(1))
    };
    let contract = PayloadMembershipContract {
        carrier,
        scalar_requirements: vec![condition(1)],
        scalar_observations: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    (machine, contract)
}

#[test]
fn shared_history_refuses_another_inventory_or_same_coordinate_graph() {
    let (machine, contract) = forked_history(&[2, 3]);
    let identity = machine.id;
    let entry = machine.entry;
    let graph = [machine];
    let root = PlaceId::new(1).unwrap();
    let contracts = [(root, contract)];
    let mut history = PayloadMembershipHistory::for_current_contracts(
        &[],
        &[],
        &graph,
        identity,
        &[],
        &contracts,
    )
    .unwrap();
    let mut views = DescriptorAnalysis::new(&[], &graph);
    history
        .current_payload_contract_in(&mut views, entry, root)
        .unwrap();
    assert!(history.dataflow.prior_cut.is_some());

    let mut borrowed = DescriptorAnalysis::with_borrowed_storage_slots(&[], &graph);
    assert_eq!(
        history
            .current_payload_contract_in(&mut borrowed, entry, root)
            .err(),
        Some("payload history analysis changed its descriptor inventory")
    );
    let other_graph = [forked_history(&[2, 3]).0];
    let mut same_coordinates = DescriptorAnalysis::new(&[], &other_graph);
    assert_eq!(
        history
            .current_payload_contract_in(&mut same_coordinates, entry, root)
            .err(),
        Some("payload history analysis belongs to another immutable source graph")
    );
    assert!(history.dataflow.prior_cut.is_some());
    history
        .current_payload_contract_in(&mut views, entry, root)
        .unwrap();
    assert_eq!(history.dataflow.inventory, Some(DescriptorSlotKind::Views));
}

#[test]
fn entry_observation_does_not_inherit_an_unpublished_ambient_premise() {
    let (machine, source) = forked_history(&[2, 3]);
    let observed = current_payload_contract(
        &[],
        &[],
        std::slice::from_ref(&machine),
        machine.id,
        machine.entry,
        PlaceId::new(1).unwrap(),
        &|_| Some(source.clone()),
    )
    .unwrap();
    assert_eq!(observed.scalar_requirements, vec![condition(1)]);
}

#[test]
fn joined_payload_keeps_both_paths_facts_but_not_a_retired_instance() {
    for branches in [[2, 3], [3, 2]] {
        for retire in [false, true] {
            let (mut machine, source) = forked_history(&branches);
            if retire {
                machine
                    .payload_scalar_definitions
                    .insert(position(3), ScalarIdList::Single(ValueId::new(1).unwrap()));
            }
            let observed = current_payload_contract(
                &[],
                &[],
                std::slice::from_ref(&machine),
                machine.id,
                position(4),
                PlaceId::new(1).unwrap(),
                &|_| Some(source.clone()),
            )
            .unwrap();
            let mut expected = vec![condition(2)];
            if !retire {
                expected.push(condition(1));
            }
            expected.sort();
            assert_eq!(observed.scalar_requirements, expected);
        }
    }
}

#[test]
fn predicate_edge_captures_both_arrival_routes_before_instance_retirement() {
    use terminal_psi::{StructuralTypeShape, TerminalIdentityIndex};

    let root = PlaceId::new(1).unwrap();
    let selected = PlaceId::new(2).unwrap();
    let predicate = Proposition::Conjunction(vec![condition(3), condition(4)]);
    for retire in [false, true] {
        let (mut machine, source) = forked_history(&[2]);
        let _ = machine.flow.remove(&position(3));
        let types = [StructuralTypeDeclaration {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: true,
            ..crate::fixtures::structural_type(
                source.carrier,
                TerminalIdentityIndex(1),
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            )
        }];
        machine.places.push(DescriptorPlace::local(selected));
        machine.place_types.insert(selected, source.carrier);
        let edge = &mut machine.flow.get_mut(&position(2)).unwrap().successors[0];
        edge.parameters = vec![
            DescriptorLocation::whole(root),
            DescriptorLocation::whole(selected),
        ];
        edge.bindings = vec![
            DescriptorFlowBinding::new(
                DescriptorLocation::whole(root),
                DescriptorLocation::whole(root),
                StructuralAccess::Owned,
                StructuralAccess::Owned,
            )
            .unwrap(),
            DescriptorFlowBinding::new(
                DescriptorFlowSource::Contents(DescriptorContentsQuery {
                    root,
                    steps: Vec::new(),
                }),
                DescriptorLocation::whole(selected),
                StructuralAccess::Owned,
                StructuralAccess::Owned,
            )
            .unwrap(),
        ];
        machine
            .payload_edge_predicates
            .insert(position(2), vec![Some(predicate.clone())]);
        if retire {
            machine.payload_scalar_parameters.insert(
                position(4).0,
                ScalarIdList::Single(ValueId::new(3).unwrap()),
            );
        }
        let mut expected = vec![condition(1), condition(2), condition(4)];
        if !retire {
            expected.extend([condition(3), predicate.clone()]);
        }
        expected.sort();
        for payload in [root, selected] {
            let observed = current_payload_contract(
                &types,
                &[],
                std::slice::from_ref(&machine),
                machine.id,
                position(4),
                payload,
                &|_| Some(source.clone()),
            )
            .unwrap();
            assert_eq!(observed.scalar_requirements, expected);
        }
    }
}

#[test]
fn published_payload_retains_capacity_and_its_complete_theory() {
    let root = PlaceId::new(1).unwrap();
    let carrier = StructuralTypeId::new(1).unwrap();
    let mut requirements = Vec::with_capacity(32);
    requirements.extend([condition(1), condition(2)]);
    requirements.sort();
    let retained_capacity = requirements.capacity();
    let contract = PayloadMembershipContract {
        carrier,
        scalar_observations: Vec::new(),
        scalar_requirements: requirements,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let mut state = State {
        values: Arc::new(PayloadContracts::from([(root, contract)])),
        scalar_requirements: Arc::new(vec![SharedPremise::new(condition(1))]),
        ..Default::default()
    };
    let before = state.contract(root, None).unwrap();
    state.publish_requirements();
    assert_eq!(state.contract(root, None).unwrap(), before);
    let local = &state.values[&root].scalar_requirements;
    assert_eq!(local, &[condition(2)]);
    assert_eq!(local.capacity(), retained_capacity);
    state.publish_requirements();
    assert_eq!(state.contract(root, None).unwrap(), before);
    assert_eq!(
        state.values[&root].scalar_requirements.capacity(),
        retained_capacity
    );
}

#[test]
fn equal_raw_observations_still_normalize_at_meet() {
    let root = PlaceId::new(1).unwrap();
    let observed = super::super::PayloadScalarObservation {
        path: Vec::new(),
        value: Some(ScalarTerm::Boolean(true)),
        entry: None,
    };
    for observations in [
        vec![observed.clone(), observed],
        vec![super::super::PayloadScalarObservation {
            path: Vec::new(),
            value: None,
            entry: None,
        }],
    ] {
        for different_ambient in [false, true] {
            let mut retained = State {
                values: Arc::new(PayloadContracts::from([(
                    root,
                    PayloadMembershipContract {
                        carrier: StructuralTypeId::new(1).unwrap(),
                        scalar_observations: observations.clone(),
                        scalar_requirements: Vec::new(),
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    },
                )])),
                ..Default::default()
            };
            let mut arrival = retained.clone();
            if different_ambient {
                arrival.scalar_requirements = Arc::new(vec![SharedPremise::new(condition(1))]);
            }
            let changed = retained.meet(arrival);
            assert!(
                retained
                    .values
                    .get(&root)
                    .unwrap()
                    .scalar_observations
                    .is_empty()
            );
            assert_eq!(changed, observations.len() == 2);
        }
    }
}

#[test]
fn untouched_payload_rows_stay_shared_and_changed_rows_detach() {
    let root = PlaceId::new(1).unwrap();
    let other = PlaceId::new(2).unwrap();
    let contract = PayloadMembershipContract {
        carrier: StructuralTypeId::new(1).unwrap(),
        scalar_observations: Vec::new(),
        scalar_requirements: vec![condition(1)],
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let original = State {
        values: Arc::new(PayloadContracts::from([
            (root, contract.clone()),
            (other, contract),
        ])),
        ..Default::default()
    };
    let mut later = original.clone();
    later.publish_requirements();
    retire_scalar_instances(&mut later, &[ValueId::new(2).unwrap()]);
    clear(later.values_mut());
    assert!(!super::super::payload_predicates::closure_may_change(
        &[],
        &[],
        later.values.get(&root).unwrap()
    ));
    for root in [root, other] {
        assert!(Arc::ptr_eq(
            &original.values.entries[&root],
            &later.values.entries[&root]
        ));
    }
    later
        .values_mut()
        .get_mut(&root)
        .unwrap()
        .scalar_requirements
        .push(condition(2));
    assert!(!Arc::ptr_eq(
        &original.values.entries[&root],
        &later.values.entries[&root]
    ));
    assert!(Arc::ptr_eq(
        &original.values.entries[&other],
        &later.values.entries[&other]
    ));
    assert_eq!(
        original.values.get(&root).unwrap().scalar_requirements,
        vec![condition(1)]
    );
    assert_eq!(
        later.values.get(&root).unwrap().scalar_requirements,
        vec![condition(1), condition(2)]
    );
}

#[test]
fn publication_and_retirement_detach_only_affected_payload_rows() {
    let root = PlaceId::new(1).unwrap();
    let other = PlaceId::new(2).unwrap();
    let contract = |premise| PayloadMembershipContract {
        carrier: StructuralTypeId::new(1).unwrap(),
        scalar_observations: Vec::new(),
        scalar_requirements: vec![condition(premise)],
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let original = State {
        values: Arc::new(PayloadContracts::from([
            (root, contract(1)),
            (other, contract(2)),
        ])),
        ..Default::default()
    };
    let mut published = original.clone();
    published.scalar_requirements = Arc::new(vec![SharedPremise::new(condition(1))]);
    published.publish_requirements();
    assert!(!Arc::ptr_eq(
        &original.values.entries[&root],
        &published.values.entries[&root]
    ));
    assert!(Arc::ptr_eq(
        &original.values.entries[&other],
        &published.values.entries[&other]
    ));
    assert!(
        published
            .values
            .get(&root)
            .unwrap()
            .scalar_requirements
            .is_empty()
    );
    let mut retired = original.clone();
    retire_scalar_instances(&mut retired, &[ValueId::new(1).unwrap()]);
    assert!(!Arc::ptr_eq(
        &original.values.entries[&root],
        &retired.values.entries[&root]
    ));
    assert!(Arc::ptr_eq(
        &original.values.entries[&other],
        &retired.values.entries[&other]
    ));
    assert!(
        retired
            .values
            .get(&root)
            .unwrap()
            .scalar_requirements
            .is_empty()
    );
    assert_eq!(
        original.values.get(&root).unwrap().scalar_requirements,
        vec![condition(1)]
    );
}

// Only contents strictly inside an existing subject may change
// without replacing that subject's issuer-bound membership.
#[test]
fn content_writes_keep_only_existing_content_independent_memberships() {
    use semantic_vocabulary::{DomainSemanticId, StructuralDomainId};
    use terminal_psi::{
        StructuralDomainDeclaration, StructuralDomainPredicate, StructuralPathQualification,
    };
    let id = |raw| StructuralDomainId::new(raw).unwrap();
    let semantic = |raw| DomainSemanticId::new(raw).unwrap();
    let carrier = StructuralTypeId::new(1).unwrap();
    let domain = |raw| StructuralDomainDeclaration {
        required_memberships: Some(Vec::new()),
        complete_predicate_theory: true,
        predicate: Some(StructuralDomainPredicate {
            subject: PlaceId::new(1).unwrap(),
            proposition: Proposition::Truth,
        }),
        id: id(raw),
        semantic_domain: semantic(raw),
        identity: Default::default(),
        subject_identity: Default::default(),
        carrier,
        content_projection: None,
        byte_predicate: None,
        establishment_routes: Some(Vec::new()),
        access_policy: None,
    };
    let mut predicate = domain(2);
    predicate.predicate = Some(StructuralDomainPredicate {
        subject: PlaceId::new(1).unwrap(),
        proposition: Proposition::Falsehood,
    });
    let mut incomplete = domain(3);
    incomplete.complete_predicate_theory = false;
    let mut predicate_dependency = domain(4);
    predicate_dependency.required_memberships = Some(vec![semantic(2)]);
    let mut independent_dependency = domain(5);
    independent_dependency.required_memberships = Some(vec![semantic(1)]);
    let mut unknown = domain(6);
    unknown.required_memberships = None;
    let mut bytes = domain(7);
    bytes.byte_predicate = Some(terminal_psi::ByteSequencePredicate::AsciiOnly);
    let domains = [
        domain(1),
        predicate,
        incomplete,
        predicate_dependency,
        independent_dependency,
        unknown,
        bytes,
    ];
    let content_independent =
        StructuralDomainDeclaration::content_independent_memberships(&domains);
    assert_eq!(content_independent, [id(1), id(5)]);
    let mut malformed = domains.to_vec();
    let mut cycle = domain(8);
    cycle.required_memberships = Some(vec![semantic(8)]);
    let mut missing = domain(9);
    missing.required_memberships = Some(vec![semantic(99)]);
    let mut missing_predicate = domain(10);
    missing_predicate.predicate = None;
    malformed.extend([cycle, missing, missing_predicate]);
    assert_eq!(
        StructuralDomainDeclaration::content_independent_memberships(&malformed),
        content_independent
    );
    malformed.push(domain(1));
    assert!(StructuralDomainDeclaration::content_independent_memberships(&malformed).is_empty());
    let mut ambiguous = domains.to_vec();
    let mut duplicate_semantic = domain(10);
    duplicate_semantic.semantic_domain = semantic(1);
    ambiguous.push(duplicate_semantic);
    assert!(StructuralDomainDeclaration::content_independent_memberships(&ambiguous).is_empty());
    let first = StructuralPathSegment::FixedIndex(0);
    let second = StructuralPathSegment::FixedIndex(1);
    let original = PayloadMembershipContract {
        carrier,
        scalar_observations: Vec::new(),
        scalar_requirements: Vec::new(),
        qualifications: (1..=7).map(id).collect(),
        projected_qualifications: (1..=7)
            .map(|raw| StructuralPathQualification {
                path: [first.clone()].into(),
                domain: id(raw),
            })
            .chain([StructuralPathQualification {
                path: [second.clone()].into(),
                domain: id(2),
            }])
            .collect(),
    };
    let mut changed = original.clone();
    retire(
        &content_independent,
        &mut changed,
        std::slice::from_ref(&first),
        &[DescriptorPathSegment::FixedIndex(0)],
    );
    assert_eq!(changed.qualifications, [id(1), id(5)]);
    assert_eq!(
        changed.projected_qualifications,
        [StructuralPathQualification {
            path: [second].into(),
            domain: id(2)
        }],
        "an exact field replacement loses its tag; an unrelated sibling survives"
    );
    let mut nested = original.clone();
    retire(
        &content_independent,
        &mut nested,
        &[first.clone(), StructuralPathSegment::FixedIndex(0)],
        &[
            DescriptorPathSegment::FixedIndex(0),
            DescriptorPathSegment::FixedIndex(0),
        ],
    );
    assert_eq!(nested.qualifications, [id(1), id(5)]);
    assert_eq!(
        nested
            .projected_qualifications
            .iter()
            .map(|row| row.domain)
            .collect::<Vec<_>>(),
        [id(1), id(5), id(2)]
    );
    let mut replaced = original.clone();
    retire(&content_independent, &mut replaced, &[], &[]);
    assert!(
        replaced.qualifications.is_empty() && replaced.projected_qualifications.is_empty(),
        "whole replacement or moved-out slot reuse cannot reissue an old tag"
    );
    let root = PlaceId::new(1).unwrap();
    let mut unknown_write = PayloadContracts::from([(root, original)]);
    clear(&mut unknown_write);
    assert!(
        unknown_write.get(&root).unwrap().qualifications.is_empty(),
        "unknown effects retain no content-independent membership shortcut"
    );
    retire(
        &content_independent,
        &mut replaced,
        &[first],
        &[DescriptorPathSegment::FixedIndex(0)],
    );
    assert!(
        replaced.qualifications.is_empty(),
        "an unqualified new producer gains nothing"
    );
}

#[test]
fn incoming_writes_without_a_shape_proof_keep_only_private_content_independent_grants() {
    let (mut machine, mut contract) = forked_history(&[]);
    let owned = machine.places[0].place;
    let borrowed = PlaceId::new(2).unwrap();
    machine.places.push(DescriptorPlace::parameter(
        borrowed,
        1,
        StructuralAccess::MutableBorrow,
        contract.carrier,
    ));
    let grant = semantic_vocabulary::StructuralDomainId::new(1).unwrap();
    let predicate = semantic_vocabulary::StructuralDomainId::new(2).unwrap();
    contract.qualifications = vec![grant, predicate];
    let mut values = PayloadContracts::from([(owned, contract.clone()), (borrowed, contract)]);
    let incoming = |root| DescriptorContentsQuery {
        root,
        steps: vec![],
    };
    retire_incoming_write(&[], &machine, &incoming(borrowed), &[grant], &mut values);
    assert_eq!(values.get(&owned).unwrap().qualifications, vec![grant]);
    assert!(values.get(&borrowed).unwrap().qualifications.is_empty());
    retire_incoming_write(&[], &machine, &incoming(owned), &[grant], &mut values);
    assert!(values.get(&owned).unwrap().qualifications.is_empty());
}

#[test]
fn private_memberships_require_an_owned_image_and_a_disjoint_write() {
    use retirement::{GrantSource, filter_private_grants};
    use terminal_psi::{StructuralPathQualification, TerminalIdentityIndex};
    let (mut machine, mut contract) = forked_history(&[]);
    let root = machine.places[0].place;
    let scalar = crate::fixtures::structural_type(
        StructuralTypeId::new(2).unwrap(),
        TerminalIdentityIndex(2),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let array = StructuralTypeDeclaration {
        id: contract.carrier,
        identity: TerminalIdentityIndex(1),
        shape: StructuralTypeShape::FixedArray {
            element: scalar.id,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
        ..scalar.clone()
    };
    let types = [array, scalar];
    let grant = semantic_vocabulary::StructuralDomainId::new(1).unwrap();
    contract.projected_qualifications = vec![StructuralPathQualification {
        path: [StructuralPathSegment::FixedIndex(0)].into(),
        domain: grant,
    }];
    use GrantSource::{ExternalStore, Store, UnknownCall};
    for (typed, safe, private, source, keep) in [
        (true, true, true, UnknownCall, true),
        (false, true, true, UnknownCall, false),
        (true, false, true, UnknownCall, false),
        (true, true, false, UnknownCall, false),
        (true, true, true, Store, false),
        (true, true, false, ExternalStore, true),
        (false, true, true, ExternalStore, false),
        (true, false, true, ExternalStore, false),
    ] {
        machine.private_storage.typed_memory = typed;
        machine.private_storage.no_native_write_reach = safe;
        machine.private_storage.unexposed_locals = if private { vec![root] } else { vec![] };
        let mut values = PayloadContracts::from([(root, contract.clone())]);
        filter_private_grants(&types, &machine, &[], &mut values, |_| false, source);
        assert_eq!(
            values.get(&root).unwrap().projected_qualifications.len(),
            usize::from(keep)
        );
    }
}

#[test]
fn inline_plain_owned_subfields_survive_when_sibling_borrows_prevent_whole_owner_retention() {
    use retirement::{GrantSource, filter_private_grants};
    use terminal_psi::{
        ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType,
        StructuralPathQualification, StructuralRecordStorage, TerminalIdentityIndex,
    };

    let (mut machine, mut contract) = forked_history(&[]);
    let root = machine.places[0].place;
    let scalar = crate::fixtures::structural_type(
        StructuralTypeId::new(2).unwrap(),
        TerminalIdentityIndex(2),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let shared_bytes = StructuralTypeDeclaration {
        id: StructuralTypeId::new(3).unwrap(),
        identity: TerminalIdentityIndex(3),
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
        ..scalar.clone()
    };
    let shared_ref = StructuralTypeDeclaration {
        id: StructuralTypeId::new(4).unwrap(),
        identity: TerminalIdentityIndex(4),
        shape: StructuralTypeShape::Reference {
            referent: scalar.id,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar.clone()
    };
    let mixed_record = StructuralTypeDeclaration {
        id: contract.carrier,
        identity: TerminalIdentityIndex(1),
        shape: StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(11),
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(shared_bytes.id),
                    storage: None,
                },
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
                    identity: TerminalIdentityIndex(12),
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(scalar.id),
                    storage: None,
                },
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: semantic_vocabulary::StructuralFieldId::new(3).unwrap(),
                    identity: TerminalIdentityIndex(13),
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(shared_ref.id),
                    storage: None,
                },
            ],
        },
        ..scalar.clone()
    };
    let types = [mixed_record, scalar, shared_bytes, shared_ref];
    let content_dependent = semantic_vocabulary::StructuralDomainId::new(1).unwrap();
    let content_independent = semantic_vocabulary::StructuralDomainId::new(2).unwrap();

    let borrowed_sibling = StructuralPathQualification {
        path: [StructuralPathSegment::Field(TerminalIdentityIndex(11))].into(),
        domain: content_dependent,
    };
    let plain_inline_field = StructuralPathQualification {
        path: [StructuralPathSegment::Field(TerminalIdentityIndex(12))].into(),
        domain: content_dependent,
    };
    let ref_referent_field = StructuralPathQualification {
        path: [
            StructuralPathSegment::Field(TerminalIdentityIndex(13)),
            StructuralPathSegment::Referent,
        ]
        .into(),
        domain: content_dependent,
    };
    let borrowed_sibling_ci = StructuralPathQualification {
        path: [StructuralPathSegment::Field(TerminalIdentityIndex(11))].into(),
        domain: content_independent,
    };
    contract.qualifications = vec![content_dependent, content_independent];
    contract.projected_qualifications = vec![
        borrowed_sibling,
        plain_inline_field.clone(),
        ref_referent_field,
        borrowed_sibling_ci.clone(),
    ];

    use GrantSource::{ExternalStore, Store, UnknownCall};
    for (typed, safe, unexposed_flag, source, expect_plain_subfield, expect_ci) in [
        (true, true, true, UnknownCall, true, true),
        (true, true, false, UnknownCall, false, false),
        (false, true, true, UnknownCall, false, true),
        (true, false, true, UnknownCall, false, true),
        (true, true, true, Store, false, true),
        (true, true, true, ExternalStore, true, true),
        (false, true, true, ExternalStore, false, true),
        (true, false, true, ExternalStore, false, true),
    ] {
        machine.private_storage.typed_memory = typed;
        machine.private_storage.no_native_write_reach = safe;
        machine.private_storage.unexposed_locals = vec![];
        let mut values = PayloadContracts::from([(root, contract.clone())]);
        filter_private_grants(
            &types,
            &machine,
            &[content_independent],
            &mut values,
            |_| unexposed_flag,
            source,
        );
        let retained = values.get(&root).unwrap();
        // Whole-owner content-dependent membership is always retired because
        // the enclosing record carries borrowed siblings.
        let expected_whole = if expect_ci {
            vec![content_independent]
        } else {
            vec![]
        };
        assert_eq!(retained.qualifications, expected_whole);
        let mut expected_projected = Vec::new();
        if expect_plain_subfield {
            expected_projected.push(plain_inline_field.clone());
        }
        if expect_ci {
            expected_projected.push(borrowed_sibling_ci.clone());
        }
        assert_eq!(retained.projected_qualifications, expected_projected);
    }
}

#[test]
fn an_unexposed_local_keeps_the_grant_on_its_pointer_but_not_on_the_referent() {
    use terminal_psi::{StructuralPathQualification, TerminalIdentityIndex};

    let (machine, mut contract) = forked_history(&[]);
    let root = machine.places[0].place;
    let scalar = crate::fixtures::structural_type(
        StructuralTypeId::new(3).unwrap(),
        TerminalIdentityIndex(3),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let reference = StructuralTypeDeclaration {
        id: StructuralTypeId::new(2).unwrap(),
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: scalar.id,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar.clone()
    };
    let array = StructuralTypeDeclaration {
        id: contract.carrier,
        identity: TerminalIdentityIndex(1),
        shape: StructuralTypeShape::FixedArray {
            element: reference.id,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
        ..scalar.clone()
    };
    let types = [array, reference, scalar];
    let grant = semantic_vocabulary::StructuralDomainId::new(1).unwrap();
    let pointer = StructuralPathQualification {
        path: [StructuralPathSegment::FixedIndex(0)].into(),
        domain: grant,
    };
    let referent = StructuralPathQualification {
        path: [
            StructuralPathSegment::FixedIndex(0),
            StructuralPathSegment::Referent,
        ]
        .into(),
        domain: grant,
    };
    contract.projected_qualifications = vec![pointer.clone(), referent];
    let mut values = PayloadContracts::from([(root, contract)]);
    retain_private_grants(&types, &machine, &[grant], &mut values, |_| true);
    assert_eq!(
        values.get(&root).unwrap().projected_qualifications,
        vec![pointer]
    );
    retain_private_grants(&types, &machine, &[grant], &mut values, |_| false);
    assert!(
        values
            .get(&root)
            .unwrap()
            .projected_qualifications
            .is_empty()
    );
}

#[test]
fn retained_payload_snapshot_survives_later_writes_retirement_and_closure() {
    use semantic_vocabulary::{PropositionId, StructuralDomainId};

    let root = PlaceId::new(1).unwrap();
    let path = vec![DescriptorPathSegment::FixedIndex(0)];
    let value = |id| {
        ScalarTerm::value(
            ValueId::new(id).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let domain = |id| StructuralDomainId::new(id).unwrap();
    let mut requirements = vec![
        condition(1),
        Proposition::Atom(PropositionId::new(1).unwrap()),
        Proposition::Conjunction(vec![
            Proposition::Atom(PropositionId::new(1).unwrap()),
            condition(2),
        ]),
    ];
    requirements.sort();
    let shared = Arc::new(
        requirements
            .iter()
            .cloned()
            .map(SharedPremise::new)
            .collect(),
    );
    let original = PayloadMembershipContract {
        carrier: StructuralTypeId::new(1).unwrap(),
        scalar_observations: vec![super::super::PayloadScalarObservation {
            path: path.clone(),
            value: Some(value(1)),
            entry: None,
        }],
        scalar_requirements: requirements,
        qualifications: vec![domain(2), domain(1), domain(2)],
        projected_qualifications: Vec::new(),
    };
    let retained = State {
        values: Arc::new(PayloadContracts::from([(root, original.clone())])),
        scalar_requirements: Arc::clone(&shared),
        shared_requirements: shared,
    };
    enum Change {
        Store,
        UnknownWrite,
        RetireInstance,
        Close,
    }
    for change in [
        Change::Store,
        Change::UnknownWrite,
        Change::RetireInstance,
        Change::Close,
    ] {
        let mut later = retained.clone();
        let mut expected = original.clone();
        match change {
            Change::Store => {
                let contract = later.values_mut().get_mut(&root).unwrap();
                retire(
                    &[],
                    contract,
                    &[StructuralPathSegment::FixedIndex(0)],
                    &path,
                );
                assert_eq!(observe_scalar(contract, &path, &value(2)), None);
                expected.scalar_observations[0].value = Some(value(2));
                expected.qualifications.clear();
            }
            Change::UnknownWrite => {
                clear(later.values_mut());
                expected.scalar_observations.clear();
                expected.qualifications.clear();
            }
            Change::RetireInstance => {
                retire_scalar_instances(&mut later, &[ValueId::new(1).unwrap()]);
                expected.scalar_observations.clear();
                expected.scalar_requirements.clear();
                assert!(later.shared_requirements.is_empty());
                assert_eq!(later.scalar_requirements.len(), 2);
                assert!(later.scalar_requirements.iter().all(|premise| {
                    !premise
                        .as_ref()
                        .any_value_id(|value| value == ValueId::new(1).unwrap())
                }));
            }
            Change::Close => {
                super::super::payload_predicates::close_with_shared_requirements::<Proposition>(
                    &[],
                    &[],
                    later.values_mut().get_mut(&root).unwrap(),
                    &[],
                    None,
                );
                expected.qualifications = vec![domain(1), domain(2)];
            }
        }
        assert!(!Arc::ptr_eq(
            &retained.values.entries[&root],
            &later.values.entries[&root]
        ));
        assert_eq!(retained.contract(root, None).unwrap(), original);
        assert_eq!(later.contract(root, None).unwrap(), expected);
    }
    let mut later = retained.clone();
    retire_scalar_instances(&mut later, &[ValueId::new(2).unwrap()]);
    assert_eq!(later.scalar_requirements.len(), 2);
    assert!(later.scalar_requirements.iter().all(|premise| {
        !premise
            .as_ref()
            .any_value_id(|value| value == ValueId::new(2).unwrap())
    }));
    assert_eq!(later.shared_requirements.len(), 1);
    assert_eq!(later.shared_requirements[0].as_ref(), &condition(1));
}

#[test]
fn membership_filter_preserves_equal_raw_rosters_and_filters_different_ones() {
    for original in [vec![], vec![1], vec![3, 1, 3, 2, 1]] {
        let mut retained = original.clone();
        retain_common_memberships(&mut retained, &original);
        assert_eq!(retained, original);
    }
    for (original, incoming) in [
        (vec![3, 1, 3, 2, 1], vec![2, 3, 2]),
        (vec![3, 1, 3, 2, 1], vec![1, 2, 3]),
        (vec![3, 1], vec![]),
        (vec![], vec![3, 1]),
        (vec![3, 1], vec![2]),
    ] {
        let expected: Vec<_> = original
            .iter()
            .copied()
            .filter(|value| incoming.contains(value))
            .collect();
        let mut retained = original;
        retain_common_memberships(&mut retained, &incoming);
        assert_eq!(retained, expected);
    }
}

#[test]
fn rereads_preserve_common_observation_but_writes_and_instances_retire_it() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let value = |identity| {
        ScalarTerm::value(
            ValueId::new(identity).unwrap(),
            ScalarType::Integer(integer),
        )
    };
    let path = vec![DescriptorPathSegment::FixedIndex(0)];
    let mut contract = PayloadMembershipContract {
        carrier: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        scalar_observations: Vec::new(),
        scalar_requirements: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    assert_eq!(observe_scalar(&mut contract, &path, &value(1)), None);
    let mut other_branch = contract.clone();
    assert_eq!(
        observe_scalar(&mut contract, &path, &value(2)),
        Some(Proposition::Equal(value(2), value(1)))
    );
    assert_eq!(
        observe_scalar(&mut other_branch, &path, &value(3)),
        Some(Proposition::Equal(value(3), value(1)))
    );
    assert_eq!(
        contract.scalar_observations,
        other_branch.scalar_observations
    );
    retire(
        &[],
        &mut contract,
        &[StructuralPathSegment::FixedIndex(0)],
        &path,
    );
    assert_eq!(observe_scalar(&mut contract, &path, &value(4)), None);
    assert_eq!(contract.scalar_observations[0].value, Some(value(4)));
    let root = PlaceId::new(1).unwrap();
    let mut state = State {
        values: Arc::new(PayloadContracts::from([(root, other_branch)])),
        scalar_requirements: Arc::default(),
        shared_requirements: Arc::default(),
    };
    retire_scalar_instances(&mut state, &[ValueId::new(1).unwrap()]);
    assert_eq!(
        observe_scalar(state.values_mut().get_mut(&root).unwrap(), &path, &value(5)),
        None
    );
}

/// The machine stores `value` through a header that borrows one element of
/// `owner`. `index` is `Some` when the element is written as a fixed index
/// and `None` when it is chosen by a runtime index, which is how a slice
/// element arrives. Returns what the analysis knows afterwards about the owner
/// and about the header, as `(path, value identity)` pairs.
fn facts_after_an_element_store(
    length: u64,
    index: Option<u64>,
    invalidation: bool,
) -> [Vec<(Vec<DescriptorPathSegment>, u64)>; 2] {
    use semantic_vocabulary::ObligationId;
    use terminal_psi::{StructuralTypeShape, TerminalIdentityIndex};

    let integer = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let element = crate::fixtures::structural_type(
        StructuralTypeId::new(1).unwrap(),
        TerminalIdentityIndex(1),
        StructuralTypeShape::PrimitiveScalar(integer),
    );
    let array = StructuralTypeDeclaration {
        id: StructuralTypeId::new(2).unwrap(),
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::FixedArray {
            element: element.id,
            length: terminal_psi::ArrayExtent::Literal(length),
        },
        ..element.clone()
    };
    let types = [element.clone(), array.clone()];
    let owner = PlaceId::new(1).unwrap();
    let value = PlaceId::new(2).unwrap();
    let header = PlaceId::new(3).unwrap();
    let [arrival, store, after] = [1, 2, 3].map(position);

    let mut binding = match index {
        Some(index) => DescriptorFlowBinding::new(
            DescriptorLocation {
                root: owner,
                path: vec![DescriptorPathSegment::FixedIndex(index)],
            },
            DescriptorLocation::whole(header),
            StructuralAccess::MutableBorrow,
            StructuralAccess::MutableBorrow,
        ),
        None => {
            let selected = [StructuralPathSegment::RuntimeIndex {
                index: ValueId::new(7).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
            }];
            DescriptorFlowBinding::new(
                DescriptorFlowSource::from_query(
                    owner,
                    descriptor_contents_query(&types, owner, array.id, &selected, None),
                ),
                DescriptorLocation::whole(header),
                StructuralAccess::MutableBorrow,
                StructuralAccess::MutableBorrow,
            )
            .map(|mut binding| {
                binding.captured_storage = Some((
                    DescriptorLocation::whole(owner),
                    Projection::new(&selected).at(arrival),
                ));
                binding
            })
        }
    }
    .unwrap();
    binding.source_access = StructuralAccess::MutableBorrow;
    let edge = |target, parameters, bindings| DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        edge: None,
        effects: Vec::new(),
        definitions: Vec::new(),
        target,
        parameters,
        bindings,
    };
    let mut stored = DescriptorFlowStep {
        successors: vec![edge(after, Vec::new(), Vec::new())],
        ..Default::default()
    };
    stored.copy_value(
        DescriptorLocation::whole(value),
        DescriptorLocation::whole(header),
    );
    let (mut machine, _) = forked_history(&[]);
    machine.places = vec![
        DescriptorPlace::parameter(owner, 0, StructuralAccess::MutableBorrow, array.id),
        DescriptorPlace::parameter(value, 1, StructuralAccess::Owned, element.id),
        DescriptorPlace::arrival(header, StructuralAccess::MutableBorrow),
    ];
    machine.place_types =
        FlatIdMap::from([(owner, array.id), (value, element.id), (header, element.id)]);
    machine.payload_entry_predicates = None;
    machine.payload_scalar_postconditions.clear();
    machine.entry = arrival;
    machine.normal_exits = vec![after];
    machine.flow = FlatIdMap::from([
        (
            arrival,
            DescriptorFlowStep {
                successors: vec![edge(
                    store,
                    vec![DescriptorLocation::whole(header)],
                    vec![binding],
                )],
                ..Default::default()
            },
        ),
        (store, stored),
        (after, DescriptorFlowStep::default()),
    ])
    .into();
    if invalidation {
        // The reader records every structural store as a write to its
        // destination, here the header.
        machine.payload_invalidations.insert(
            store,
            vec![descriptor_contents_query(
                &types,
                header,
                element.id,
                &[],
                None,
            )],
        );
    }

    let observed = |path: Vec<DescriptorPathSegment>, identity| PayloadScalarObservation {
        path,
        value: Some(ScalarTerm::value(ValueId::new(identity).unwrap(), integer)),
        entry: None,
    };
    let contract = |carrier, scalar_observations| PayloadMembershipContract {
        carrier,
        scalar_requirements: Vec::new(),
        scalar_observations,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    // Every element of the owner starts out known to hold value 1. The
    // stored value is known to hold value 2. The header declares nothing.
    let source = |place| {
        Some(if place == owner {
            contract(
                array.id,
                (0..length)
                    .map(|member| observed(vec![DescriptorPathSegment::FixedIndex(member)], 1))
                    .collect(),
            )
        } else if place == value {
            contract(element.id, vec![observed(Vec::new(), 2)])
        } else {
            contract(element.id, Vec::new())
        })
    };
    let graph = [machine];
    [owner, header].map(|root| {
        let contract =
            current_payload_contract(&types, &[], &graph, graph[0].id, after, root, &source)
                .unwrap();
        let mut facts = contract
            .scalar_observations
            .into_iter()
            .map(|observation| {
                let known = observation.value.as_ref().and_then(|term| {
                    (1..=2).find(|identity| {
                        *term == ScalarTerm::value(ValueId::new(*identity).unwrap(), integer)
                    })
                });
                (
                    observation.path.clone(),
                    known.unwrap_or_else(|| panic!("{observation:?}")),
                )
            })
            .collect::<Vec<_>>();
        facts.sort();
        facts
    })
}

/// `slice[index] = value` may have written any element of the array behind
/// the slice. The analysis must forget what it knew about each of them and
/// must not credit any of them with the stored value's facts. Only the
/// borrowed element itself, and a destination that is certain, hold the
/// stored value afterwards.
#[test]
fn a_store_through_one_unknown_element_credits_no_element_with_the_stored_value() {
    let member = |index| vec![DescriptorPathSegment::FixedIndex(index)];
    let stored = vec![(Vec::new(), 2)];
    for invalidation in [true, false] {
        // One of two elements, chosen at run time.
        assert_eq!(
            facts_after_an_element_store(2, None, invalidation),
            [Vec::new(), stored.clone()],
            "invalidation={invalidation}"
        );
        // A one-element array leaves the store nowhere else to land.
        assert_eq!(
            facts_after_an_element_store(1, None, invalidation),
            [vec![(member(0), 2)], stored.clone()],
            "invalidation={invalidation}"
        );
        // A fixed index names its element, and the other keeps its fact.
        assert_eq!(
            facts_after_an_element_store(2, Some(0), invalidation),
            [vec![(member(0), 2), (member(1), 1)], stored.clone()],
            "invalidation={invalidation}"
        );
    }
}

#[test]
fn immutable_shared_borrow_preserves_private_grants_across_unknown_direct_call() {
    use semantic_vocabulary::{AtomicCellType, OperationId, StructuralDomainId};
    use terminal_psi::TerminalIdentityIndex;

    let scalar_ty = |id: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..crate::fixtures::structural_type(
            StructuralTypeId::new(u64::from(id)).unwrap(),
            TerminalIdentityIndex(id),
            shape,
        )
    };
    let plain = scalar_ty(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let atomic = scalar_ty(2, StructuralTypeShape::AtomicCell(AtomicCellType::Boolean));
    let opaque = scalar_ty(3, StructuralTypeShape::Opaque);
    let mut_ref = scalar_ty(
        4,
        StructuralTypeShape::Reference {
            referent: plain.id,
            access: StructuralAccess::MutableBorrow,
        },
    );
    let types = [
        plain.clone(),
        atomic.clone(),
        opaque.clone(),
        mut_ref.clone(),
    ];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let call_pos = (block, 0);
    let after_pos = (block, 1);
    let shared_local = PlaceId::new(1).unwrap();
    let mut_local = PlaceId::new(2).unwrap();
    let ref_parameter = PlaceId::new(3).unwrap();
    let callee_p0 = PlaceId::new(1).unwrap();
    let callee_p1 = PlaceId::new(2).unwrap();
    let callee_p2 = PlaceId::new(3).unwrap();
    let operation_id = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());

    let run = |shared_ty: StructuralTypeId,
               callee_typed: bool,
               callee_safe: bool,
               has_native_addr: bool| {
        let (mut caller, _) = forked_history(&[]);
        caller.id = caller_id;
        caller.entry = call_pos;
        caller.normal_exits = vec![after_pos];
        caller.payload_entry_predicates = None;
        caller.payload_scalar_postconditions.clear();
        caller.private_storage.typed_memory = true;
        caller.private_storage.no_native_write_reach = true;
        caller.places = vec![
            DescriptorPlace::parameter(shared_local, 0, StructuralAccess::Owned, shared_ty),
            DescriptorPlace::parameter(mut_local, 1, StructuralAccess::Owned, plain.id),
            DescriptorPlace::parameter(ref_parameter, 2, StructuralAccess::Owned, mut_ref.id),
        ];
        caller.place_types = FlatIdMap::from([
            (shared_local, shared_ty),
            (mut_local, plain.id),
            (ref_parameter, mut_ref.id),
        ]);
        let call = DescriptorInvocation {
            native_address_arguments: if has_native_addr {
                vec![NativeAddressActual {
                    opaque: true,
                    parameter: ValueId::new(1).unwrap(),
                    exact: false,
                    sources: Vec::new(),
                    parameters: Vec::new(),
                }]
            } else {
                Vec::new()
            },
            scalar_arguments: Vec::new(),
            owner: operation_id,
            target: DescriptorInvocationTarget::Machine(callee_id),
            arguments: vec![
                Some(DescriptorLocation::whole(shared_local)),
                Some(DescriptorLocation::whole(mut_local)),
                Some(DescriptorLocation::whole(ref_parameter)),
            ],
            argument_contents: vec![None, None, None],
            result: None,
        };
        caller.calls.insert(call_pos, Some(vec![call]));
        caller.flow = FlatIdMap::from([
            (
                call_pos,
                DescriptorFlowStep {
                    successors: vec![DescriptorFlowEdge {
                        borrowed_header_ends: Arc::from([]),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: after_pos,
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    }],
                    ..Default::default()
                },
            ),
            (after_pos, DescriptorFlowStep::default()),
        ])
        .into();

        // Callee takes a mutable-reference parameter and invokes an opaque provider,
        // so `storage_writes` returns `None` and payload history uses `direct_call_exposed_roots`.
        let (mut callee, _) = forked_history(&[]);
        callee.id = callee_id;
        callee.entry = call_pos;
        callee.normal_exits = vec![call_pos];
        callee.payload_entry_predicates = None;
        callee.payload_scalar_postconditions.clear();
        callee.private_storage.typed_memory = callee_typed;
        callee.private_storage.no_native_write_reach = callee_safe;
        callee.places = vec![
            DescriptorPlace::parameter(callee_p0, 0, StructuralAccess::SharedBorrow, shared_ty),
            DescriptorPlace::parameter(callee_p1, 1, StructuralAccess::MutableBorrow, plain.id),
            DescriptorPlace::parameter(callee_p2, 2, StructuralAccess::MutableBorrow, mut_ref.id),
        ];
        callee.place_types = FlatIdMap::from([
            (callee_p0, shared_ty),
            (callee_p1, plain.id),
            (callee_p2, mut_ref.id),
        ]);
        callee.calls.insert(
            call_pos,
            Some(vec![DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: operation_id,
                target: DescriptorInvocationTarget::Provider {
                    results: Vec::new(),
                    effects: Vec::new(),
                    invalidates_contents: true,
                    write_effect: ProviderWriteEffect::Opaque,
                },
                arguments: Vec::new(),
                argument_contents: Vec::new(),
                result: None,
            }]),
        );
        callee.flow = FlatIdMap::from([(call_pos, DescriptorFlowStep::default())]).into();

        let graph = [caller, callee];
        let source = |place: PlaceId| {
            let carrier = if place == shared_local {
                shared_ty
            } else {
                plain.id
            };
            Some(PayloadMembershipContract {
                carrier,
                scalar_requirements: Vec::new(),
                scalar_observations: Vec::new(),
                qualifications: vec![grant],
                projected_qualifications: Vec::new(),
            })
        };
        let shared_after = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            shared_local,
            &source,
        )
        .unwrap();
        let mut_after = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            mut_local,
            &source,
        )
        .unwrap();
        (
            shared_after.qualifications == vec![grant],
            mut_after.qualifications == vec![grant],
        )
    };

    // Positive: immutable SharedBorrow preserves grant; MutableBorrow still retires.
    assert_eq!(run(plain.id, true, true, false), (true, false));
    // Negative twins: interior mutability (AtomicCell), Opaque, untyped callee,
    // native write reach, or native-address scalar arguments all fail closed.
    assert_eq!(run(atomic.id, true, true, false), (false, false));
    assert_eq!(run(opaque.id, true, true, false), (false, false));
    assert_eq!(run(plain.id, false, true, false), (false, false));
    assert_eq!(run(plain.id, true, false, false), (false, false));
    assert_eq!(run(plain.id, true, true, true), (false, false));
}

#[test]
fn callee_parameter_write_ceiling_accounts_for_shared_mutation_and_typed_memory() {
    use semantic_vocabulary::{AtomicCellType, OperationId, StructuralDomainId};
    use terminal_psi::TerminalIdentityIndex;

    let scalar_ty = |id: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..crate::fixtures::structural_type(
            StructuralTypeId::new(u64::from(id)).unwrap(),
            TerminalIdentityIndex(id),
            shape,
        )
    };
    let plain = scalar_ty(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let atomic = scalar_ty(2, StructuralTypeShape::AtomicCell(AtomicCellType::Boolean));
    let opaque = scalar_ty(3, StructuralTypeShape::Opaque);
    let types = [plain.clone(), atomic.clone(), opaque.clone()];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let call_pos = (block, 0);
    let after_pos = (block, 1);
    let shared_local = PlaceId::new(1).unwrap();
    let mut_local = PlaceId::new(2).unwrap();
    let callee_p0 = PlaceId::new(1).unwrap();
    let callee_p1 = PlaceId::new(2).unwrap();
    let operation_id = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());

    let run = |shared_ty: StructuralTypeId, callee_typed: bool, callee_safe: bool| {
        let (mut caller, _) = forked_history(&[]);
        caller.id = caller_id;
        caller.entry = call_pos;
        caller.normal_exits = vec![after_pos];
        caller.payload_entry_predicates = None;
        caller.payload_scalar_postconditions.clear();
        caller.private_storage.typed_memory = true;
        caller.private_storage.no_native_write_reach = true;
        caller.places = vec![
            DescriptorPlace::parameter(shared_local, 0, StructuralAccess::Owned, shared_ty),
            DescriptorPlace::parameter(mut_local, 1, StructuralAccess::Owned, plain.id),
        ];
        caller.place_types = FlatIdMap::from([(shared_local, shared_ty), (mut_local, plain.id)]);
        caller.calls.insert(
            call_pos,
            Some(vec![DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: operation_id,
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![
                    Some(DescriptorLocation::whole(shared_local)),
                    Some(DescriptorLocation::whole(mut_local)),
                ],
                argument_contents: vec![None, None],
                result: None,
            }]),
        );
        caller.flow = FlatIdMap::from([
            (
                call_pos,
                DescriptorFlowStep {
                    successors: vec![DescriptorFlowEdge {
                        borrowed_header_ends: Arc::from([]),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: after_pos,
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    }],
                    ..Default::default()
                },
            ),
            (after_pos, DescriptorFlowStep::default()),
        ])
        .into();

        // Callee has only plain-owned writable params and an opaque provider call,
        // exercising `append_callee_parameter_write_ceiling`.
        let (mut callee, _) = forked_history(&[]);
        callee.id = callee_id;
        callee.entry = call_pos;
        callee.normal_exits = vec![call_pos];
        callee.payload_entry_predicates = None;
        callee.payload_scalar_postconditions.clear();
        callee.private_storage.typed_memory = callee_typed;
        callee.private_storage.no_native_write_reach = callee_safe;
        callee.places = vec![
            DescriptorPlace::parameter(callee_p0, 0, StructuralAccess::SharedBorrow, shared_ty),
            DescriptorPlace::parameter(callee_p1, 1, StructuralAccess::MutableBorrow, plain.id),
        ];
        callee.place_types = FlatIdMap::from([(callee_p0, shared_ty), (callee_p1, plain.id)]);
        callee.calls.insert(
            call_pos,
            Some(vec![DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: operation_id,
                target: DescriptorInvocationTarget::Provider {
                    results: Vec::new(),
                    effects: Vec::new(),
                    invalidates_contents: true,
                    write_effect: ProviderWriteEffect::Opaque,
                },
                arguments: Vec::new(),
                argument_contents: Vec::new(),
                result: None,
            }]),
        );
        callee.flow = FlatIdMap::from([(call_pos, DescriptorFlowStep::default())]).into();

        let graph = [caller, callee];
        let mut analysis = DescriptorAnalysis::new(&types, &graph);
        let writes = analysis.storage_writes(caller_id, call_pos).unwrap();
        let source = |place: PlaceId| {
            let carrier = if place == shared_local {
                shared_ty
            } else {
                plain.id
            };
            Some(PayloadMembershipContract {
                carrier,
                scalar_requirements: Vec::new(),
                scalar_observations: Vec::new(),
                qualifications: vec![grant],
                projected_qualifications: Vec::new(),
            })
        };
        let shared_after = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            shared_local,
            &source,
        )
        .unwrap();
        let mut_after = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            mut_local,
            &source,
        )
        .unwrap();
        (
            writes.map(|rows| rows.into_iter().map(|loc| loc.root).collect::<Vec<_>>()),
            shared_after.qualifications == vec![grant],
            mut_after.qualifications == vec![grant],
        )
    };

    // Immutable shared borrow is excluded from parameter write ceiling; mutable param is included.
    assert_eq!(
        run(plain.id, true, true),
        (Some(vec![mut_local]), true, false)
    );
    // Inline interior mutability (AtomicCell) must be included in the parameter write ceiling.
    assert_eq!(
        run(atomic.id, true, true),
        (Some(vec![shared_local, mut_local]), false, false)
    );
    // Unbounded shared mutation (Opaque), untyped callee, and native write reach fail closed.
    assert_eq!(run(opaque.id, true, true), (None, false, false));
    assert_eq!(run(plain.id, false, true), (None, false, false));
    assert_eq!(run(plain.id, true, false), (None, false, false));
}

#[test]
fn callee_parameter_write_ceiling_resolves_view_and_byte_sequence_parameters() {
    use semantic_vocabulary::{OperationId, StructuralDomainId};
    use terminal_psi::{ByteSequenceCarrier, TerminalIdentityIndex};

    let make_ty = |id: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
        id: StructuralTypeId::new(u64::from(id)).unwrap(),
        identity: TerminalIdentityIndex(id),
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let plain = make_ty(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let mut_bytes = make_ty(
        2,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    );
    let shared_bytes = make_ty(
        3,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
    );
    let plain_elem_view = make_ty(
        4,
        StructuralTypeShape::ElementView {
            element: plain.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let nested_view_elem = make_ty(
        5,
        StructuralTypeShape::ElementView {
            element: plain_elem_view.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let buffer_array = make_ty(
        6,
        StructuralTypeShape::FixedArray {
            element: plain.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let types = [
        plain.clone(),
        mut_bytes.clone(),
        shared_bytes.clone(),
        plain_elem_view.clone(),
        nested_view_elem.clone(),
        buffer_array.clone(),
    ];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let init_pos = (block, 0);
    let call_pos = (block, 1);
    let after_pos = (block, 2);
    let shared_local = PlaceId::new(1).unwrap();
    let buffer_local = PlaceId::new(2).unwrap();
    let view_local = PlaceId::new(3).unwrap();
    let callee_p0 = PlaceId::new(1).unwrap();
    let callee_p1 = PlaceId::new(2).unwrap();
    let op = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());

    let run =
        |view_ty: StructuralTypeId, param_access: StructuralAccess, bind_view_origin: bool| {
            let (mut caller, _) = forked_history(&[]);
            caller.id = caller_id;
            caller.entry = init_pos;
            caller.normal_exits = vec![after_pos];
            caller.payload_entry_predicates = None;
            caller.payload_scalar_postconditions.clear();
            caller.private_storage.typed_memory = true;
            caller.private_storage.no_native_write_reach = true;
            caller.places = vec![
                DescriptorPlace {
                    producer: None,
                    place: shared_local,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        access: StructuralAccess::MutableBorrow,
                        structural_type: plain.id,
                    },
                },
                DescriptorPlace {
                    producer: None,
                    place: buffer_local,
                    definition: DescriptorDefinition::Parameter {
                        position: 1,
                        access: StructuralAccess::Owned,
                        structural_type: buffer_array.id,
                    },
                },
                DescriptorPlace {
                    producer: None,
                    place: view_local,
                    definition: DescriptorDefinition::Local,
                },
            ];
            caller.place_types = FlatIdMap::from([
                (shared_local, plain.id),
                (buffer_local, buffer_array.id),
                (view_local, view_ty),
            ]);
            caller.calls.insert(
                call_pos,
                Some(vec![DescriptorInvocation {
                    native_address_arguments: Vec::new(),
                    scalar_arguments: Vec::new(),
                    owner: op,
                    target: DescriptorInvocationTarget::Machine(callee_id),
                    arguments: vec![
                        Some(DescriptorLocation::whole(shared_local)),
                        Some(DescriptorLocation::whole(view_local)),
                    ],
                    argument_contents: vec![None, None],
                    result: None,
                }]),
            );
            let derivations = if bind_view_origin {
                vec![(
                    DescriptorLocation::whole(buffer_local),
                    DescriptorLocation::whole(view_local),
                )]
            } else {
                Vec::new()
            };
            caller.flow = FlatIdMap::from([
                (
                    init_pos,
                    DescriptorFlowStep {
                        definitions: vec![DescriptorLocation::whole(view_local)],
                        derivations: derivations.clone(),
                        authority_derivations: derivations,
                        successors: vec![DescriptorFlowEdge {
                            borrowed_header_ends: Arc::from([]),
                            edge: None,
                            effects: Vec::new(),
                            definitions: Vec::new(),
                            target: call_pos,
                            parameters: Vec::new(),
                            bindings: Vec::new(),
                        }],
                        ..Default::default()
                    },
                ),
                (
                    call_pos,
                    DescriptorFlowStep {
                        successors: vec![DescriptorFlowEdge {
                            borrowed_header_ends: Arc::from([]),
                            edge: None,
                            effects: Vec::new(),
                            definitions: Vec::new(),
                            target: after_pos,
                            parameters: Vec::new(),
                            bindings: Vec::new(),
                        }],
                        ..Default::default()
                    },
                ),
                (after_pos, DescriptorFlowStep::default()),
            ])
            .into();

            let (mut callee, _) = forked_history(&[]);
            callee.id = callee_id;
            callee.entry = init_pos;
            callee.normal_exits = vec![init_pos];
            callee.payload_entry_predicates = None;
            callee.payload_scalar_postconditions.clear();
            callee.private_storage.typed_memory = true;
            callee.private_storage.no_native_write_reach = true;
            callee.places = vec![
                DescriptorPlace {
                    producer: None,
                    place: callee_p0,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        access: StructuralAccess::SharedBorrow,
                        structural_type: plain.id,
                    },
                },
                DescriptorPlace {
                    producer: None,
                    place: callee_p1,
                    definition: DescriptorDefinition::Parameter {
                        position: 1,
                        access: param_access,
                        structural_type: view_ty,
                    },
                },
            ];
            callee.place_types = FlatIdMap::from([(callee_p0, plain.id), (callee_p1, view_ty)]);
            callee.calls.insert(
                init_pos,
                Some(vec![DescriptorInvocation {
                    native_address_arguments: Vec::new(),
                    scalar_arguments: Vec::new(),
                    owner: op,
                    target: DescriptorInvocationTarget::Provider {
                        results: Vec::new(),
                        effects: Vec::new(),
                        invalidates_contents: true,
                        write_effect: ProviderWriteEffect::Opaque,
                    },
                    arguments: Vec::new(),
                    argument_contents: Vec::new(),
                    result: None,
                }]),
            );
            callee.flow = FlatIdMap::from([(init_pos, DescriptorFlowStep::default())]).into();

            let graph = [caller, callee];
            let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
            let writes = analysis.storage_writes(caller_id, call_pos).unwrap();
            let source = |place: PlaceId| {
                let carrier = if place == view_local {
                    view_ty
                } else if place == buffer_local {
                    buffer_array.id
                } else {
                    plain.id
                };
                Some(PayloadMembershipContract {
                    carrier,
                    scalar_requirements: Vec::new(),
                    scalar_observations: Vec::new(),
                    qualifications: vec![grant],
                    projected_qualifications: Vec::new(),
                })
            };
            let shared_after = current_payload_contract(
                &types,
                &[],
                &graph,
                caller_id,
                after_pos,
                shared_local,
                &source,
            )
            .unwrap();
            let buffer_after = current_payload_contract(
                &types,
                &[],
                &graph,
                caller_id,
                after_pos,
                buffer_local,
                &source,
            )
            .unwrap();
            let write_roots = writes.map(|rows| {
                let mut roots = rows.into_iter().map(|loc| loc.root).collect::<Vec<_>>();
                roots.sort_unstable();
                roots.dedup();
                roots
            });
            (
                write_roots,
                shared_after.qualifications == vec![grant],
                buffer_after.qualifications == vec![grant],
            )
        };

    // Mutable borrowed byte slice resolves to its backing buffer and view slot, sparing unrelated shared borrows.
    assert_eq!(
        run(mut_bytes.id, StructuralAccess::MutableBorrow, true),
        (Some(vec![buffer_local, view_local]), true, false)
    );
    // Mutable ElementView with plain-owned element resolves to its backing buffer and view slot.
    assert_eq!(
        run(plain_elem_view.id, StructuralAccess::MutableBorrow, true),
        (Some(vec![buffer_local, view_local]), true, false)
    );
    // Owned read-only byte slice adds no write targets, preserving both shared and buffer grants.
    assert_eq!(
        run(shared_bytes.id, StructuralAccess::Owned, true),
        (Some(Vec::new()), true, true)
    );
    // Negative twin: ElementView over a non-plain-owned element (nested view) fails closed.
    assert_eq!(
        run(nested_view_elem.id, StructuralAccess::MutableBorrow, true),
        (None, false, false)
    );
    // Negative twin: unresolved view origin fails closed, retiring exposed `shared_local`
    // while leaving unexposed `buffer_local` intact.
    assert_eq!(
        run(mut_bytes.id, StructuralAccess::MutableBorrow, false),
        (None, false, true)
    );
}

#[test]
fn resident_extent_view_write_targets_preserve_caller_write_frame_and_fail_closed() {
    use crate::descriptors::dataflow::StorageWriteTarget;
    use semantic_vocabulary::{OperationId, StructuralDomainId};
    use terminal_psi::{ByteSequenceCarrier, TerminalIdentityIndex};

    let make_ty = |id: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
        id: StructuralTypeId::new(u64::from(id)).unwrap(),
        identity: TerminalIdentityIndex(id),
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let plain = make_ty(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let mut_bytes = make_ty(
        2,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    );
    let plain_elem_view = make_ty(
        3,
        StructuralTypeShape::ElementView {
            element: plain.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let buffer_array = make_ty(
        4,
        StructuralTypeShape::FixedArray {
            element: plain.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let types = [
        plain.clone(),
        mut_bytes.clone(),
        plain_elem_view.clone(),
        buffer_array.clone(),
    ];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let init_pos = (block, 0);
    let call_pos = (block, 1);
    let after_pos = (block, 2);
    let shared_local = PlaceId::new(1).unwrap();
    let buffer_local = PlaceId::new(2).unwrap();
    let view_local = PlaceId::new(3).unwrap();
    let callee_p0 = PlaceId::new(1).unwrap();
    let callee_p1 = PlaceId::new(2).unwrap();
    let op_id = OperationId::new(1).unwrap();
    let op = DescriptorInvocationOwner::Operation(op_id);

    #[derive(Clone, Copy)]
    enum ViewOriginMode {
        ResidentAccessFormation,
        NonResidentAccessFormation,
        LocalBufferArray,
        Unresolved,
    }

    let run = |view_ty: StructuralTypeId, mode: ViewOriginMode| {
        let (mut caller, _) = forked_history(&[]);
        caller.id = caller_id;
        caller.entry = init_pos;
        caller.normal_exits = vec![after_pos];
        caller.payload_entry_predicates = None;
        caller.payload_scalar_postconditions.clear();
        caller.private_storage.typed_memory = true;
        caller.private_storage.no_native_write_reach = true;
        caller.places = vec![
            DescriptorPlace {
                producer: None,
                place: shared_local,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    access: StructuralAccess::MutableBorrow,
                    structural_type: plain.id,
                },
            },
            DescriptorPlace {
                producer: None,
                place: buffer_local,
                definition: DescriptorDefinition::Parameter {
                    position: 1,
                    access: StructuralAccess::MutableBorrow,
                    structural_type: buffer_array.id,
                },
            },
            DescriptorPlace {
                producer: None,
                place: view_local,
                definition: DescriptorDefinition::Local,
            },
        ];
        caller.place_types = FlatIdMap::from([
            (shared_local, plain.id),
            (buffer_local, buffer_array.id),
            (view_local, view_ty),
        ]);
        let mut derivations = Vec::new();
        match mode {
            ViewOriginMode::ResidentAccessFormation => {
                caller.originations.push(
                    init_pos,
                    (
                        DescriptorLocation::whole(view_local),
                        DescriptorCallOrigin::AccessFormation {
                            machine: caller_id,
                            operation: op_id,
                            place: view_local,
                            carrier: plain.id,
                            projection: Projection::new(&[]).into_resident_extent_view(),
                        },
                    ),
                );
            }
            ViewOriginMode::NonResidentAccessFormation => {
                caller.originations.push(
                    init_pos,
                    (
                        DescriptorLocation::whole(view_local),
                        DescriptorCallOrigin::AccessFormation {
                            machine: caller_id,
                            operation: op_id,
                            place: view_local,
                            carrier: plain.id,
                            projection: Projection::new(&[]),
                        },
                    ),
                );
            }
            ViewOriginMode::LocalBufferArray => {
                derivations.push((
                    DescriptorLocation::whole(buffer_local),
                    DescriptorLocation::whole(view_local),
                ));
            }
            ViewOriginMode::Unresolved => {}
        }
        caller.calls.insert(
            call_pos,
            Some(vec![DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: op,
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![
                    Some(DescriptorLocation::whole(shared_local)),
                    Some(DescriptorLocation::whole(view_local)),
                ],
                argument_contents: vec![None, None],
                result: None,
            }]),
        );
        caller.flow = FlatIdMap::from([
            (
                init_pos,
                DescriptorFlowStep {
                    definitions: vec![DescriptorLocation::whole(view_local)],
                    derivations: derivations.clone(),
                    authority_derivations: derivations,
                    successors: vec![DescriptorFlowEdge {
                        borrowed_header_ends: Arc::from([]),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: call_pos,
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    }],
                    ..Default::default()
                },
            ),
            (
                call_pos,
                DescriptorFlowStep {
                    successors: vec![DescriptorFlowEdge {
                        borrowed_header_ends: Arc::from([]),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: after_pos,
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    }],
                    ..Default::default()
                },
            ),
            (after_pos, DescriptorFlowStep::default()),
        ])
        .into();

        // Recursive helper: self-call falls back to `append_callee_parameter_write_ceiling`,
        // publishing `p1.AnyElement` in its internal write frame so the caller resolves the
        // view through `append_element_view_write_targets` / `append_byte_sequence_write_targets`.
        let (mut callee, _) = forked_history(&[]);
        callee.id = callee_id;
        callee.entry = init_pos;
        callee.normal_exits = vec![init_pos];
        callee.payload_entry_predicates = None;
        callee.payload_scalar_postconditions.clear();
        callee.private_storage.typed_memory = true;
        callee.private_storage.no_native_write_reach = true;
        callee.places = vec![
            DescriptorPlace {
                producer: None,
                place: callee_p0,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    access: StructuralAccess::SharedBorrow,
                    structural_type: plain.id,
                },
            },
            DescriptorPlace {
                producer: None,
                place: callee_p1,
                definition: DescriptorDefinition::Parameter {
                    position: 1,
                    access: StructuralAccess::Owned,
                    structural_type: view_ty,
                },
            },
        ];
        callee.place_types = FlatIdMap::from([(callee_p0, plain.id), (callee_p1, view_ty)]);
        callee.calls.insert(
            init_pos,
            Some(vec![DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: op,
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![
                    Some(DescriptorLocation::whole(callee_p0)),
                    Some(DescriptorLocation::whole(callee_p1)),
                ],
                argument_contents: vec![None, None],
                result: None,
            }]),
        );
        callee.flow = FlatIdMap::from([(init_pos, DescriptorFlowStep::default())]).into();

        let graph = [caller, callee];
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
        let frame_roots = analysis.write_frame(caller_id).unwrap().map(|rows| {
            rows.into_iter()
                .filter_map(|target| match target {
                    StorageWriteTarget::Storage(location) => Some(location.root),
                    _ => None,
                })
                .collect::<Vec<_>>()
        });
        let call_write_roots = analysis
            .storage_writes(caller_id, call_pos)
            .unwrap()
            .map(|rows| {
                let mut roots = rows.into_iter().map(|loc| loc.root).collect::<Vec<_>>();
                roots.sort_unstable();
                roots.dedup();
                roots
            });
        let source = |place: PlaceId| {
            let carrier = if place == view_local {
                view_ty
            } else if place == buffer_local {
                buffer_array.id
            } else {
                plain.id
            };
            Some(PayloadMembershipContract {
                carrier,
                scalar_requirements: Vec::new(),
                scalar_observations: Vec::new(),
                qualifications: vec![grant],
                projected_qualifications: Vec::new(),
            })
        };
        let shared_preserved = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            shared_local,
            &source,
        )
        .unwrap()
        .qualifications
            == vec![grant];
        let buffer_preserved = current_payload_contract(
            &types,
            &[],
            &graph,
            caller_id,
            after_pos,
            buffer_local,
            &source,
        )
        .unwrap()
        .qualifications
            == vec![grant];
        (
            frame_roots,
            call_write_roots,
            shared_preserved,
            buffer_preserved,
        )
    };

    // Positive twin 1: resident-extent ElementView writes external memory only, preserving
    // an empty caller write frame and all unrelated Omega storage grants.
    assert_eq!(
        run(plain_elem_view.id, ViewOriginMode::ResidentAccessFormation),
        (Some(Vec::new()), Some(Vec::new()), true, true)
    );
    // Positive twin 2: resident-extent ByteSequence formed via AccessFormation resolves cleanly.
    assert_eq!(
        run(mut_bytes.id, ViewOriginMode::ResidentAccessFormation),
        (Some(Vec::new()), Some(Vec::new()), true, true)
    );
    // Negative twin 1: ElementView backed by ordinary Omega array storage must record the write
    // and invalidate `buffer_local` while sparing unrelated `shared_local`.
    assert_eq!(
        run(plain_elem_view.id, ViewOriginMode::LocalBufferArray),
        (
            Some(vec![buffer_local]),
            Some(vec![buffer_local]),
            true,
            false
        )
    );
    assert_eq!(
        run(mut_bytes.id, ViewOriginMode::LocalBufferArray),
        (
            Some(vec![buffer_local]),
            Some(vec![buffer_local]),
            true,
            false
        )
    );
    // Negative twin 2: non-resident AccessFormation on ElementView or ByteSequence fails closed.
    assert_eq!(
        run(
            plain_elem_view.id,
            ViewOriginMode::NonResidentAccessFormation
        ),
        (None, None, false, false)
    );
    assert_eq!(
        run(mut_bytes.id, ViewOriginMode::NonResidentAccessFormation),
        (None, None, false, false)
    );
    // Negative twin 3: unresolved view origin fails closed.
    assert_eq!(
        run(plain_elem_view.id, ViewOriginMode::Unresolved),
        (None, None, false, false)
    );
}
