// Unit tests for `ResultCases` capture/join/install, indexed case subjects, private-tag preservation, and zeroed array case survival.

use super::*;
use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
use semantic_vocabulary::{BlockId, OperationId};
use terminal_psi::{StructuralCaseDeclaration, TerminalIdentityIndex};

fn position(index: u32) -> DescriptorPosition {
    (BlockId::new(1).unwrap(), index)
}
fn place(index: u64) -> DescriptorLocation {
    DescriptorLocation::whole(PlaceId::new(index).unwrap())
}
fn machine(id: u64, root: u64, successors: &[Vec<u32>]) -> DescriptorMachine {
    DescriptorMachine {
        id: MachineId::new(id).unwrap(),
        returns: None,
        places: vec![DescriptorPlace {
            producer: None,
            place: place(root).root,
            definition: DescriptorDefinition::Local,
        }],
        place_types: crate::descriptors::descriptor_results::FlatIdMap::from([(
            place(root).root,
            StructuralTypeId::new(1).unwrap(),
        )]),
        entry: position(0),
        flow: successors
            .iter()
            .enumerate()
            .map(|(index, targets)| {
                (
                    position(index as u32),
                    DescriptorFlowStep {
                        successors: targets
                            .iter()
                            .map(|target| DescriptorFlowEdge {
                                borrowed_header_ends: std::sync::Arc::from([]),
                                effects: Vec::new(),
                                edge: None,
                                definitions: Vec::new(),
                                target: position(*target),
                                parameters: vec![],
                                bindings: vec![],
                            })
                            .collect(),
                        ..Default::default()
                    },
                )
            })
            .collect(),
        case_constructors: Default::default(),
        zeroed_case_roots: Default::default(),
        case_successors: Default::default(),
        originations: Default::default(),
        projections: Default::default(),
        contents_queries: Default::default(),
        contents_transfers: Default::default(),
        payload_producers: Default::default(),
        payload_entry_predicates: None,
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: Default::default(),
        payload_scalar_postconditions: Default::default(),
        payload_scalar_parameters: crate::descriptors::descriptor_results::FlatIdMap::new(),
        scalar_payload_reads: Default::default(),
        payload_edge_predicates: Default::default(),
        payload_scalar_bindings: Default::default(),
        scalar_payload_writes: Default::default(),
        payload_invalidations: Default::default(),
        private_storage: Default::default(),
        unresolved_contents_writes: Default::default(),
        indexed_call_storage: Default::default(),
        storage_derivations: Default::default(),
        calls: Default::default(),
        normal_exits: vec![position((successors.len() - 1) as u32)],
    }
}

#[test]
fn indexed_case_subjects_validate_types_without_granting_cell_facts() {
    use crate::descriptor_lifetimes::{DescriptorContentsQuery, DescriptorContentsStep};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};

    let selected = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: vec![],
        id: selected,
        identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: (1..=2)
                .map(|id| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(id).unwrap(),
                    identity: TerminalIdentityIndex(id as u32),
                    fields: vec![],
                })
                .collect(),
        },
    };
    let mut collection = declaration.clone();
    collection.id = array;
    collection.identity = TerminalIdentityIndex(2);
    collection.shape = StructuralTypeShape::FixedArray {
        element: selected,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let types = vec![declaration, collection];
    let mut body = machine(1, 1, &[vec![1], vec![]]);
    body.place_types.insert(place(1).root, array);
    let predicate = DescriptorCasePredicate {
        subject: DescriptorFlowSource::Contents(DescriptorContentsQuery {
            root: place(1).root,
            steps: vec![DescriptorContentsStep::Element {
                element: selected,
                selector: Some(std::sync::Arc::new(ScalarTerm::value(
                    ValueId::new(1).unwrap(),
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
                ))),
            }],
        }),
        case: StructuralCaseId::new(1).unwrap(),
    };
    body.case_successors
        .insert(position(0), vec![(predicate.clone(), true)]);
    let graph = vec![body];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    assert!(validate_graph(&dataflow, &graph[0]).is_some());
    let storage = Storage::new(&dataflow, &graph[0]);
    let mut state = State::default();
    let before = state.cases.clone();
    for truth in [false, true] {
        assert_eq!(
            select(
                &dataflow, &graph[0], &mut state, &predicate, truth, &storage
            ),
            Some(true)
        );
        assert!(
            state.cases == before,
            "one selected cell cannot narrow every possible cell"
        );
    }
    assert_eq!(
        membership(&dataflow, &graph[0], &state, &predicate),
        FlowFeasibility::Unknown
    );
    assert!(!established(&dataflow, &graph[0], &state, &predicate));
    assert!(establish(&dataflow, &graph[0], &mut state, &predicate).is_none());

    let mut forged = predicate.clone();
    let DescriptorFlowSource::Contents(query) = &mut forged.subject else {
        unreachable!()
    };
    let DescriptorContentsStep::Element { element, .. } = &mut query.steps[0] else {
        unreachable!()
    };
    *element = array;
    assert!(valid_subject(&dataflow, &graph[0], &forged).is_none());
    assert_eq!(
        select(&dataflow, &graph[0], &mut state, &forged, true, &storage),
        None
    );
    let mut malformed = vec![machine(1, 1, &[vec![1], vec![]])];
    malformed[0].place_types.insert(place(1).root, array);
    malformed[0]
        .case_successors
        .insert(position(0), vec![(forged.clone(), true)]);
    let receiver =
        DescriptorDataflow::with_slot_kind(&types, &malformed, DescriptorSlotKind::References);
    assert!(validate_graph(&receiver, &malformed[0]).is_none());
    let mut forged = predicate.clone();
    forged.case = StructuralCaseId::new(99).unwrap();
    assert!(valid_subject(&dataflow, &graph[0], &forged).is_none());
    malformed[0]
        .case_successors
        .insert(position(0), vec![(forged.clone(), true)]);
    let receiver =
        DescriptorDataflow::with_slot_kind(&types, &malformed, DescriptorSlotKind::References);
    assert!(validate_graph(&receiver, &malformed[0]).is_none());
    forged.case = predicate.case;
    forged.subject = DescriptorFlowSource::Unavailable(place(1).root);
    assert!(valid_subject(&dataflow, &graph[0], &forged).is_none());
    assert!(state.cases == before);
}

#[test]
fn completed_return_tags_union_all_exits_and_unknown_or_public_returns_grant_nothing() {
    let types = vec![StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: (1..=3)
                .map(|id| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(id).unwrap(),
                    identity: TerminalIdentityIndex(id as u32),
                    fields: vec![],
                })
                .collect(),
        },
    }];
    let mut caller = machine(1, 1, &[vec![1], vec![]]);
    caller
        .flow
        .get_mut(&position(0))
        .unwrap()
        .definitions
        .push(place(1));
    caller
        .insert_call(
            position(0),
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                target: DescriptorInvocationTarget::Machine(MachineId::new(2).unwrap()),
                arguments: vec![],
                argument_contents: vec![],
                result: Some(place(1)),
            },
        )
        .unwrap();
    let mut callee = machine(2, 2, &[vec![1, 3], vec![2], vec![], vec![4], vec![]]);
    callee.returns = Some(vec![(position(2), place(2)), (position(4), place(2))]);
    callee.normal_exits = vec![position(2), position(4)];
    for (point, case) in [(1, 1), (3, 2)] {
        callee.case_constructors.insert(
            position(point),
            vec![DescriptorCasePredicate {
                subject: place(2).into(),
                case: StructuralCaseId::new(case).unwrap(),
            }],
        );
    }
    let mut graph = vec![caller, callee];
    let predicate = |case| DescriptorCasePredicate {
        subject: place(1).into(),
        case: StructuralCaseId::new(case).unwrap(),
    };
    {
        let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
        assert_eq!(
            analysis.case_feasibility(graph[0].id, position(1), &predicate(1)),
            FlowFeasibility::Possible
        );
        assert_eq!(
            analysis.case_feasibility(graph[0].id, position(1), &predicate(2)),
            FlowFeasibility::Possible
        );
        assert_eq!(
            analysis.case_feasibility(graph[0].id, position(1), &predicate(3)),
            FlowFeasibility::ProvedImpossible
        );
        assert!(!analysis.case_is_established(graph[0].id, position(1), &predicate(1)));
    }
    graph[1].case_constructors.remove(&position(3));
    {
        let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
        assert_eq!(
            analysis.case_feasibility(graph[0].id, position(1), &predicate(3)),
            FlowFeasibility::Unknown
        );
    }
    graph[1].case_constructors.insert(
        position(3),
        vec![DescriptorCasePredicate {
            subject: place(2).into(),
            case: StructuralCaseId::new(1).unwrap(),
        }],
    );
    graph[0]
        .calls
        .get_mut(&position(0))
        .unwrap()
        .as_mut()
        .unwrap()[0]
        .target = DescriptorInvocationTarget::Public {
        effects_machine: Some(graph[1].id),
        realizations: vec![],
        extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
        results: vec![],
        contents: Vec::new(),
        invalidates_contents: false,
    };
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    assert_eq!(
        analysis.case_feasibility(graph[0].id, position(1), &predicate(3)),
        FlowFeasibility::Unknown
    );
}

#[test]
fn an_inactive_payload_can_be_excluded_only_at_its_exact_subject() {
    let selected = StructuralCaseId::new(1).unwrap();
    let sibling = StructuralCaseId::new(2).unwrap();
    let mut owner = place(1);
    owner.path.push(DescriptorPathSegment::Field(
        semantic_vocabulary::StructuralFieldId::new(8).unwrap(),
    ));
    let mut payload = owner.clone();
    payload.path.push(DescriptorPathSegment::Case(selected));
    let mut other_owner = payload.clone();
    other_owner.root = place(2).root;
    let mut facts = CurrentCases::default();
    let empty = std::iter::empty();
    assert!(!facts.excludes_payload(empty.clone(), &payload));
    facts
        .facts
        .insert(owner.clone(), CaseSet::singleton(sibling));
    assert!(facts.excludes_payload(empty.clone(), &payload));
    assert!(!facts.excludes_payload(empty.clone(), &other_owner));
    facts.facts.insert(owner, CaseSet::singleton(selected));
    assert!(!facts.excludes_payload(empty, &payload));
}

#[test]
fn private_tags_require_typed_writes_through_the_entire_call_chain() {
    let call = |target| DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
        target: DescriptorInvocationTarget::Machine(MachineId::new(target).unwrap()),
        arguments: Vec::new(),
        argument_contents: Vec::new(),
        result: None,
    };
    let mut graph = vec![
        machine(1, 1, &[vec![]]),
        machine(2, 2, &[vec![]]),
        machine(3, 3, &[vec![]]),
    ];
    graph[0].private_storage.case_tags.push(place(1));
    for (index, body) in graph.iter_mut().enumerate() {
        body.private_storage.typed_memory = true;
        if index < 2 {
            body.calls
                .insert(position(0), Some(vec![call(index as u64 + 2)]));
        }
    }
    let preserves = |graph: &[DescriptorMachine]| {
        let dataflow =
            DescriptorDataflow::with_slot_kind(&[], graph, DescriptorSlotKind::References);
        let storage = super::super::Storage::new(&dataflow, &graph[0]);
        storage.keeps_private_tags_through(graph[0].direct_call(position(0)).unwrap())
    };
    assert!(preserves(&graph));
    graph[2].private_storage.typed_memory = false;
    assert!(!preserves(&graph));
    graph[2].private_storage.typed_memory = true;
    graph[2].calls.insert(position(0), None);
    assert!(!preserves(&graph));
}

#[test]
fn established_case_handles_exact_single_successor_without_copy_classes() {
    use semantic_vocabulary::EdgeId;

    let make_sum = |id: u64, case_count: u64| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: (1..=case_count)
                .map(|case_id| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(case_id).unwrap(),
                    identity: TerminalIdentityIndex(case_id as u32),
                    fields: Vec::new(),
                })
                .collect(),
        },
    };
    let two_case = StructuralTypeId::new(1).unwrap();
    let three_case = StructuralTypeId::new(2).unwrap();
    let types = vec![make_sum(1, 2), make_sum(2, 3)];
    let case_one = StructuralCaseId::new(1).unwrap();
    let case_two = StructuralCaseId::new(2).unwrap();
    let true_edge = EdgeId::new(1).unwrap();
    let false_edge = EdgeId::new(2).unwrap();

    let build_body = |predicate: DescriptorCasePredicate| {
        let mut body = machine(1, 1, &[vec![1, 2], vec![], vec![]]);
        body.places.push(DescriptorPlace {
            producer: None,
            place: place(2).root,
            definition: DescriptorDefinition::Local,
        });
        body.place_types.insert(place(1).root, two_case);
        body.place_types.insert(place(2).root, three_case);
        let step = body.flow.get_mut(&position(0)).unwrap();
        step.successors[0].edge = Some(true_edge);
        step.successors[1].edge = Some(false_edge);
        body.case_successors.insert(
            position(0),
            vec![(predicate.clone(), true), (predicate, false)],
        );
        body
    };

    let pred_two = DescriptorCasePredicate {
        subject: DescriptorFlowSource::Location(place(1)),
        case: case_one,
    };
    let graph = vec![build_body(pred_two)];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    let mut state = State::default();
    assert!(state.cases.copies.is_empty());

    // Two-case sum with empty copy classes: both the true and false successor edges
    // narrow to a unique active case via `Selection::ExactSingle`.
    assert_eq!(
        established_case(
            &dataflow,
            &graph[0],
            &state,
            position(0),
            Some((0, true_edge)),
            &place(1),
        ),
        Some(case_one)
    );
    assert_eq!(
        established_case(
            &dataflow,
            &graph[0],
            &state,
            position(0),
            Some((1, false_edge)),
            &place(1),
        ),
        Some(case_two)
    );
    // An unrelated place falls through to `state.cases.facts`.
    assert_eq!(
        established_case(
            &dataflow,
            &graph[0],
            &state,
            position(0),
            Some((1, false_edge)),
            &place(2),
        ),
        None
    );
    Arc::make_mut(&mut state.cases)
        .facts
        .insert(place(2), CaseSet::singleton(case_two));
    assert_eq!(
        established_case(
            &dataflow,
            &graph[0],
            &state,
            position(0),
            Some((1, false_edge)),
            &place(2),
        ),
        Some(case_two)
    );

    // Negative twin: on a 3-case sum, the false successor leaves two possible cases,
    // so `established_case` must refuse to report a unique active case.
    let pred_three = DescriptorCasePredicate {
        subject: DescriptorFlowSource::Location(place(2)),
        case: case_one,
    };
    let three_graph = vec![build_body(pred_three)];
    let three_machine_flow =
        DescriptorDataflow::with_slot_kind(&types, &three_graph, DescriptorSlotKind::References);
    let empty_state = State::default();
    assert_eq!(
        established_case(
            &three_machine_flow,
            &three_graph[0],
            &empty_state,
            position(0),
            Some((0, true_edge)),
            &place(2),
        ),
        Some(case_one)
    );
    assert_eq!(
        established_case(
            &three_machine_flow,
            &three_graph[0],
            &empty_state,
            position(0),
            Some((1, false_edge)),
            &place(2),
        ),
        None
    );
}

fn array_case_types() -> [StructuralTypeDeclaration; 2] {
    use terminal_psi::{ArrayExtent, StructuralMultiplicity};

    let sum_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    [
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: sum_type,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Sum {
                cases: (1..=3)
                    .map(|id| StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(id).unwrap(),
                        identity: TerminalIdentityIndex(id as u32),
                        fields: Vec::new(),
                    })
                    .collect(),
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: array_type,
            identity: TerminalIdentityIndex(2),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::FixedArray {
                element: sum_type,
                length: ArrayExtent::Literal(64),
            },
        },
    ]
}

#[test]
fn target_sum_cases_are_tracked_inside_arrays() {
    let mut types = array_case_types();
    let StructuralTypeShape::Sum { cases } = &mut types[0].shape else {
        unreachable!()
    };
    types[0].shape = StructuralTypeShape::TargetSum {
        storage: terminal_psi::StructuralSumStorage::Target(terminal_psi::LayoutApplicationId(1)),
        fields: Vec::new(),
        cases: std::mem::take(cases),
    };
    let machine = machine(1, 1, &[vec![]]);
    let dataflow = DescriptorDataflow::new(&types, std::slice::from_ref(&machine));
    assert!(Storage::new(&dataflow, &machine).has_copyable_case_types());
    assert!(super::super::contains_case(types.iter(), types[1].id));
}

#[test]
fn target_sum_array_preserves_case_payload_reference_slots() {
    let [mut sum, array] = array_case_types();
    let mut reference = sum.clone();
    reference.id = StructuralTypeId::new(3).unwrap();
    reference.identity = TerminalIdentityIndex(3);
    reference.shape = StructuralTypeShape::Reference {
        referent: sum.id,
        access: terminal_psi::StructuralAccess::SharedBorrow,
    };
    let StructuralTypeShape::Sum { mut cases } = sum.shape else {
        unreachable!()
    };
    let case = cases[0].id;
    let field = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    cases[0]
        .fields
        .push(terminal_psi::StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: field,
            identity: TerminalIdentityIndex(4),
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type: terminal_psi::StructuralFieldType::Structural(reference.id),
            storage: None,
        });
    sum.shape = StructuralTypeShape::TargetSum {
        storage: terminal_psi::StructuralSumStorage::Target(terminal_psi::LayoutApplicationId(1)),
        fields: Vec::new(),
        cases,
    };
    let types = [sum, array, reference];
    let dataflow = DescriptorDataflow::new(&types, &[]);
    let root = place(1).root;
    let kind = DescriptorSlotKind::References;
    for inventory in [
        kind.owned_inventory(&types, root, types[1].id),
        kind.owned_inventory_indexed(&dataflow.type_index, root, types[1].id),
    ] {
        let slots = inventory.unwrap().slots;
        assert_eq!(slots.len(), 64);
        for (index, slot) in slots.iter().enumerate() {
            assert_eq!(slot.root, root);
            assert_eq!(
                slot.path,
                [
                    DescriptorPathSegment::FixedIndex(index as u64),
                    DescriptorPathSegment::Case(case),
                    DescriptorPathSegment::Field(field),
                ]
            );
        }
    }
}

#[test]
fn missing_result_roots_cannot_support_case_evidence() {
    let types = array_case_types();
    let selected = StructuralCaseId::new(1).unwrap();
    let sibling = StructuralCaseId::new(2).unwrap();
    let stale = ResultCases {
        root_type: None,
        facts: vec![(Vec::new(), CaseSet::singleton(selected))],
        zeroed: vec![(Vec::new(), ZeroedSubtree::fresh(types[0].id))],
    };
    let payload = [DescriptorPathSegment::Case(sibling)];
    assert!(!stale.excludes_payload(types.iter(), types[0].id, &payload));
    let mut joined = stale.clone();
    joined.join(types.iter(), &stale);
    assert!(joined.facts.is_empty() && joined.zeroed.is_empty());

    let mut untyped = machine(1, 1, &[vec![]]);
    untyped.place_types.clear();
    let dataflow = DescriptorDataflow::new(&types, std::slice::from_ref(&untyped));
    let storage = Storage::new(&dataflow, &untyped);
    let mut state = State::default();
    assert!(
        stale
            .install(&dataflow, &untyped, &mut state, &place(1), &storage)
            .is_none()
    );
    assert!(
        joined
            .install(&dataflow, &untyped, &mut state, &place(1), &storage)
            .is_some()
    );
}

#[test]
fn result_case_join_combines_only_paths_supported_by_both_inputs() {
    let types = array_case_types();
    let root_type = types[1].id;
    let case = |number| CaseSet::singleton(StructuralCaseId::new(number).unwrap());
    let path = |index| vec![DescriptorPathSegment::FixedIndex(index)];
    let result = |indices: &[u64], active| ResultCases {
        root_type: Some(root_type),
        facts: indices
            .iter()
            .map(|&index| (path(index), case(active)))
            .collect(),
        zeroed: Vec::new(),
    };
    let left = result(&[1, 3, 5, 7], 2);
    let right = result(&[2, 3, 6, 7, 9], 3);
    for (mut joined, other) in [(left.clone(), &right), (right.clone(), &left)] {
        joined.join(types.iter(), other);
        let combined = case(2).union(&case(3));
        assert_eq!(
            joined.facts,
            [(path(3), combined.clone()), (path(7), combined)]
        );
        let different_root = ResultCases {
            root_type: Some(types[0].id),
            ..left.clone()
        };
        joined.join(types.iter(), &different_root);
        assert!(joined.root_type.is_none() && joined.facts.is_empty());
    }

    // A zeroed array supplies case 1 for unwritten elements. Its explicit
    // overwrite at index 3 takes precedence over that default.
    let mut partial = result(&[3], 2);
    let zeroed = ZeroedSubtree::fresh(root_type)
        .exclude_write(&path(3))
        .unwrap();
    partial.zeroed.push((Vec::new(), zeroed));
    for (mut joined, other) in [(partial.clone(), &right), (right.clone(), &partial)] {
        joined.join(types.iter(), other);
        for index in [2, 3, 6, 7, 9] {
            let expected = case(if index == 3 { 2 } else { 1 }).union(&case(3));
            assert_eq!(joined.get_fact(&path(index)), Some(&expected));
        }
        assert!(joined.lookup_case(types.iter(), &path(4)).is_none());
    }
}

#[test]
fn nested_return_cases_require_evidence_on_every_active_path() {
    let root = StructuralTypeId::new(1).unwrap();
    let selected = StructuralCaseId::new(1).unwrap();
    let absent = StructuralCaseId::new(2).unwrap();
    let field =
        DescriptorPathSegment::Field(semantic_vocabulary::StructuralFieldId::new(8).unwrap());
    let payload = vec![DescriptorPathSegment::Case(selected), field];
    let borrowed = [
        DescriptorPathSegment::Case(selected),
        field,
        DescriptorPathSegment::Case(selected),
    ];
    let result = |active, nested: Option<StructuralCaseId>| {
        let mut facts = vec![(Vec::new(), CaseSet::singleton(active))];
        if let Some(case) = nested {
            facts.push((payload.clone(), CaseSet::singleton(case)));
        }
        ResultCases {
            root_type: Some(root),
            facts,
            zeroed: Vec::new(),
        }
    };
    let idle = result(selected, Some(absent));
    let refused = result(absent, None);
    let unknown = result(selected, None);
    let live = result(selected, Some(selected));
    for (mut joined, other) in [(idle.clone(), &refused), (refused.clone(), &idle)] {
        joined.join(std::iter::empty(), other);
        assert!(joined.excludes_payload(std::iter::empty(), root, &borrowed));
        let mut possible = joined.clone();
        possible.join(std::iter::empty(), &live);
        assert!(!possible.excludes_payload(std::iter::empty(), root, &borrowed));
        joined.join(std::iter::empty(), &unknown);
        assert!(joined.get_fact(&payload).is_none());
        assert!(!joined.excludes_payload(std::iter::empty(), root, &borrowed));
    }
}

#[test]
fn zeroed_array_cases_survive_partial_write_join_and_call_return() {
    let types = array_case_types();
    let array_type = types[1].id;
    let elem = |root: u64, index: u64| DescriptorLocation {
        root: PlaceId::new(root).unwrap(),
        path: vec![DescriptorPathSegment::FixedIndex(index)],
    };
    let elem_pred = |root: u64, index: u64, case: u64| DescriptorCasePredicate {
        subject: elem(root, index).into(),
        case: StructuralCaseId::new(case).unwrap(),
    };

    // Callee (id=2):
    //   pos 0: zero-init place 2 ([Sum; 64]), branch to pos 1 (keep zero) and pos 2 (overwrite [3] = case 2)
    //   pos 1 -> pos 3
    //   pos 2 -> pos 3
    //   pos 3: return place 2
    let mut callee = machine(2, 2, &[vec![1, 2], vec![3], vec![3], vec![]]);
    callee
        .place_types
        .insert(PlaceId::new(2).unwrap(), array_type);
    callee
        .payload_producers
        .insert(position(0), PlaceId::new(2).unwrap());
    callee
        .zeroed_case_roots
        .insert(position(0), (PlaceId::new(2).unwrap(), array_type));
    callee
        .flow
        .get_mut(&position(0))
        .unwrap()
        .definitions
        .push(place(2));
    callee
        .flow
        .get_mut(&position(2))
        .unwrap()
        .definitions
        .push(elem(2, 3));
    callee
        .case_constructors
        .insert(position(2), vec![elem_pred(2, 3, 2)]);
    callee.returns = Some(vec![(position(3), place(2))]);
    callee.normal_exits = vec![position(3)];

    // Caller (id=1): calls callee into place 1 at pos 0, observes place 1 at pos 1.
    let mut caller = machine(1, 1, &[vec![1], vec![]]);
    caller
        .place_types
        .insert(PlaceId::new(1).unwrap(), array_type);
    caller
        .payload_producers
        .insert(position(0), PlaceId::new(1).unwrap());
    caller
        .flow
        .get_mut(&position(0))
        .unwrap()
        .definitions
        .push(place(1));
    caller.calls.insert(
        position(0),
        Some(vec![DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            target: DescriptorInvocationTarget::Machine(callee.id),
            arguments: Vec::new(),
            argument_contents: Vec::new(),
            result: Some(place(1)),
        }]),
    );

    let graph = vec![caller, callee];
    let mut analysis = DescriptorAnalysis::new(&types, &graph);

    // At callee join (pos 3) and after return in caller (pos 1):
    // - element [3] can be case 1 (from zero branch) or case 2 (from write branch), never case 3;
    // - untouched element [42] is uniquely established as zero case 1.
    for (mid, pos, root) in [(graph[1].id, position(3), 2), (graph[0].id, position(1), 1)] {
        assert!(!analysis.case_is_established(mid, pos, &elem_pred(root, 3, 1)));
        assert_eq!(
            analysis.case_feasibility(mid, pos, &elem_pred(root, 3, 1)),
            FlowFeasibility::Possible
        );
        assert_eq!(
            analysis.case_feasibility(mid, pos, &elem_pred(root, 3, 2)),
            FlowFeasibility::Possible
        );
        assert_eq!(
            analysis.case_feasibility(mid, pos, &elem_pred(root, 3, 3)),
            FlowFeasibility::ProvedImpossible
        );
        assert!(analysis.case_is_established(mid, pos, &elem_pred(root, 42, 1)));
        assert_eq!(
            analysis.case_feasibility(mid, pos, &elem_pred(root, 42, 2)),
            FlowFeasibility::ProvedImpossible
        );
    }
}

#[test]
fn merge_sorted_by_path_covers_fast_paths_and_interleaved_order() {
    let seg = |i: u64| vec![DescriptorPathSegment::FixedIndex(i)];

    let mut left: Vec<(Vec<DescriptorPathSegment>, u64)> = Vec::new();
    merge_sorted_by_path(&mut left, vec![(seg(2), 20), (seg(5), 50)]);
    assert_eq!(left, vec![(seg(2), 20), (seg(5), 50)]);

    merge_sorted_by_path(&mut left, Vec::new());
    assert_eq!(left, vec![(seg(2), 20), (seg(5), 50)]);

    merge_sorted_by_path(&mut left, vec![(seg(7), 70), (seg(9), 90)]);
    assert_eq!(
        left,
        vec![(seg(2), 20), (seg(5), 50), (seg(7), 70), (seg(9), 90)]
    );

    merge_sorted_by_path(
        &mut left,
        vec![(seg(1), 10), (seg(4), 40), (seg(8), 80), (seg(10), 100)],
    );
    assert_eq!(
        left,
        vec![
            (seg(1), 10),
            (seg(2), 20),
            (seg(4), 40),
            (seg(5), 50),
            (seg(7), 70),
            (seg(8), 80),
            (seg(9), 90),
            (seg(10), 100),
        ]
    );
}

#[test]
fn result_cases_join_keeps_interleaved_facts_and_zeroed_subtrees_sorted() {
    let sum_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let sum_decl = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: vec![],
        id: sum_type,
        identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: (1..=3)
                .map(|id| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(id).unwrap(),
                    identity: TerminalIdentityIndex(id as u32),
                    fields: vec![],
                })
                .collect(),
        },
    };
    let mut array_decl = sum_decl.clone();
    array_decl.id = array_type;
    array_decl.identity = TerminalIdentityIndex(2);
    array_decl.shape = StructuralTypeShape::FixedArray {
        element: sum_type,
        length: terminal_psi::ArrayExtent::Literal(8),
    };
    let types = [sum_decl, array_decl];

    let seg = |i: u64| vec![DescriptorPathSegment::FixedIndex(i)];
    let case_set = |id: u64| CaseSet::singleton(StructuralCaseId::new(id).unwrap());

    let mut left = ResultCases {
        root_type: Some(array_type),
        facts: vec![(seg(1), case_set(2)), (seg(5), case_set(3))],
        zeroed: vec![(Vec::new(), ZeroedSubtree::fresh(array_type))],
    };
    let right = ResultCases {
        root_type: Some(array_type),
        facts: vec![
            (seg(0), case_set(3)),
            (seg(3), case_set(2)),
            (seg(6), case_set(2)),
        ],
        zeroed: vec![
            (seg(1), ZeroedSubtree::fresh(sum_type)),
            (seg(2), ZeroedSubtree::fresh(sum_type)),
            (seg(5), ZeroedSubtree::fresh(sum_type)),
            (seg(7), ZeroedSubtree::fresh(sum_type)),
        ],
    };

    left.join(types.iter(), &right);

    let fact_paths: Vec<&[DescriptorPathSegment]> =
        left.facts.iter().map(|(path, _)| path.as_slice()).collect();
    assert_eq!(
        fact_paths,
        vec![
            seg(0).as_slice(),
            seg(1).as_slice(),
            seg(3).as_slice(),
            seg(5).as_slice(),
            seg(6).as_slice(),
        ]
    );
    for (index, expected_second_case) in [(0, 3), (1, 2), (3, 2), (5, 3), (6, 2)] {
        let joined = left
            .get_fact(&seg(index))
            .expect("interleaved joined fact must remain reachable via binary search");
        assert!(joined.contains(&StructuralCaseId::new(1).unwrap()));
        assert!(joined.contains(&StructuralCaseId::new(expected_second_case).unwrap()));
    }

    let zeroed_paths: Vec<&[DescriptorPathSegment]> = left
        .zeroed
        .iter()
        .map(|(path, _)| path.as_slice())
        .collect();
    assert_eq!(
        zeroed_paths,
        vec![
            seg(1).as_slice(),
            seg(2).as_slice(),
            seg(5).as_slice(),
            seg(7).as_slice(),
        ]
    );
    for index in [1, 2, 5, 7] {
        assert!(left.get_zeroed(&seg(index)).is_some());
    }
}
