// Tests for descriptor_lifetimes: exercises escape boundaries, joined loan choices, loop reborrows, cleanup edge transport, and compact vs. unindexed lifetime parity.

use super::*;
use crate::descriptor_results::{FlatIdMap, FlatIdSet};
use semantic_vocabulary::{BlockId, PlaceId};

fn position(ordinal: u32) -> DescriptorPosition {
    (BlockId::new(1).unwrap(), ordinal)
}

fn root(number: u64) -> DescriptorLocation {
    DescriptorLocation::whole(PlaceId::new(number).unwrap())
}

fn edge(target: u32) -> DescriptorFlowEdge {
    DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        edge: None,
        effects: Vec::new(),
        definitions: Vec::new(),
        target: position(target),
        parameters: Vec::new(),
        bindings: Vec::new(),
    }
}

#[test]
fn only_the_outer_invocation_address_stops_at_a_rigid_call() {
    let address = root(1);
    let mut payload = address.clone();
    payload.path.push(DescriptorPathSegment::UnknownContents);
    let other = root(2);
    let steps = FlatIdMap::from([(
        position(0),
        DescriptorFlowStep {
            inputs: vec![(Some(address.clone()), None), (Some(other.clone()), None)],
            may_escape: true,
            invocation_addresses: vec![address.clone()],
            ..Default::default()
        },
    )]);
    let escapes = |observed: &DescriptorLocation| {
        location_live_positions(
            &steps,
            None,
            position(0),
            observed,
            DescriptorStart::AtEntry,
            true,
            None,
            true,
            |_, _| false,
        )
        .escaped
    };
    assert!(!escapes(&address));
    assert!(escapes(&payload));
    assert!(escapes(&other));
}

#[test]
fn ending_a_borrowed_header_keeps_its_contents_and_captured_successor_argument() {
    let address = root(1);
    let mut payload = address.clone();
    payload.path.push(DescriptorPathSegment::UnknownContents);
    let received = root(2);
    let mut received_payload = received.clone();
    received_payload
        .path
        .push(DescriptorPathSegment::UnknownContents);
    let mut selected = edge(1);
    selected.borrowed_header_ends = std::sync::Arc::from([address.root]);
    selected.parameters.push(received.clone());
    selected.bindings.push(
        DescriptorFlowBinding::new(
            DescriptorFlowSource::Location(address.clone()),
            received.clone(),
            terminal_psi::StructuralAccess::MutableBorrow,
            terminal_psi::StructuralAccess::MutableBorrow,
        )
        .unwrap(),
    );

    let before = FlatIdSet::from([address.clone(), payload.clone()]);
    let after = FlatIdSet::from([received.clone(), payload.clone(), received_payload.clone()]);
    for may in [false, true] {
        assert_eq!(selected.transport_locations(&before, false, may), after);
    }
    assert_eq!(selected.forward(&address), vec![received]);
    assert_eq!(
        selected.forward(&payload),
        vec![payload.clone(), received_payload]
    );
}

fn selection_steps(
    selected: &DescriptorLocation,
    edges: impl IntoIterator<Item = (EdgeId, DescriptorLocation)>,
) -> FlatIdMap<DescriptorPosition, DescriptorFlowStep> {
    let from = position(0);
    let to = position(1);
    FlatIdMap::from([
        (
            from,
            DescriptorFlowStep {
                successors: edges
                    .into_iter()
                    .map(|(identity, source)| {
                        let mut selected_edge = edge(1);
                        selected_edge.edge = Some(identity);
                        selected_edge.parameters.push(selected.clone());
                        selected_edge.bindings.push(
                            DescriptorFlowBinding::new(
                                DescriptorFlowSource::Location(source),
                                selected.clone(),
                                terminal_psi::StructuralAccess::Owned,
                                terminal_psi::StructuralAccess::Owned,
                            )
                            .unwrap(),
                        );
                        selected_edge
                    })
                    .collect(),
                ..Default::default()
            },
        ),
        (
            to,
            DescriptorFlowStep {
                inputs: vec![(Some(selected.clone()), None)],
                ..Default::default()
            },
        ),
    ])
}

#[test]
fn every_edge_selects_its_actual_parent_even_with_the_same_target() {
    let selected = root(3);
    let left = ObligationId::new(1).unwrap();
    let right = ObligationId::new(2).unwrap();
    let left_edge = EdgeId::new(1).unwrap();
    let right_edge = EdgeId::new(2).unwrap();
    let from = position(0);
    let to = position(1);
    let mut steps = selection_steps(&selected, [(left_edge, root(1)), (right_edge, root(2))]);
    let start = (to, selected.clone());
    let choice = |steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>| {
        let left_life = descriptor_entry_lifetime(steps, from, &root(1));
        let right_life = descriptor_entry_lifetime(steps, from, &root(2));
        joined_loan_authority(
            steps,
            start.clone(),
            &[(left, &left_life), (right, &right_life)],
            None,
            &[],
        )
    };
    let found = choice(&steps).unwrap();
    assert_eq!(
        found.get(&found.root),
        Some(&LoanChoice::Arrivals(vec![
            LoanChoiceArrival {
                edge: Some(left_edge),
                source: (from, root(1))
            },
            LoanChoiceArrival {
                edge: Some(right_edge),
                source: (from, root(2))
            },
        ]))
    );
    assert_eq!(found.get(&(from, root(1))), Some(&LoanChoice::Loan(left)));
    assert_eq!(found.get(&(from, root(2))), Some(&LoanChoice::Loan(right)));

    let from_caller = |steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>| {
        let incoming = descriptor_entry_lifetime(steps, from, &root(1));
        let local = descriptor_entry_lifetime(steps, from, &root(2));
        joined_loan_authority(
            steps,
            start.clone(),
            &[(right, &local)],
            Some((&root(1), &incoming)),
            &[],
        )
    };
    let mixed = from_caller(&steps).unwrap();
    assert_eq!(
        mixed.get(&(from, root(1))),
        Some(&LoanChoice::Incoming(root(1)))
    );
    assert_eq!(mixed.get(&(from, root(2))), Some(&LoanChoice::Loan(right)));

    steps.get_mut(&from).unwrap().successors[1].bindings.clear();
    assert!(choice(&steps).is_none());
    assert!(from_caller(&steps).is_none());
}

#[test]
fn mixed_loan_choice_requires_evidence_for_every_arrival() {
    let from = position(0);
    let to = position(1);
    let loan = ObligationId::new(1).unwrap();
    let selected = root(4);
    let mut steps = selection_steps(
        &selected,
        (1..=3).map(|number| (EdgeId::new(number).unwrap(), root(number))),
    );
    let resolve = |steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>| {
        let local = descriptor_entry_lifetime(steps, from, &root(1));
        let input = descriptor_entry_lifetime(steps, from, &root(2));
        let literal = descriptor_entry_lifetime(steps, from, &root(3));
        joined_loan_authority(
            steps,
            (to, selected.clone()),
            &[(loan, &local)],
            Some((&root(2), &input)),
            &[(root(3), literal)],
        )
    };
    let choice = resolve(&steps).unwrap();
    assert_eq!(choice.get(&(from, root(1))), Some(&LoanChoice::Loan(loan)));
    assert_eq!(
        choice.get(&(from, root(2))),
        Some(&LoanChoice::Incoming(root(2)))
    );
    assert_eq!(
        choice.get(&(from, root(3))),
        Some(&LoanChoice::Literal(root(3)))
    );
    assert_eq!(choice.loans().collect::<Vec<_>>(), vec![loan]);
    steps.get_mut(&from).unwrap().successors[2].bindings.clear();
    assert!(resolve(&steps).is_none());
}

#[test]
fn joined_loan_authority_accepts_grounded_loop_cycle_and_refuses_ungrounded_cycle() {
    let from = position(0);
    let header = position(1);
    let body = position(2);
    let left = semantic_vocabulary::ObligationId::new(1).unwrap();
    let right = semantic_vocabulary::ObligationId::new(2).unwrap();
    let owned_binding = |source, target| {
        DescriptorFlowBinding::new(
            DescriptorFlowSource::Location(source),
            target,
            terminal_psi::StructuralAccess::Owned,
            terminal_psi::StructuralAccess::Owned,
        )
        .unwrap()
    };
    let mut left_branch = edge(1);
    left_branch.edge = Some(semantic_vocabulary::EdgeId::new(1).unwrap());
    left_branch.parameters = vec![root(3)];
    left_branch.bindings = vec![owned_binding(root(1), root(3))];
    let mut right_branch = edge(1);
    right_branch.edge = Some(semantic_vocabulary::EdgeId::new(2).unwrap());
    right_branch.parameters = vec![root(3)];
    right_branch.bindings = vec![owned_binding(root(2), root(3))];
    let mut to_body = edge(2);
    to_body.edge = Some(semantic_vocabulary::EdgeId::new(3).unwrap());
    let mut back_edge = edge(1);
    back_edge.edge = Some(semantic_vocabulary::EdgeId::new(4).unwrap());
    back_edge.parameters = vec![root(3)];
    back_edge.bindings = vec![owned_binding(root(3), root(3))];

    let mut steps = FlatIdMap::from([
        (
            from,
            DescriptorFlowStep {
                successors: vec![left_branch, right_branch],
                ..Default::default()
            },
        ),
        (
            header,
            DescriptorFlowStep {
                inputs: vec![(Some(root(3)), None)],
                successors: vec![to_body],
                ..Default::default()
            },
        ),
        (
            body,
            DescriptorFlowStep {
                inputs: vec![(Some(root(3)), None)],
                successors: vec![back_edge],
                ..Default::default()
            },
        ),
    ]);
    let left_life = descriptor_entry_lifetime(&steps, from, &root(1));
    let right_life = descriptor_entry_lifetime(&steps, from, &root(2));
    let found = joined_loan_authority(
        &steps,
        (body, root(3)),
        &[(left, &left_life), (right, &right_life)],
        None,
        &[],
    )
    .expect("loop back-edge grounded by left/right entry loans should succeed");
    assert_eq!(found.get(&(from, root(1))), Some(&LoanChoice::Loan(left)));
    assert_eq!(found.get(&(from, root(2))), Some(&LoanChoice::Loan(right)));

    // Negative twin: removing the grounding entries leaves an ungrounded cycle.
    steps.get_mut(&from).unwrap().successors.clear();
    assert!(
        joined_loan_authority(
            &steps,
            (body, root(3)),
            &[(left, &left_life), (right, &right_life)],
            None,
            &[],
        )
        .is_none()
    );
}

#[test]
fn a_loop_keeps_entry_authority_only_while_every_backedge_keeps_it() {
    let mut steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                successors: vec![edge(1)],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                inputs: vec![(Some(root(1)), None)],
                successors: vec![edge(2), edge(3)],
                ..Default::default()
            },
        ),
        (
            position(2),
            DescriptorFlowStep {
                successors: vec![edge(1)],
                ..Default::default()
            },
        ),
        (position(3), DescriptorFlowStep::default()),
        (
            position(4),
            DescriptorFlowStep {
                successors: vec![edge(5)],
                ..Default::default()
            },
        ),
        (
            position(5),
            DescriptorFlowStep {
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
    ]);
    let lifetime = descriptor_entry_lifetime(&steps, position(0), &root(1));
    for cut in [position(1), position(2)] {
        assert_eq!(lifetime.authorized[&cut], FlatIdSet::from([root(1)]));
        assert_eq!(lifetime.surviving[&cut], FlatIdSet::from([root(1)]));
    }
    assert!(lifetime.authorized[&position(4)].is_empty());
    assert!(lifetime.authorized[&position(5)].is_empty());
    steps
        .get_mut(&position(2))
        .unwrap()
        .definitions
        .push(root(1));
    let retired = descriptor_entry_lifetime(&steps, position(0), &root(1));
    assert!(retired.authorized[&position(1)].is_empty());
    assert_eq!(retired.surviving[&position(1)], FlatIdSet::from([root(1)]));
}

#[test]
fn cleanup_effects_compose_in_order_while_edge_bindings_capture_before_cleanup() {
    let mut selected = edge(1);
    selected.edge = Some(semantic_vocabulary::EdgeId::new(1).unwrap());
    selected.definitions = vec![root(1), root(2)];
    selected.parameters = vec![root(4)];
    selected.bindings.push(
        DescriptorFlowBinding::new(
            DescriptorFlowSource::Location(root(2)),
            root(4),
            terminal_psi::StructuralAccess::Owned,
            terminal_psi::StructuralAccess::Owned,
        )
        .unwrap(),
    );
    for (ordinal, source, destination) in [(0, 1, 2), (2, 2, 3)] {
        selected.effects.push((
            terminal_psi::InvocationOwner::Cleanup {
                edge: selected.edge.unwrap(),
                action_ordinal: ordinal,
            },
            DescriptorFlowStep {
                definitions: vec![root(destination)],
                derivations: vec![(root(source), root(destination))],
                authority_derivations: vec![(root(source), root(destination))],
                inputs: vec![(Some(root(source)), None)],
                ..Default::default()
            },
        ));
    }
    assert_eq!(selected.forward(&root(1)), [root(3)]);
    assert_eq!(selected.forward_authority(&root(1)), [root(3)]);
    assert_eq!(selected.forward(&root(2)), [root(4)]);
    assert_eq!(selected.forward_authority(&root(2)), [root(4)]);
    selected.effects.reverse();
    assert!(selected.forward(&root(1)).is_empty());
}

#[test]
fn a_carrier_surviving_one_arrival_is_not_a_closed_resource() {
    let mut steps = FlatIdMap::new();
    steps.insert(
        position(0),
        DescriptorFlowStep {
            successors: vec![edge(1), edge(2)],
            ..Default::default()
        },
    );
    steps.insert(
        position(1),
        DescriptorFlowStep {
            definitions: vec![root(1)],
            successors: vec![edge(3)],
            ..Default::default()
        },
    );
    steps.insert(
        position(2),
        DescriptorFlowStep {
            successors: vec![edge(3)],
            ..Default::default()
        },
    );
    steps.insert(position(3), DescriptorFlowStep::default());
    let lifetime = descriptor_entry_lifetime(&steps, position(0), &root(1));
    assert!(lifetime.authorized[&position(3)].is_empty());
    assert_eq!(lifetime.surviving[&position(3)], FlatIdSet::from([root(1)]));
}

#[test]
fn a_local_or_edge_borrow_can_survive_only_one_branch() {
    let local = root(1);
    let parameter = root(2);
    let mut transfer = edge(1);
    transfer.parameters.push(parameter.clone());
    transfer.bindings.push(
        DescriptorFlowBinding::new(
            local.clone(),
            parameter.clone(),
            terminal_psi::StructuralAccess::SharedBorrow,
            terminal_psi::StructuralAccess::SharedBorrow,
        )
        .unwrap(),
    );
    let mut steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                definitions: vec![local.clone()],
                successors: vec![transfer.clone()],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                successors: vec![edge(2), edge(3)],
                ..Default::default()
            },
        ),
        (
            position(2),
            DescriptorFlowStep {
                definitions: vec![local.clone(), parameter.clone()],
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
        (
            position(3),
            DescriptorFlowStep {
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
        (position(4), DescriptorFlowStep::default()),
    ]);
    let formed = descriptor_location_lifetime(&steps, position(0), &local);
    let borrowed =
        descriptor_successor_lifetime(&steps, position(0), position(1), &parameter).unwrap();
    for (lifetime, location) in [(formed, &local), (borrowed, &parameter)] {
        assert!(lifetime.authorized[&position(1)].contains(location));
        assert!(lifetime.surviving[&position(4)].contains(location));
        assert!(lifetime.authorized[&position(4)].is_empty());
    }
    let birth = steps.get_mut(&position(0)).unwrap();
    birth.definitions.clear();
    birth.successors.push(transfer);
    let unformed = descriptor_location_lifetime(&steps, position(0), &local);
    assert!(unformed.authorized.is_empty());
    assert!(unformed.surviving.is_empty());
    assert!(descriptor_successor_lifetime(&steps, position(0), position(1), &parameter).is_none());
}

#[test]
fn a_selected_edge_captures_swapped_carriers_before_consuming_old_names() {
    let mut transfer = edge(1);
    transfer.parameters = vec![root(1), root(2)];
    transfer.definitions = vec![root(1), root(2)];
    transfer.bindings = vec![
        DescriptorFlowBinding::new(
            DescriptorFlowSource::Location(root(1)),
            root(2),
            terminal_psi::StructuralAccess::Owned,
            terminal_psi::StructuralAccess::Owned,
        )
        .unwrap(),
        DescriptorFlowBinding::new(
            DescriptorFlowSource::Location(root(2)),
            root(1),
            terminal_psi::StructuralAccess::Owned,
            terminal_psi::StructuralAccess::Owned,
        )
        .unwrap(),
    ];
    let steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                successors: vec![transfer],
                ..Default::default()
            },
        ),
        (position(1), DescriptorFlowStep::default()),
    ]);
    let lifetime = descriptor_entry_lifetime(&steps, position(0), &root(1));
    assert_eq!(
        lifetime.authorized[&position(1)],
        FlatIdSet::from([root(2)])
    );
    assert_eq!(lifetime.surviving[&position(1)], FlatIdSet::from([root(2)]));
}

#[test]
fn replacing_a_descriptor_keeps_its_write_without_observing_old_contents() {
    let mut replacement = DescriptorFlowStep {
        inputs: vec![(
            Some(root(1)),
            Some((
                access_vocabulary::AccessOperation::Write,
                DescriptorFlowSource::Unavailable(root(1).root),
            )),
        )],
        definitions: vec![root(1)],
        successors: vec![edge(1)],
        ..Default::default()
    };
    replacement.replace_value_inputs([root(2)]);
    assert_eq!(
        replacement.observed_inputs().collect::<Vec<_>>(),
        vec![&root(2)]
    );
    assert!(matches!(&replacement.inputs[0],
        (None, Some((access_vocabulary::AccessOperation::Write, DescriptorFlowSource::Unavailable(old))))
            if *old == root(1).root));
    let steps = FlatIdMap::from([
        (position(0), replacement),
        (position(1), DescriptorFlowStep::default()),
    ]);
    let overwritten = descriptor_entry_lifetime(&steps, position(0), &root(1));
    let incoming = descriptor_entry_lifetime(&steps, position(0), &root(2));
    assert!(
        !overwritten.live.contains(&position(0)),
        "replacing the descriptor is not an observation of its old referent"
    );
    assert!(
        incoming.live.contains(&position(0)),
        "the incoming descriptor remains live through the replacement"
    );
}

#[test]
fn an_incoming_resource_observes_the_first_operation_before_transport() {
    let steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                inputs: vec![(Some(root(1)), None)],
                successors: vec![edge(1)],
                ..Default::default()
            },
        ),
        (position(1), DescriptorFlowStep::default()),
    ]);
    let lifetime = descriptor_entry_lifetime(&steps, position(0), &root(1));
    assert!(lifetime.live.contains(&position(0)));
    assert!(!lifetime.live.contains(&position(1)));
}

#[test]
fn indexed_sparse_lifetimes_match_dense_counterparts_without_empty_positions() {
    let local = root(1);
    let parameter = root(2);
    let mut transfer = edge(1);
    transfer.parameters.push(parameter.clone());
    transfer.bindings.push(
        DescriptorFlowBinding::new(
            local.clone(),
            parameter.clone(),
            terminal_psi::StructuralAccess::SharedBorrow,
            terminal_psi::StructuralAccess::SharedBorrow,
        )
        .unwrap(),
    );
    let steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                definitions: vec![local.clone()],
                successors: vec![transfer],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                successors: vec![edge(2), edge(3)],
                ..Default::default()
            },
        ),
        (
            position(2),
            DescriptorFlowStep {
                definitions: vec![local.clone(), parameter.clone()],
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
        (
            position(3),
            DescriptorFlowStep {
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
        (position(4), DescriptorFlowStep::default()),
    ]);
    let predecessors = FlowPredecessors::new(&steps);
    let dense_formed = descriptor_location_lifetime(&steps, position(0), &local);
    let sparse_formed =
        descriptor_location_lifetime_indexed(&steps, &predecessors, None, position(0), &local);
    let dense_borrowed =
        descriptor_successor_lifetime(&steps, position(0), position(1), &parameter).unwrap();
    let sparse_borrowed = descriptor_successor_lifetime_indexed(
        &steps,
        &predecessors,
        None,
        position(0),
        position(1),
        &parameter,
    )
    .unwrap();
    for (dense, sparse) in [
        (dense_formed, sparse_formed),
        (dense_borrowed, sparse_borrowed),
    ] {
        assert_eq!(sparse.live, dense.live);
        assert_eq!(sparse.demanded, dense.demanded);
        assert!(sparse.authorized.values().all(|names| !names.is_empty()));
        assert!(sparse.surviving.values().all(|names| !names.is_empty()));
        let dense_authorized: FlatIdMap<_, _> = dense
            .authorized
            .into_iter()
            .filter(|(_, names)| !names.is_empty())
            .collect();
        let dense_surviving: FlatIdMap<_, _> = dense
            .surviving
            .into_iter()
            .filter(|(_, names)| !names.is_empty())
            .collect();
        assert_eq!(sparse.authorized, dense_authorized);
        assert_eq!(sparse.surviving, dense_surviving);
    }
    assert!(
        descriptor_successor_lifetime_indexed(
            &steps,
            &predecessors,
            None,
            position(1),
            position(2),
            &parameter,
        )
        .is_none()
    );
}

#[test]
fn an_indexed_borrow_demands_its_view_through_the_headers_last_use() {
    use crate::storage::borrowed_storage::Projection;
    use semantic_vocabulary::ValueId;
    use terminal_psi::{StructuralAccess, StructuralPathSegment};

    let view = root(1);
    let header = root(2);
    let mut arrival = edge(1);
    arrival.parameters.push(header.clone());
    let mut binding = DescriptorFlowBinding::new(
        DescriptorFlowSource::Contents(DescriptorContentsQuery {
            root: view.root,
            steps: vec![DescriptorContentsStep::any_element(
                semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            )],
        }),
        header.clone(),
        StructuralAccess::MutableBorrow,
        StructuralAccess::MutableBorrow,
    )
    .unwrap();
    let index = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(1).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    }]);
    binding.captured_storage = Some((view.clone(), index.clone()));
    assert!(binding.indexed_borrow_source().is_none());
    binding.captured_storage = Some((view.clone(), index.at(position(0))));
    binding.source_access = StructuralAccess::SharedBorrow;
    assert!(binding.indexed_borrow_source().is_none());
    binding.source_access = StructuralAccess::MutableBorrow;
    arrival.bindings.push(binding);
    let mut steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                inputs: vec![(Some(view.clone()), None)],
                successors: vec![arrival],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                inputs: vec![(Some(header.clone()), None)],
                successors: vec![edge(2)],
                ..Default::default()
            },
        ),
        (position(2), DescriptorFlowStep::default()),
    ]);
    let life = descriptor_entry_lifetime(&steps, position(0), &view);
    assert_eq!(life.live, FlatIdSet::from([position(0), position(1)]));
    assert!(life.demanded[&position(1)].contains(&header));
    assert!(!life.authorized[&position(1)].contains(&header));

    // An actual escape from the header still reaches every continuation.
    steps.get_mut(&position(1)).unwrap().may_escape = true;
    assert!(
        descriptor_entry_lifetime(&steps, position(0), &view)
            .live
            .contains(&position(2))
    );
}

#[test]
fn a_loop_can_hand_its_last_view_to_the_next_reborrow() {
    let source = root(1);
    let result = root(2);
    let mut back = edge(0);
    back.parameters.push(source.clone());
    back.bindings.push(
        DescriptorFlowBinding::new(
            result.clone(),
            source.clone(),
            terminal_psi::StructuralAccess::MutableBorrow,
            terminal_psi::StructuralAccess::MutableBorrow,
        )
        .unwrap(),
    );
    let mut steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                definitions: vec![result.clone()],
                inputs: vec![(Some(source.clone()), None)],
                derivations: vec![(source.clone(), result.clone())],
                view_reborrow: Some(terminal_psi::StructuralAccess::MutableBorrow),
                successors: vec![edge(1)],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                inputs: vec![(Some(result.clone()), None)],
                successors: vec![back],
                ..Default::default()
            },
        ),
    ]);
    let lifetime = |steps: &_| descriptor_location_lifetime(steps, position(0), &result);
    let handed = lifetime(&steps);
    assert!(handed.live.contains(&position(0)));
    assert!(handed.reborrows_previous());
    assert!(handed.authorizes_after_formation(position(0), &source));
    assert!(!handed.authorizes_after_formation(position(0), &result));
    assert!(handed.authorized[&position(1)].contains(&result));

    // The predecessor's source stays independently usable after the next
    // view is formed. A single static loan cannot stand for both.
    steps
        .get_mut(&position(1))
        .unwrap()
        .inputs
        .push((Some(source.clone()), None));
    assert!(!lifetime(&steps).reborrows_previous());
    // A shared tail can coexist with a read of its parent until the loop
    // transfers the tail. Keeping the old parent in a second loop parameter
    // and reading it on the next pass makes that transfer insufficient.
    let shared = terminal_psi::StructuralAccess::SharedBorrow;
    let mut shared_steps = steps.clone();
    shared_steps.get_mut(&position(0)).unwrap().view_reborrow = Some(shared);
    let back = &mut shared_steps.get_mut(&position(1)).unwrap().successors[0];
    back.bindings =
        vec![DescriptorFlowBinding::new(result.clone(), source.clone(), shared, shared).unwrap()];
    assert!(lifetime(&shared_steps).reborrows_previous());
    let read = shared_steps.get_mut(&position(1)).unwrap();
    read.inputs.push((Some(root(3)), None));
    read.successors[0].parameters.push(root(3));
    read.successors[0]
        .bindings
        .push(DescriptorFlowBinding::new(source.clone(), root(3), shared, shared).unwrap());
    assert!(!lifetime(&shared_steps).reborrows_previous());

    steps.get_mut(&position(1)).unwrap().inputs.pop();

    steps.get_mut(&position(1)).unwrap().may_escape = true;
    assert!(!lifetime(&steps).reborrows_previous());
    steps.get_mut(&position(1)).unwrap().may_escape = false;
    steps.get_mut(&position(0)).unwrap().view_reborrow = None;
    assert!(!lifetime(&steps).reborrows_previous());
    steps.get_mut(&position(0)).unwrap().view_reborrow =
        Some(terminal_psi::StructuralAccess::MutableBorrow);

    // One return path narrows through a separate child loan. Its bytes
    // originate in the same buffer, but the next pass must name that child.
    let mut returning_child = edge(0);
    returning_child.parameters.push(source.clone());
    returning_child.bindings.push(
        DescriptorFlowBinding::new(
            root(3),
            source,
            terminal_psi::StructuralAccess::MutableBorrow,
            terminal_psi::StructuralAccess::MutableBorrow,
        )
        .unwrap(),
    );
    steps
        .get_mut(&position(1))
        .unwrap()
        .successors
        .push(edge(2));
    steps.insert(
        position(2),
        DescriptorFlowStep {
            definitions: vec![root(3)],
            inputs: vec![(Some(result.clone()), None)],
            derivations: vec![(result.clone(), root(3))],
            view_reborrow: Some(terminal_psi::StructuralAccess::MutableBorrow),
            successors: vec![returning_child],
            ..Default::default()
        },
    );
    assert!(!lifetime(&steps).reborrows_previous());
}

#[test]
fn indexed_large_step_matches_unindexed_lifetimes_and_compact_representation() {
    let field = |id: u64| {
        DescriptorPathSegment::Field(semantic_vocabulary::StructuralFieldId::new(id).unwrap())
    };
    let slot = |place: u64, idx: u64| DescriptorLocation {
        root: semantic_vocabulary::PlaceId::new(place).unwrap(),
        path: vec![field(1), DescriptorPathSegment::FixedIndex(idx), field(2)],
    };
    let elem = |place: u64, idx: u64| DescriptorLocation {
        root: semantic_vocabulary::PlaceId::new(place).unwrap(),
        path: vec![field(1), DescriptorPathSegment::FixedIndex(idx)],
    };

    // Build a diamond CFG where every step has >= 16 entries on the same root
    // place, exercising `StepIndex` for definitions, derivations,
    // authority_derivations, and observed_inputs, plus a may-vs-must join.
    // Step 0 defines `slot(1, i)`. Step 1 derives `slot(1, i) -> slot(2, i)`
    // and branches to left (2) and right (3), which join at 4.
    let mut birth_step = DescriptorFlowStep {
        successors: vec![edge(1)],
        ..Default::default()
    };
    let mut split_step = DescriptorFlowStep {
        successors: vec![edge(2), edge(3)],
        ..Default::default()
    };
    for slot_index in 0..16u64 {
        let source_slot = slot(1, slot_index);
        let destination_slot = slot(2, slot_index);
        birth_step.definitions.push(source_slot.clone());
        split_step.definitions.push(destination_slot.clone());
        split_step
            .derivations
            .push((source_slot.clone(), destination_slot.clone()));
        split_step
            .authority_derivations
            .push((source_slot, destination_slot));
    }

    // Left arm keeps all slots in place 2, derives place 2 -> place 4,
    // and observes a parent container of slot 7 (ancestor overlap) and exact slot 9.
    let mut left_step = DescriptorFlowStep {
        successors: vec![edge(4)],
        ..Default::default()
    };
    for slot_index in 0..16u64 {
        let source_slot = slot(2, slot_index);
        let destination_slot = slot(4, slot_index);
        left_step.definitions.push(destination_slot.clone());
        left_step
            .derivations
            .push((source_slot.clone(), destination_slot.clone()));
        left_step
            .authority_derivations
            .push((source_slot, destination_slot));
    }
    left_step.inputs.push((Some(elem(2, 7)), None));
    left_step.inputs.push((Some(slot(2, 9)), None));
    for slot_index in 10..16u64 {
        left_step.inputs.push((Some(slot(4, slot_index)), None));
    }

    // Right arm overwrites container `elem(2, 3)` (killing `slot(2, 3)` via prefix
    // definition) and overwrites exact `slot(2, 5)`, creating a may != must join at 4.
    let mut right_step = DescriptorFlowStep {
        successors: vec![edge(4)],
        ..Default::default()
    };
    right_step.definitions.push(elem(2, 3));
    right_step.definitions.push(slot(2, 5));
    for slot_index in 0..14u64 {
        let destination_slot = slot(5, slot_index);
        right_step.definitions.push(destination_slot.clone());
        right_step
            .derivations
            .push((slot(2, slot_index), destination_slot.clone()));
        right_step
            .authority_derivations
            .push((slot(2, slot_index), destination_slot));
    }

    // Join step observes slot(2, 0..10).
    let mut join_step = DescriptorFlowStep::default();
    for slot_index in 0..10u64 {
        join_step.inputs.push((Some(slot(2, slot_index)), None));
    }

    let mut steps = FlatIdMap::new();
    steps.insert(position(0), birth_step);
    steps.insert(position(1), split_step);
    steps.insert(position(2), left_step);
    steps.insert(position(3), right_step);
    steps.insert(position(4), join_step);

    let predecessors = FlowPredecessors::new(&steps);
    let positions = predecessors.positions();

    for idx in [0u64, 3, 5, 7, 9, 15] {
        let target = slot(1, idx);
        let unindexed = descriptor_location_lifetime(&steps, position(0), &target);
        let indexed =
            descriptor_location_lifetime_indexed(&steps, &predecessors, None, position(0), &target);
        let compact = descriptor_location_lifetime_compact_indexed(
            &steps,
            &predecessors,
            None,
            position(0),
            &target,
            true,
            |_, _| false,
        );

        let expected_auth: FlatIdMap<_, _> = unindexed
            .authorized
            .into_iter()
            .filter(|(_, locs)| !locs.is_empty())
            .collect();
        let expected_surv: FlatIdMap<_, _> = unindexed
            .surviving
            .into_iter()
            .filter(|(_, locs)| !locs.is_empty())
            .collect();

        assert_eq!(
            indexed.live, unindexed.live,
            "indexed live mismatch for slot {idx}"
        );
        assert_eq!(
            indexed.authorized, expected_auth,
            "indexed auth mismatch for slot {idx}"
        );
        assert_eq!(
            indexed.surviving, expected_surv,
            "indexed surv mismatch for slot {idx}"
        );

        let compact_live: FlatIdSet<_> = compact
            .live_pos
            .iter()
            .map(|&position_index| positions[position_index as usize])
            .collect();
        let compact_auth = compact.authorized.to_btree_map(positions);
        let compact_surv = compact
            .surviving
            .as_ref()
            .map(|surviving_slots| surviving_slots.to_btree_map(positions))
            .unwrap_or_else(|| compact_auth.clone());

        assert_eq!(
            compact_live, unindexed.live,
            "compact live mismatch for slot {idx}"
        );
        assert_eq!(
            compact_auth, expected_auth,
            "compact auth mismatch for slot {idx}"
        );
        assert_eq!(
            compact_surv, expected_surv,
            "compact surv mismatch for slot {idx}"
        );

        // Negative checks on the join position(4):
        // slot(2, 3) was killed by container prefix `elem(2, 3)` on the right arm,
        // so at join position(4) it must NOT be must-authorized, while remaining in surviving.
        if idx == 3 {
            assert!(!compact_auth[&position(4)].contains(&slot(2, 3)));
            assert!(compact_surv[&position(4)].contains(&slot(2, 3)));
        }
        // slot(2, 5) was killed directly on the right arm: absent from must-authorized at join,
        // present in surviving.
        if idx == 5 {
            assert!(!compact_auth[&position(4)].contains(&slot(2, 5)));
            assert!(compact_surv[&position(4)].contains(&slot(2, 5)));
        }
        // Positive check: slot(2, 0) was NOT killed on either arm, so it stays must-authorized at join.
        if idx == 0 {
            assert!(compact_auth[&position(4)].contains(&slot(2, 0)));
            assert!(compact_surv[&position(4)].contains(&slot(2, 0)));
        }
    }

    // Also verify entry lifetimes (AtEntry start) match between unindexed and compact.
    for idx in [0u64, 3, 5, 7] {
        let target = slot(2, idx);
        let unindexed = descriptor_entry_lifetime(&steps, position(2), &target);
        let compact = descriptor_entry_lifetime_compact_indexed(
            &steps,
            &predecessors,
            None,
            position(2),
            &target,
            true,
            |_, _| false,
        );
        let expected_auth: FlatIdMap<_, _> = unindexed
            .authorized
            .into_iter()
            .filter(|(_, locs)| !locs.is_empty())
            .collect();
        let compact_live: FlatIdSet<_> = compact
            .live_pos
            .iter()
            .map(|&p| positions[p as usize])
            .collect();
        assert_eq!(compact_live, unindexed.live);
        assert_eq!(compact.authorized.to_btree_map(positions), expected_auth);
    }
}

#[test]
fn compact_lifetime_preserves_view_reborrow_authority() {
    let source = root(1);
    let result = root(2);
    let mut back = edge(0);
    back.parameters.push(source.clone());
    back.bindings.push(
        DescriptorFlowBinding::new(
            result.clone(),
            source.clone(),
            terminal_psi::StructuralAccess::MutableBorrow,
            terminal_psi::StructuralAccess::MutableBorrow,
        )
        .unwrap(),
    );
    let mut steps = FlatIdMap::new();
    steps.insert(
        position(0),
        DescriptorFlowStep {
            definitions: vec![result.clone()],
            inputs: vec![(Some(source.clone()), None)],
            derivations: vec![(source.clone(), result.clone())],
            view_reborrow: Some(terminal_psi::StructuralAccess::MutableBorrow),
            successors: vec![edge(1)],
            ..Default::default()
        },
    );
    steps.insert(
        position(1),
        DescriptorFlowStep {
            successors: vec![back],
            ..Default::default()
        },
    );

    let predecessors = FlowPredecessors::new(&steps);
    let positions = predecessors.positions();
    let compact = descriptor_location_lifetime_compact_indexed(
        &steps,
        &predecessors,
        None,
        position(0),
        &result,
        false,
        |_, _| false,
    );
    let compact_auth = compact.authorized.to_btree_map(positions);
    assert!(compact_auth[&position(1)].contains(&result));

    // Negative twin: observing the predecessor source independently prevents
    // final view reborrow handoff, so authorized must be empty.
    steps
        .get_mut(&position(1))
        .unwrap()
        .inputs
        .push((Some(source), None));
    let predecessors_neg = FlowPredecessors::new(&steps);
    let compact_neg = descriptor_location_lifetime_compact_indexed(
        &steps,
        &predecessors_neg,
        None,
        position(0),
        &result,
        false,
        |_, _| false,
    );
    assert!(compact_neg.authorized.is_empty());
}

#[test]
fn mutually_exclusive_recurring_view_reborrows_hand_off_the_same_carrier() {
    let source = root(1);
    let result_first = root(2);
    let result_second = root(3);
    let mutable = terminal_psi::StructuralAccess::MutableBorrow;

    let back_edge = |result_loc: &DescriptorLocation| {
        let mut back = edge(0);
        back.parameters.push(source.clone());
        back.bindings.push(
            DescriptorFlowBinding::new(result_loc.clone(), source.clone(), mutable, mutable)
                .unwrap(),
        );
        back
    };

    // Header (0) branches to two mutually exclusive reborrow arms (1 and 2)
    // that each narrow `source` and return their child into `source` at (0).
    let base_steps = FlatIdMap::from([
        (
            position(0),
            DescriptorFlowStep {
                inputs: vec![(Some(source.clone()), None)],
                successors: vec![edge(1), edge(2)],
                ..Default::default()
            },
        ),
        (
            position(1),
            DescriptorFlowStep {
                definitions: vec![result_first.clone()],
                inputs: vec![(Some(source.clone()), None)],
                derivations: vec![(source.clone(), result_first.clone())],
                view_reborrow: Some(mutable),
                successors: vec![edge(3)],
                ..Default::default()
            },
        ),
        (
            position(2),
            DescriptorFlowStep {
                definitions: vec![result_second.clone()],
                inputs: vec![(Some(source.clone()), None)],
                derivations: vec![(source.clone(), result_second.clone())],
                view_reborrow: Some(mutable),
                successors: vec![edge(4)],
                ..Default::default()
            },
        ),
        (
            position(3),
            DescriptorFlowStep {
                inputs: vec![(Some(result_first.clone()), None)],
                successors: vec![back_edge(&result_first)],
                ..Default::default()
            },
        ),
        (
            position(4),
            DescriptorFlowStep {
                inputs: vec![(Some(result_second.clone()), None)],
                successors: vec![back_edge(&result_second)],
                ..Default::default()
            },
        ),
    ]);

    let first_life = descriptor_location_lifetime(&base_steps, position(1), &result_first);
    let second_life = descriptor_location_lifetime(&base_steps, position(2), &result_second);
    assert!(first_life.live.contains(&position(1)));
    assert!(first_life.reborrows_previous());
    assert!(first_life.is_recurring_sibling(position(2)));
    assert!(first_life.authorizes_after_formation(position(1), &source));
    assert!(first_life.authorized[&position(3)].contains(&result_first));
    assert!(second_life.live.contains(&position(2)));
    assert!(second_life.reborrows_previous());
    assert!(second_life.is_recurring_sibling(position(1)));
    assert!(second_life.authorizes_after_formation(position(2), &source));
    assert!(second_life.authorized[&position(4)].contains(&result_second));

    // Compact indexed lifetime also preserves recurring sibling authority.
    let predecessors = FlowPredecessors::new(&base_steps);
    let compact_first = descriptor_location_lifetime_compact_indexed(
        &base_steps,
        &predecessors,
        None,
        position(1),
        &result_first,
        false,
        |_, _| false,
    );
    let compact_auth = compact_first
        .authorized
        .to_btree_map(predecessors.positions());
    assert!(compact_auth[&position(3)].contains(&result_first));

    // Negative 1: post-formation use of `source` in arm 2 invalidates both arms.
    let mut post_use = base_steps.clone();
    post_use
        .get_mut(&position(4))
        .unwrap()
        .inputs
        .push((Some(source.clone()), None));
    assert!(
        !descriptor_location_lifetime(&post_use, position(1), &result_first).reborrows_previous()
    );
    assert!(
        !descriptor_location_lifetime(&post_use, position(2), &result_second).reborrows_previous()
    );

    // Negative 2: mixing a distinct external carrier into `source` on arm 2.
    let other_source = root(5);
    let mut mixed_lender = base_steps.clone();
    mixed_lender.insert(
        position(2),
        DescriptorFlowStep {
            definitions: vec![result_second.clone()],
            inputs: vec![(Some(other_source.clone()), None)],
            derivations: vec![(other_source.clone(), result_second.clone())],
            view_reborrow: Some(mutable),
            successors: vec![edge(4)],
            ..Default::default()
        },
    );
    assert!(
        !descriptor_location_lifetime(&mixed_lender, position(1), &result_first)
            .reborrows_previous()
    );

    // Negative 3: keeping a second live copy of `source` in a second loop parameter.
    let saved_copy = root(6);
    let mut second_copy = base_steps.clone();
    second_copy
        .get_mut(&position(0))
        .unwrap()
        .inputs
        .push((Some(saved_copy.clone()), None));
    let shared = terminal_psi::StructuralAccess::SharedBorrow;
    second_copy.get_mut(&position(1)).unwrap().view_reborrow = Some(shared);
    second_copy.get_mut(&position(2)).unwrap().view_reborrow = Some(shared);
    for (step_pos, res) in [(position(3), &result_first), (position(4), &result_second)] {
        let edge_back = &mut second_copy.get_mut(&step_pos).unwrap().successors[0];
        edge_back.parameters.push(saved_copy.clone());
        edge_back.bindings = vec![
            DescriptorFlowBinding::new(res.clone(), source.clone(), shared, shared).unwrap(),
            DescriptorFlowBinding::new(source.clone(), saved_copy.clone(), shared, shared).unwrap(),
        ];
    }
    assert!(
        !descriptor_location_lifetime(&second_copy, position(1), &result_first)
            .reborrows_previous()
    );
    assert!(
        !descriptor_location_lifetime(&second_copy, position(2), &result_second)
            .reborrows_previous()
    );

    // Negative 4: arm 2 escapes.
    let mut escaped_arm = base_steps.clone();
    escaped_arm.get_mut(&position(4)).unwrap().may_escape = true;
    assert!(
        !descriptor_location_lifetime(&escaped_arm, position(1), &result_first)
            .reborrows_previous()
    );
    assert!(
        !descriptor_location_lifetime(&escaped_arm, position(2), &result_second)
            .reborrows_previous()
    );

    // Negative 5: arm 2 chains a nested child reborrow (`source -> mid -> result_second`).
    let mid = root(7);
    let mut chained_arm = base_steps.clone();
    chained_arm.insert(
        position(2),
        DescriptorFlowStep {
            definitions: vec![mid.clone()],
            inputs: vec![(Some(source.clone()), None)],
            derivations: vec![(source.clone(), mid.clone())],
            view_reborrow: Some(mutable),
            successors: vec![edge(5)],
            ..Default::default()
        },
    );
    chained_arm.insert(
        position(5),
        DescriptorFlowStep {
            definitions: vec![result_second.clone()],
            inputs: vec![(Some(mid.clone()), None)],
            derivations: vec![(mid.clone(), result_second.clone())],
            view_reborrow: Some(mutable),
            successors: vec![edge(4)],
            ..Default::default()
        },
    );
    assert!(
        !descriptor_location_lifetime(&chained_arm, position(1), &result_first)
            .reborrows_previous()
    );
    assert!(!descriptor_location_lifetime(&chained_arm, position(2), &mid).reborrows_previous());
    assert!(
        !descriptor_location_lifetime(&chained_arm, position(5), &result_second)
            .reborrows_previous()
    );

    // Positive + negative twin for a dead sibling result slot disposed via
    // `ReleaseReference` on an exit block (as emitted when one arm's entry
    // dominates the return block): release-only disposal is allowed, while a
    // real observation on the same exit block is rejected.
    let mut exit_release = base_steps.clone();
    exit_release
        .get_mut(&position(0))
        .unwrap()
        .successors
        .push(edge(6));
    exit_release.insert(
        position(6),
        DescriptorFlowStep {
            definitions: vec![result_first.clone()],
            inputs: vec![(Some(result_first.clone()), None)],
            releases_reference: true,
            ..Default::default()
        },
    );
    assert!(
        descriptor_location_lifetime(&exit_release, position(1), &result_first)
            .reborrows_previous()
    );
    assert!(
        descriptor_location_lifetime(&exit_release, position(2), &result_second)
            .reborrows_previous()
    );
    exit_release
        .get_mut(&position(6))
        .unwrap()
        .releases_reference = false;
    assert!(
        !descriptor_location_lifetime(&exit_release, position(1), &result_first)
            .reborrows_previous()
    );
    assert!(
        !descriptor_location_lifetime(&exit_release, position(2), &result_second)
            .reborrows_previous()
    );
}
