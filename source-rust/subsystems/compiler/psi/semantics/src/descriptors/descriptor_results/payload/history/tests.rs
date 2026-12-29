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
        ScalarTerm::value(ValueId::new(value).unwrap(), ScalarType::Boolean),
    )
}

fn plain_flow_edge(target: DescriptorPosition) -> DescriptorFlowEdge {
    DescriptorFlowEdge {
        borrowed_header_ends: Arc::from([]),
        edge: None,
        effects: Vec::new(),
        definitions: Vec::new(),
        target,
        parameters: Vec::new(),
        bindings: Vec::new(),
    }
}

fn jump_step(target: DescriptorPosition) -> DescriptorFlowStep {
    DescriptorFlowStep {
        successors: vec![plain_flow_edge(target)],
        ..Default::default()
    }
}

fn affine_structural_type(id: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..crate::fixtures::structural_type(
            StructuralTypeId::new(u64::from(id)).unwrap(),
            terminal_psi::TerminalIdentityIndex(id),
            shape,
        )
    }
}

fn grant_membership_contract(
    carrier: StructuralTypeId,
    grant: semantic_vocabulary::StructuralDomainId,
) -> PayloadMembershipContract {
    PayloadMembershipContract {
        carrier,
        scalar_requirements: Vec::new(),
        scalar_observations: Vec::new(),
        qualifications: vec![grant],
        projected_qualifications: Vec::new(),
    }
}

fn private_machine(
    id: MachineId,
    entry: DescriptorPosition,
    exit: DescriptorPosition,
    typed_memory: bool,
    no_native_write_reach: bool,
    places: &[(PlaceId, Option<(usize, StructuralAccess)>, StructuralTypeId)],
) -> DescriptorMachine {
    let (mut machine, _) = forked_history(&[]);
    machine.id = id;
    machine.entry = entry;
    machine.normal_exits = vec![exit];
    machine.payload_entry_predicates = None;
    machine.payload_scalar_postconditions.clear();
    machine.private_storage.typed_memory = typed_memory;
    machine.private_storage.no_native_write_reach = no_native_write_reach;
    machine.places = places
        .iter()
        .map(|&(place, parameter, structural_type)| match parameter {
            Some((position, access)) => {
                DescriptorPlace::parameter(place, position, access, structural_type)
            }
            None => DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Local,
            },
        })
        .collect();
    machine.place_types = FlatIdMap::from_iter(
        places
            .iter()
            .map(|&(place, _, structural_type)| (place, structural_type)),
    );
    machine
}

fn direct_call_invocation(
    owner: DescriptorInvocationOwner,
    callee: MachineId,
    arguments: &[PlaceId],
    native_address_arguments: Vec<NativeAddressActual>,
) -> DescriptorInvocation {
    DescriptorInvocation {
        native_address_arguments,
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Machine(callee),
        arguments: arguments
            .iter()
            .copied()
            .map(|place| Some(DescriptorLocation::whole(place)))
            .collect(),
        argument_contents: vec![None; arguments.len()],
        result: None,
    }
}

fn opaque_provider_invocation(owner: DescriptorInvocationOwner) -> DescriptorInvocation {
    DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Provider {
            results: Vec::new(),
            effects: Vec::new(),
            invalidates_contents: true,
            write_effect: ProviderWriteEffect::Opaque,
        },
        arguments: Vec::new(),
        argument_contents: Vec::new(),
        result: None,
    }
}

fn grant_preserved_after(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    caller: MachineId,
    cut: DescriptorPosition,
    place: PlaceId,
    grant: semantic_vocabulary::StructuralDomainId,
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> bool {
    current_payload_contract(types, &[], graph, caller, cut, place, source)
        .unwrap()
        .qualifications
        == vec![grant]
}

fn sorted_unique_roots(rows: Vec<DescriptorLocation>) -> Vec<PlaceId> {
    let mut roots: Vec<_> = rows.into_iter().map(|location| location.root).collect();
    roots.sort_unstable();
    roots.dedup();
    roots
}

fn place_id(raw: u64) -> PlaceId {
    PlaceId::new(raw).unwrap()
}

fn type_id(raw: u64) -> StructuralTypeId {
    StructuralTypeId::new(raw).unwrap()
}

fn domain_id(raw: u64) -> semantic_vocabulary::StructuralDomainId {
    semantic_vocabulary::StructuralDomainId::new(raw).unwrap()
}

fn value_id(raw: u64) -> ValueId {
    ValueId::new(raw).unwrap()
}

fn requirements_contract(
    carrier: StructuralTypeId,
    scalar_requirements: Vec<Proposition>,
) -> PayloadMembershipContract {
    PayloadMembershipContract {
        carrier,
        scalar_observations: Vec::new(),
        scalar_requirements,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    }
}

fn state_with_contracts<const N: usize>(
    entries: [(PlaceId, PayloadMembershipContract); N],
) -> State {
    State {
        values: Arc::new(PayloadContracts::from(entries)),
        ..Default::default()
    }
}

fn projected_grant(
    path: &[StructuralPathSegment],
    domain: semantic_vocabulary::StructuralDomainId,
) -> terminal_psi::StructuralPathQualification {
    terminal_psi::StructuralPathQualification {
        path: path.to_vec().into(),
        domain,
    }
}

fn single_step_callee(
    callee_id: MachineId,
    entry: DescriptorPosition,
    typed_memory: bool,
    no_native_write_reach: bool,
    places: &[(PlaceId, Option<(usize, StructuralAccess)>, StructuralTypeId)],
    invocation: DescriptorInvocation,
) -> DescriptorMachine {
    let mut callee = private_machine(
        callee_id,
        entry,
        entry,
        typed_memory,
        no_native_write_reach,
        places,
    );
    callee.calls.insert(entry, Some(vec![invocation]));
    callee.flow = FlatIdMap::from([(entry, DescriptorFlowStep::default())]).into();
    callee
}

fn direct_call_two_step_graph(
    caller_places: &[(PlaceId, Option<(usize, StructuralAccess)>, StructuralTypeId)],
    callee_places: &[(PlaceId, Option<(usize, StructuralAccess)>, StructuralTypeId)],
    call_arguments: &[PlaceId],
    callee_typed: bool,
    callee_safe: bool,
    native_address_arguments: Vec<NativeAddressActual>,
) -> [DescriptorMachine; 2] {
    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let call_position = (block, 0);
    let after_position = (block, 1);
    let owner =
        DescriptorInvocationOwner::Operation(semantic_vocabulary::OperationId::new(1).unwrap());
    let mut caller = private_machine(
        caller_id,
        call_position,
        after_position,
        true,
        true,
        caller_places,
    );
    caller.calls.insert(
        call_position,
        Some(vec![direct_call_invocation(
            owner,
            callee_id,
            call_arguments,
            native_address_arguments,
        )]),
    );
    caller.flow = FlatIdMap::from([
        (call_position, jump_step(after_position)),
        (after_position, DescriptorFlowStep::default()),
    ])
    .into();
    let callee = single_step_callee(
        callee_id,
        call_position,
        callee_typed,
        callee_safe,
        callee_places,
        opaque_provider_invocation(owner),
    );
    [caller, callee]
}

fn build_view_write_ceiling_caller(
    caller_id: MachineId,
    callee_id: MachineId,
    owner: DescriptorInvocationOwner,
    plain_type: StructuralTypeId,
    buffer_type: StructuralTypeId,
    buffer_access: StructuralAccess,
    view_type: StructuralTypeId,
    derivations: Vec<(DescriptorLocation, DescriptorLocation)>,
    origination: Option<DescriptorCallOrigin>,
) -> DescriptorMachine {
    let block = BlockId::new(1).unwrap();
    let initial_position = (block, 0);
    let call_position = (block, 1);
    let after_position = (block, 2);
    let shared_local = place_id(1);
    let buffer_local = place_id(2);
    let view_local = place_id(3);
    let mut caller = private_machine(
        caller_id,
        initial_position,
        after_position,
        true,
        true,
        &[
            (
                shared_local,
                Some((0, StructuralAccess::MutableBorrow)),
                plain_type,
            ),
            (buffer_local, Some((1, buffer_access)), buffer_type),
            (view_local, None, view_type),
        ],
    );
    if let Some(origin) = origination {
        caller.originations.push(
            initial_position,
            (DescriptorLocation::whole(view_local), origin),
        );
    }
    caller.calls.insert(
        call_position,
        Some(vec![direct_call_invocation(
            owner,
            callee_id,
            &[shared_local, view_local],
            Vec::new(),
        )]),
    );
    caller.flow = FlatIdMap::from([
        (
            initial_position,
            DescriptorFlowStep {
                definitions: vec![DescriptorLocation::whole(view_local)],
                derivations: derivations.clone(),
                authority_derivations: derivations,
                successors: vec![plain_flow_edge(call_position)],
                ..Default::default()
            },
        ),
        (call_position, jump_step(after_position)),
        (after_position, DescriptorFlowStep::default()),
    ])
    .into();
    caller
}

fn evaluate_view_write_ceiling(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    caller_id: MachineId,
    plain_type: StructuralTypeId,
    buffer_type: StructuralTypeId,
    view_type: StructuralTypeId,
    grant: semantic_vocabulary::StructuralDomainId,
) -> (Option<Vec<PlaceId>>, Option<Vec<PlaceId>>, bool, bool) {
    let block = BlockId::new(1).unwrap();
    let call_position = (block, 1);
    let after_position = (block, 2);
    let shared_local = place_id(1);
    let buffer_local = place_id(2);
    let view_local = place_id(3);
    use crate::descriptors::dataflow::StorageWriteTarget;
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(types, graph);
    let frame_roots = analysis.write_frame(caller_id).unwrap().map(|rows| {
        rows.into_iter()
            .filter_map(|target| match target {
                StorageWriteTarget::Storage(location) => Some(location.root),
                StorageWriteTarget::NativeAddress(_) | StorageWriteTarget::Unlocated => None,
            })
            .collect::<Vec<_>>()
    });
    let call_write_roots = analysis
        .storage_writes(caller_id, call_position)
        .unwrap()
        .map(sorted_unique_roots);
    let source = |place: PlaceId| {
        let carrier = if place == view_local {
            view_type
        } else if place == buffer_local {
            buffer_type
        } else {
            plain_type
        };
        Some(grant_membership_contract(carrier, grant))
    };
    (
        frame_roots,
        call_write_roots,
        grant_preserved_after(
            types,
            graph,
            caller_id,
            after_position,
            shared_local,
            grant,
            &source,
        ),
        grant_preserved_after(
            types,
            graph,
            caller_id,
            after_position,
            buffer_local,
            grant,
            &source,
        ),
    )
}

fn forked_history(branches: &[u64]) -> (DescriptorMachine, PayloadMembershipContract) {
    let root = PlaceId::new(1).unwrap();
    let carrier = StructuralTypeId::new(1).unwrap();
    let step = |targets: &[u64]| DescriptorFlowStep {
        successors: targets
            .iter()
            .map(|target| plain_flow_edge(position(*target)))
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
                (value_id(1), ScalarType::Boolean),
                (value_id(2), ScalarType::Boolean),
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
    let contract = requirements_contract(carrier, vec![condition(1)]);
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
                    .insert(position(3), ScalarIdList::Single(value_id(1)));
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
                StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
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
            machine
                .payload_scalar_parameters
                .insert(position(4).0, ScalarIdList::Single(value_id(3)));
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
    let contract = requirements_contract(carrier, requirements);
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
    let contract = requirements_contract(type_id(1), vec![condition(1)]);
    let original = state_with_contracts([(root, contract.clone()), (other, contract)]);
    let mut later = original.clone();
    later.publish_requirements();
    retire_scalar_instances(&mut later, &[value_id(2)]);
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
    let contract = |premise| requirements_contract(type_id(1), vec![condition(premise)]);
    let original = state_with_contracts([(root, contract(1)), (other, contract(2))]);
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
    retire_scalar_instances(&mut retired, &[value_id(1)]);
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
    use retirement::filter_private_grants;
    use terminal_psi::TerminalIdentityIndex;
    let (mut machine, mut contract) = forked_history(&[]);
    let root = machine.places[0].place;
    let scalar = crate::fixtures::structural_type(
        StructuralTypeId::new(2).unwrap(),
        TerminalIdentityIndex(2),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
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
    let grant = domain_id(1);
    contract.projected_qualifications = vec![projected_grant(
        &[StructuralPathSegment::FixedIndex(0)],
        grant,
    )];
    use retirement::GrantSource::{ExternalStore, Store, UnknownCall};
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
fn an_unexposed_local_keeps_the_grant_on_its_pointer_but_not_on_the_referent() {
    use terminal_psi::TerminalIdentityIndex;

    let (machine, mut contract) = forked_history(&[]);
    let root = machine.places[0].place;
    let scalar = crate::fixtures::structural_type(
        StructuralTypeId::new(3).unwrap(),
        TerminalIdentityIndex(3),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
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
    let grant = domain_id(1);
    let pointer = projected_grant(&[StructuralPathSegment::FixedIndex(0)], grant);
    let referent = projected_grant(
        &[
            StructuralPathSegment::FixedIndex(0),
            StructuralPathSegment::Referent,
        ],
        grant,
    );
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
    let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Boolean);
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
                retire_scalar_instances(&mut later, &[value_id(1)]);
                expected.scalar_observations.clear();
                expected.scalar_requirements.clear();
                assert!(later.shared_requirements.is_empty());
                assert_eq!(later.scalar_requirements.len(), 2);
                assert!(later.scalar_requirements.iter().all(|premise| {
                    !premise.as_ref().any_value_id(|value| value == value_id(1))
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
    retire_scalar_instances(&mut later, &[value_id(2)]);
    assert_eq!(later.scalar_requirements.len(), 2);
    assert!(
        later
            .scalar_requirements
            .iter()
            .all(|premise| { !premise.as_ref().any_value_id(|value| value == value_id(2)) })
    );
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
    retire_scalar_instances(&mut state, &[value_id(1)]);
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
    use semantic_vocabulary::AtomicCellType;

    let plain =
        affine_structural_type(1, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean));
    let atomic =
        affine_structural_type(2, StructuralTypeShape::AtomicCell(AtomicCellType::Boolean));
    let opaque = affine_structural_type(3, StructuralTypeShape::Opaque);
    let mut_ref = affine_structural_type(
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
    let grant = domain_id(1);
    let caller_id = MachineId::new(1).unwrap();
    let after_position = (BlockId::new(1).unwrap(), 1);
    let (shared_local, mutable_local, reference_parameter) =
        (place_id(1), place_id(2), place_id(3));

    let run = |shared_type: StructuralTypeId,
               callee_typed: bool,
               callee_safe: bool,
               has_native_address: bool| {
        let native_address_arguments = if has_native_address {
            vec![NativeAddressActual {
                opaque: true,
                parameter: value_id(1),
                exact: false,
                sources: Vec::new(),
                parameters: Vec::new(),
            }]
        } else {
            Vec::new()
        };
        // Callee takes a mutable-reference parameter and invokes an opaque provider,
        // so `storage_writes` returns `None` and payload history uses `direct_call_exposed_roots`.
        let graph = direct_call_two_step_graph(
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::Owned)),
                    shared_type,
                ),
                (mutable_local, Some((1, StructuralAccess::Owned)), plain.id),
                (
                    reference_parameter,
                    Some((2, StructuralAccess::Owned)),
                    mut_ref.id,
                ),
            ],
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::SharedBorrow)),
                    shared_type,
                ),
                (
                    mutable_local,
                    Some((1, StructuralAccess::MutableBorrow)),
                    plain.id,
                ),
                (
                    reference_parameter,
                    Some((2, StructuralAccess::MutableBorrow)),
                    mut_ref.id,
                ),
            ],
            &[shared_local, mutable_local, reference_parameter],
            callee_typed,
            callee_safe,
            native_address_arguments,
        );
        let source = |place: PlaceId| {
            let carrier = if place == shared_local {
                shared_type
            } else {
                plain.id
            };
            Some(grant_membership_contract(carrier, grant))
        };
        (
            grant_preserved_after(
                &types,
                &graph,
                caller_id,
                after_position,
                shared_local,
                grant,
                &source,
            ),
            grant_preserved_after(
                &types,
                &graph,
                caller_id,
                after_position,
                mutable_local,
                grant,
                &source,
            ),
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
    use semantic_vocabulary::AtomicCellType;

    let plain =
        affine_structural_type(1, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean));
    let atomic =
        affine_structural_type(2, StructuralTypeShape::AtomicCell(AtomicCellType::Boolean));
    let opaque = affine_structural_type(3, StructuralTypeShape::Opaque);
    let types = [plain.clone(), atomic.clone(), opaque.clone()];
    let grant = domain_id(1);

    let caller_id = MachineId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let call_position = (block, 0);
    let after_position = (block, 1);
    let (shared_local, mutable_local) = (place_id(1), place_id(2));

    let run = |shared_type: StructuralTypeId, callee_typed: bool, callee_safe: bool| {
        // Callee has only plain-owned writable params and an opaque provider call,
        // exercising `append_callee_parameter_write_ceiling`.
        let graph = direct_call_two_step_graph(
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::Owned)),
                    shared_type,
                ),
                (mutable_local, Some((1, StructuralAccess::Owned)), plain.id),
            ],
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::SharedBorrow)),
                    shared_type,
                ),
                (
                    mutable_local,
                    Some((1, StructuralAccess::MutableBorrow)),
                    plain.id,
                ),
            ],
            &[shared_local, mutable_local],
            callee_typed,
            callee_safe,
            Vec::new(),
        );
        let mut analysis = DescriptorAnalysis::new(&types, &graph);
        let writes = analysis.storage_writes(caller_id, call_position).unwrap();
        let source = |place: PlaceId| {
            let carrier = if place == shared_local {
                shared_type
            } else {
                plain.id
            };
            Some(grant_membership_contract(carrier, grant))
        };
        (
            writes.map(|rows| {
                rows.into_iter()
                    .map(|location| location.root)
                    .collect::<Vec<_>>()
            }),
            grant_preserved_after(
                &types,
                &graph,
                caller_id,
                after_position,
                shared_local,
                grant,
                &source,
            ),
            grant_preserved_after(
                &types,
                &graph,
                caller_id,
                after_position,
                mutable_local,
                grant,
                &source,
            ),
        )
    };

    // Immutable shared borrow is excluded from parameter write ceiling; mutable param is included.
    assert_eq!(
        run(plain.id, true, true),
        (Some(vec![mutable_local]), true, false)
    );
    // Inline interior mutability (AtomicCell) must be included in the parameter write ceiling.
    assert_eq!(
        run(atomic.id, true, true),
        (Some(vec![shared_local, mutable_local]), false, false)
    );
    // Unbounded shared mutation (Opaque), untyped callee, and native write reach fail closed.
    assert_eq!(run(opaque.id, true, true), (None, false, false));
    assert_eq!(run(plain.id, false, true), (None, false, false));
    assert_eq!(run(plain.id, true, false), (None, false, false));
}

#[test]
fn callee_parameter_write_ceiling_resolves_view_and_byte_sequence_parameters() {
    use semantic_vocabulary::{OperationId, StructuralDomainId};
    use terminal_psi::ByteSequenceCarrier;

    let plain =
        affine_structural_type(1, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean));
    let mutable_bytes = affine_structural_type(
        2,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    );
    let shared_bytes = affine_structural_type(
        3,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
    );
    let plain_element_view = affine_structural_type(
        4,
        StructuralTypeShape::ElementView {
            element: plain.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let nested_view_element = affine_structural_type(
        5,
        StructuralTypeShape::ElementView {
            element: plain_element_view.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let buffer_array = affine_structural_type(
        6,
        StructuralTypeShape::FixedArray {
            element: plain.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let types = [
        plain.clone(),
        mutable_bytes.clone(),
        shared_bytes.clone(),
        plain_element_view.clone(),
        nested_view_element.clone(),
        buffer_array.clone(),
    ];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let initial_position = (BlockId::new(1).unwrap(), 0);
    let shared_local = place_id(1);
    let buffer_local = place_id(2);
    let view_local = place_id(3);
    let owner = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());

    let run = |view_type: StructuralTypeId,
               parameter_access: StructuralAccess,
               bind_view_origin: bool| {
        let derivations = if bind_view_origin {
            vec![(
                DescriptorLocation::whole(buffer_local),
                DescriptorLocation::whole(view_local),
            )]
        } else {
            Vec::new()
        };
        let caller = build_view_write_ceiling_caller(
            caller_id,
            callee_id,
            owner,
            plain.id,
            buffer_array.id,
            StructuralAccess::Owned,
            view_type,
            derivations,
            None,
        );
        let callee = single_step_callee(
            callee_id,
            initial_position,
            true,
            true,
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::SharedBorrow)),
                    plain.id,
                ),
                (buffer_local, Some((1, parameter_access)), view_type),
            ],
            opaque_provider_invocation(owner),
        );

        let graph = [caller, callee];
        let (_, write_roots, shared_kept, buffer_kept) = evaluate_view_write_ceiling(
            &types,
            &graph,
            caller_id,
            plain.id,
            buffer_array.id,
            view_type,
            grant,
        );
        (write_roots, shared_kept, buffer_kept)
    };

    // Mutable borrowed byte slice resolves to its backing buffer and view slot, sparing unrelated shared borrows.
    assert_eq!(
        run(mutable_bytes.id, StructuralAccess::MutableBorrow, true),
        (Some(vec![buffer_local, view_local]), true, false)
    );
    // Mutable ElementView with plain-owned element resolves to its backing buffer and view slot.
    assert_eq!(
        run(plain_element_view.id, StructuralAccess::MutableBorrow, true),
        (Some(vec![buffer_local, view_local]), true, false)
    );
    // Owned read-only byte slice adds no write targets, preserving both shared and buffer grants.
    assert_eq!(
        run(shared_bytes.id, StructuralAccess::Owned, true),
        (Some(Vec::new()), true, true)
    );
    // Negative twin: ElementView over a non-plain-owned element (nested view) fails closed.
    assert_eq!(
        run(
            nested_view_element.id,
            StructuralAccess::MutableBorrow,
            true
        ),
        (None, false, false)
    );
    // Negative twin: unresolved view origin fails closed, retiring exposed `shared_local`
    // while leaving unexposed `buffer_local` intact.
    assert_eq!(
        run(mutable_bytes.id, StructuralAccess::MutableBorrow, false),
        (None, false, true)
    );
}

#[test]
fn resident_extent_view_write_targets_preserve_caller_write_frame_and_fail_closed() {
    use semantic_vocabulary::{OperationId, StructuralDomainId};
    use terminal_psi::ByteSequenceCarrier;

    let plain =
        affine_structural_type(1, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean));
    let mutable_bytes = affine_structural_type(
        2,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
    );
    let plain_element_view = affine_structural_type(
        3,
        StructuralTypeShape::ElementView {
            element: plain.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let buffer_array = affine_structural_type(
        4,
        StructuralTypeShape::FixedArray {
            element: plain.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let types = [
        plain.clone(),
        mutable_bytes.clone(),
        plain_element_view.clone(),
        buffer_array.clone(),
    ];
    let grant = StructuralDomainId::new(1).unwrap();

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let initial_position = (BlockId::new(1).unwrap(), 0);
    let shared_local = place_id(1);
    let buffer_local = place_id(2);
    let view_local = place_id(3);
    let operation_identifier = OperationId::new(1).unwrap();
    let owner = DescriptorInvocationOwner::Operation(operation_identifier);

    #[derive(Clone, Copy)]
    enum ViewOriginMode {
        ResidentAccessFormation,
        NonResidentAccessFormation,
        LocalBufferArray,
        Unresolved,
    }

    let run = |view_type: StructuralTypeId, mode: ViewOriginMode| {
        let access_origin = |resident: bool| DescriptorCallOrigin::AccessFormation {
            machine: caller_id,
            operation: operation_identifier,
            place: view_local,
            carrier: plain.id,
            projection: if resident {
                Projection::new(&[]).into_resident_extent_view()
            } else {
                Projection::new(&[])
            },
        };
        let (derivations, origination) = match mode {
            ViewOriginMode::ResidentAccessFormation => (Vec::new(), Some(access_origin(true))),
            ViewOriginMode::NonResidentAccessFormation => (Vec::new(), Some(access_origin(false))),
            ViewOriginMode::LocalBufferArray => (
                vec![(
                    DescriptorLocation::whole(buffer_local),
                    DescriptorLocation::whole(view_local),
                )],
                None,
            ),
            ViewOriginMode::Unresolved => (Vec::new(), None),
        };
        let caller = build_view_write_ceiling_caller(
            caller_id,
            callee_id,
            owner,
            plain.id,
            buffer_array.id,
            StructuralAccess::MutableBorrow,
            view_type,
            derivations,
            origination,
        );

        // Recursive helper: self-call falls back to `append_callee_parameter_write_ceiling`,
        // publishing `p1.AnyElement` in its internal write frame so the caller resolves the
        // view through `append_element_view_write_targets` / `append_byte_sequence_write_targets`.
        let callee = single_step_callee(
            callee_id,
            initial_position,
            true,
            true,
            &[
                (
                    shared_local,
                    Some((0, StructuralAccess::SharedBorrow)),
                    plain.id,
                ),
                (buffer_local, Some((1, StructuralAccess::Owned)), view_type),
            ],
            direct_call_invocation(owner, callee_id, &[shared_local, buffer_local], Vec::new()),
        );

        let graph = [caller, callee];
        evaluate_view_write_ceiling(
            &types,
            &graph,
            caller_id,
            plain.id,
            buffer_array.id,
            view_type,
            grant,
        )
    };

    // Positive twin 1: resident-extent ElementView writes external memory only, preserving
    // an empty caller write frame and all unrelated Omega storage grants.
    assert_eq!(
        run(
            plain_element_view.id,
            ViewOriginMode::ResidentAccessFormation
        ),
        (Some(Vec::new()), Some(Vec::new()), true, true)
    );
    // Positive twin 2: resident-extent ByteSequence formed via AccessFormation resolves cleanly.
    assert_eq!(
        run(mutable_bytes.id, ViewOriginMode::ResidentAccessFormation),
        (Some(Vec::new()), Some(Vec::new()), true, true)
    );
    // Negative twin 1: ElementView backed by ordinary Omega array storage must record the write
    // and invalidate `buffer_local` while sparing unrelated `shared_local`.
    assert_eq!(
        run(plain_element_view.id, ViewOriginMode::LocalBufferArray),
        (
            Some(vec![buffer_local]),
            Some(vec![buffer_local]),
            true,
            false
        )
    );
    assert_eq!(
        run(mutable_bytes.id, ViewOriginMode::LocalBufferArray),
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
            plain_element_view.id,
            ViewOriginMode::NonResidentAccessFormation
        ),
        (None, None, false, false)
    );
    assert_eq!(
        run(mutable_bytes.id, ViewOriginMode::NonResidentAccessFormation),
        (None, None, false, false)
    );
    // Negative twin 3: unresolved view origin fails closed.
    assert_eq!(
        run(plain_element_view.id, ViewOriginMode::Unresolved),
        (None, None, false, false)
    );
}
