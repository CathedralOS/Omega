// Unit tests for engine state snapshots, alias tracking, storage resolution,
// call substitution, write frames, and cleanup sequencing.

use super::state::RootStorage;
use super::*;
use crate::descriptor_lifetimes::DescriptorSteps;
use std::collections::{BTreeMap, BTreeSet};

fn location(number: u64) -> DescriptorLocation {
    DescriptorLocation::whole(PlaceId::new(number).unwrap())
}

#[test]
fn multiple_writes_find_indirect_aliases_and_preserve_sibling_snapshots() {
    let root = location(1);
    let child = |base: &DescriptorLocation, index| {
        let mut child = base.clone();
        child.path.push(DescriptorPathSegment::FixedIndex(index));
        child
    };
    let field = child(&root, 1);
    let nested = child(&field, 0);
    let sibling = child(&root, 2);
    let indirect = location(2);
    let written = vec![nested.clone(), field.clone(), location(3)];
    let mut slots = Slots {
        alias_index: Some(AliasIndex {
            independent: super::state::IndependentRoots::from_sorted(vec![
                (root.root, RootStorage::DirectFields),
                (location(3).root, RootStorage::DirectFields),
            ]),
            indirect: Arc::default(),
        }),
        ..Default::default()
    };
    for key in [&root, &field, &nested, &sibling, &indirect] {
        slots.insert(key.clone(), None);
    }
    let resolve = |key: &DescriptorLocation| {
        Some(if key == &indirect {
            nested.clone()
        } else {
            key.clone()
        })
    };
    let expected: Vec<_> = slots
        .keys()
        .filter(|key| {
            written
                .iter()
                .any(|prefix| prefix.contains(&resolve(key).unwrap()))
        })
        .cloned()
        .collect();
    assert_eq!(slots.aliases(&written, resolve), expected);
    let cached_indirect: Vec<_> = slots
        .indirect_keys()
        .unwrap()
        .filter_map(|key| resolve(key).map(|coordinate| (key, coordinate)))
        .collect();
    for definitions in [written.as_slice(), std::slice::from_ref(&field)] {
        let mut via_cached = definitions.to_vec();
        slots.push_direct_and_cached_aliases(definitions, &cached_indirect, &mut via_cached);
        via_cached.sort_unstable();
        via_cached.dedup();
        let mut via_aliases = definitions.to_vec();
        via_aliases.extend(slots.aliases(definitions, resolve));
        via_aliases.sort_unstable();
        via_aliases.dedup();
        assert_eq!(via_cached, via_aliases);
    }
    let before = slots.clone();
    slots.replace_subtree(field.clone(), Some(OriginSet::new()));
    assert!(slots.get(&nested).is_none());
    assert_eq!(before.get(&nested), Some(&None));
    assert_eq!(slots.get(&sibling), Some(&None));
}

#[test]
fn completed_position_maps_share_ownership_preserve_snapshots_and_failure_fences() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, ScalarType};
    use terminal_psi::TerminalIdentityIndex;

    let id = MachineId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let positions = [(block, 0), (block, 1), (block, 2)];
    let parameter = location(1);
    let replacement_parameter = location(2);
    let scalar = StructuralTypeId::new(1).unwrap();
    let carrier = StructuralTypeId::new(2).unwrap();
    let collection = StructuralTypeId::new(3).unwrap();
    let element = StructuralTypeId::new(4).unwrap();
    let referent = crate::fixtures::structural_type(
        scalar,
        TerminalIdentityIndex(1),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
    );
    let reference = StructuralTypeDeclaration {
        id: carrier,
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: collection,
            access: StructuralAccess::SharedBorrow,
        },
        ..referent.clone()
    };
    let pointer = StructuralTypeDeclaration {
        id: element,
        identity: TerminalIdentityIndex(4),
        shape: StructuralTypeShape::Reference {
            referent: scalar,
            access: StructuralAccess::SharedBorrow,
        },
        ..reference.clone()
    };
    let array = StructuralTypeDeclaration {
        id: collection,
        identity: TerminalIdentityIndex(3),
        shape: StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
        ..reference.clone()
    };
    let rows = StructuralTypeId::new(5).unwrap();
    let holder = location(3);
    let nested = StructuralTypeDeclaration {
        id: rows,
        identity: TerminalIdentityIndex(5),
        shape: StructuralTypeShape::FixedArray {
            element: collection,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
        ..reference.clone()
    };
    let types = vec![referent, reference, array, pointer, nested];
    let mut flow = FlatIdMap::new();
    for (index, position) in positions.iter().copied().enumerate() {
        let mut step = DescriptorFlowStep::default();
        if let Some(&target) = positions.get(index + 1) {
            step.successors.push(DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::from([]),
                effects: Vec::new(),
                edge: None,
                definitions: Vec::new(),
                target,
                parameters: Vec::new(),
                bindings: Vec::new(),
            });
        }
        if index == 0 {
            step.definitions.push(parameter.clone());
        }
        flow.insert(position, step);
    }
    let machine = |id| DescriptorMachine {
        places: vec![
            DescriptorPlace::parameter(parameter.root, 0, StructuralAccess::Owned, carrier),
            DescriptorPlace::parameter(
                replacement_parameter.root,
                1,
                StructuralAccess::Owned,
                carrier,
            ),
            DescriptorPlace::parameter(holder.root, 2, StructuralAccess::Owned, rows),
        ],
        place_types: crate::descriptors::descriptor_results::FlatIdMap::from([
            (parameter.root, carrier),
            (replacement_parameter.root, carrier),
            (holder.root, rows),
        ]),
        flow: flow.clone().into(),
        normal_exits: vec![positions[2]],
        ..DescriptorMachine::empty(id, positions[0])
    };
    let mut graph = vec![machine(id)];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    let completed = dataflow.states(id, 0).unwrap();
    assert_eq!(completed.keys().copied().collect::<Vec<_>>(), positions);
    let original = Some(OriginSet::from([Origin::Incoming(parameter.clone())]));
    assert_eq!(
        completed[&positions[0]].slots.get(&parameter),
        Some(&original)
    );
    assert_eq!(completed[&positions[1]].slots.get(&parameter), Some(&None));
    assert!(Arc::ptr_eq(
        &completed,
        &dataflow.snapshots[&id].ready().unwrap().before
    ));
    assert!(Arc::ptr_eq(&completed, &dataflow.states(id, 0).unwrap()));
    assert!(Arc::ptr_eq(&completed, &dataflow.states(id, 128).unwrap()));
    dataflow.prepare_states(id).unwrap();
    let mut edited = completed[&positions[0]].clone();
    edited.slots_mut().insert(parameter.clone(), None);
    assert_eq!(
        completed[&positions[0]].slots.get(&parameter),
        Some(&original)
    );
    assert_eq!(edited.slots.get(&parameter), Some(&None));

    let mut ancestor = parameter.clone();
    ancestor.path.push(DescriptorPathSegment::Referent);
    let mut leaf = ancestor.clone();
    leaf.path.push(DescriptorPathSegment::FixedIndex(0));
    let query = DescriptorContentsQuery::from_location(&leaf);
    let mut current = completed[&positions[0]].clone();
    let observed = dataflow.read(&graph[0], &current, &leaf);
    assert!(observed.is_some());
    assert_eq!(
        dataflow.read_contents(&graph[0], &current, &query),
        observed
    );
    current.slots_mut().insert(ancestor, None);
    assert!(dataflow.read(&graph[0], &current, &leaf).is_none());
    assert!(
        dataflow
            .read_contents(&graph[0], &current, &query)
            .is_none()
    );
    let mut replacement_leaf = leaf.clone();
    replacement_leaf.root = replacement_parameter.root;
    let replacement = dataflow.read(&graph[0], &current, &replacement_leaf);
    assert!(replacement.is_some());
    assert_ne!(replacement, observed);
    current
        .slots_mut()
        .insert(leaf.clone(), replacement.clone());
    assert_eq!(dataflow.read(&graph[0], &current, &leaf), replacement);
    assert_eq!(
        dataflow.read_contents(&graph[0], &current, &query),
        replacement
    );

    let mut vacant = completed[&positions[0]].clone();
    vacant.slots_mut().insert(leaf.clone(), None);
    assert!(vacant.contents_path_invalidated(&query));
    assert!(!dataflow.contents_address_hidden(&graph[0], &vacant, &query));
    assert!(
        dataflow
            .contents_targets(&graph[0], &vacant, &query)
            .is_some_and(|targets| !targets.is_empty())
    );
    assert!(dataflow.read_contents(&graph[0], &vacant, &query).is_none());
    let mut ancestor_query = query.clone();
    ancestor_query.steps.pop();
    let mut below = ancestor_query.clone();
    below.steps.push(DescriptorContentsStep::Address(
        DescriptorPathSegment::FixedIndex(0),
    ));
    let mut hidden = completed[&positions[0]].clone();
    hidden.slots_mut().insert(
        DescriptorLocation {
            root: ancestor_query.root,
            path: ancestor_query
                .steps
                .iter()
                .map(|step| match step {
                    DescriptorContentsStep::Address(segment) => *segment,
                    DescriptorContentsStep::Element { .. } => unreachable!(),
                })
                .collect(),
        },
        None,
    );
    assert!(hidden.contents_path_invalidated(&below));
    assert!(dataflow.contents_address_hidden(&graph[0], &hidden, &below));
    assert!(
        dataflow
            .contents_targets(&graph[0], &hidden, &below)
            .is_none()
    );

    // A moved-out aggregate keeps its parts in place: the row is
    // unknown, yet a store still finds the cell inside it, while a
    // read of that cell stays unknown.
    let mut row = holder.clone();
    row.path.push(DescriptorPathSegment::FixedIndex(0));
    let mut cell = row.clone();
    cell.path.push(DescriptorPathSegment::FixedIndex(0));
    let cell_query = DescriptorContentsQuery::from_location(&cell);
    let mut moved = completed[&positions[0]].clone();
    moved.slots_mut().insert(row, None);
    moved.slots_mut().insert(cell.clone(), None);
    assert!(moved.contents_path_invalidated(&cell_query));
    assert!(!dataflow.contents_address_hidden(&graph[0], &moved, &cell_query));
    assert_eq!(
        dataflow.contents_targets(&graph[0], &moved, &cell_query),
        Some(vec![DescriptorPayloadTarget::current(cell)])
    );
    assert!(
        dataflow
            .read_contents(&graph[0], &moved, &cell_query)
            .is_none()
    );
    // Storage identity survives a loss of readable contents. Repeated
    // queries must agree with direct analysis at each completed cut.
    fn send_and_sync<T: Send + Sync>() {}
    send_and_sync::<DescriptorAnalysis<'_>>();
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    let original_backing = analysis.location(id, positions[0], &leaf);
    assert!(original_backing.is_some());
    for position in positions[..2].iter().copied() {
        assert_eq!(
            analysis.location(id, position, &leaf),
            dataflow.canonical_storage(&graph[0], &completed[&position], &leaf, None)
        );
    }
    assert_eq!(analysis.location(id, positions[1], &leaf), original_backing);
    assert_eq!(analysis.location(id, positions[0], &leaf), original_backing);
    assert_eq!(analysis.location(id, positions[1], &leaf), original_backing);
    let foreign = location(u64::MAX);
    assert_eq!(analysis.location(id, positions[0], &foreign), None);
    assert_eq!(analysis.location(id, positions[0], &foreign), None);
    drop(analysis);

    drop(dataflow);

    // Replacing the reference really changes the later address. A
    // cached query at either cut must not overwrite the other cut.
    graph[0]
        .flow
        .get_mut(&positions[0])
        .unwrap()
        .derivations
        .push((replacement_parameter.clone(), parameter.clone()));
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    assert_eq!(
        analysis.location(id, positions[1], &leaf),
        Some(replacement_leaf.clone())
    );
    assert_eq!(analysis.location(id, positions[0], &leaf), original_backing);
    assert_eq!(
        analysis.location(id, positions[1], &leaf),
        Some(replacement_leaf)
    );
    drop(analysis);
    graph[0]
        .flow
        .get_mut(&positions[0])
        .unwrap()
        .derivations
        .clear();

    let mut limited =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    assert!(limited.states(id, 128).is_none());
    let limited_error = limited.prepare_states_checked(id).unwrap_err();
    assert_eq!(limited_error.machine(), id);
    assert_eq!(
        limited_error.detail(),
        Some("descriptor state preparation reached its depth bound")
    );
    assert!(limited.states(id, 0).is_none());
    assert_eq!(limited.prepare_states_checked(id), Err(limited_error));
    drop(limited);
    graph[0]
        .flow
        .insert((block, 99), DescriptorFlowStep::default());
    let mut unavailable =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    assert!(unavailable.states(id, 0).is_none());
    let graph_error = unavailable.prepare_states_checked(id).unwrap_err();
    assert_eq!(graph_error.machine(), id);
    assert_eq!(
        graph_error.detail(),
        Some("descriptor case graph or invocation owners are incomplete")
    );
    // The same IDs in another graph have their own preparation and
    // cannot borrow a successful query from the earlier analysis.
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    assert_eq!(analysis.location(id, positions[0], &leaf), None);
    assert_eq!(analysis.location(id, positions[0], &leaf), None);
    assert_eq!(completed.len(), 3);
    assert_eq!(
        completed[&positions[0]].slots.get(&parameter),
        Some(&original)
    );
    drop(analysis);
    drop(unavailable);
    graph[0].flow.remove(&(block, 99));
    graph[0].returns = Some(vec![(positions[2], replacement_parameter.clone())]);
    let caller = MachineId::new(2).unwrap();
    let mut outer = machine(caller);
    let sources = vec![
        parameter.clone(),
        replacement_parameter.clone(),
        holder.clone(),
    ];
    let argument_contents = sources
        .iter()
        .map(|argument| Some(DescriptorContentsQuery::from_location(argument)))
        .collect();
    outer.calls.insert(
        positions[0],
        Some(vec![DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
            target: DescriptorInvocationTarget::Machine(id),
            arguments: sources.into_iter().map(Some).collect(),
            argument_contents,
            result: None,
        }]),
    );
    graph.push(outer);
    let mut complete = DescriptorAnalysis::with_reference_slots(&types, &graph);
    let mut local = complete.flow_arc(caller).unwrap();
    let shared = complete.flow_arc(caller).unwrap();
    assert!(std::sync::Arc::ptr_eq(&local, &shared));
    assert!(!shared.is_empty());
    let original = shared[&positions[0]].may_escape;
    std::sync::Arc::make_mut(&mut local)
        .get_mut(&positions[0])
        .unwrap()
        .may_escape = !original;
    assert_eq!(
        complete.flow_arc(caller).unwrap()[&positions[0]].may_escape,
        original
    );
    drop(complete);

    graph[0]
        .flow
        .get_mut(&positions[0])
        .unwrap()
        .consumed
        .push(replacement_parameter.clone());
    let inner_error = DescriptorGraphError::IncompleteMachine {
        machine: id,
        position: Some(positions[0]),
        successor: None,
        detail: Some("descriptor storage transfer cannot be reconstructed"),
    };
    let mut nested = DescriptorAnalysis::with_reference_slots(&types, &graph);
    // Returning a reference requires the callee's complete summary.
    // Its consumed parameter now lacks the retirement definition;
    // preserve that inner failure when the outer call asks again.
    assert_eq!(nested.flow_arc(caller).err().unwrap(), inner_error);
    assert_eq!(nested.flow_arc(caller).err().unwrap(), inner_error);
    let mut preparing =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    preparing
        .snapshots
        .insert(caller, PreparedStateCache::Preparing);
    assert!(preparing.states(caller, 0).is_none());
    let error = preparing.prepare_states_checked(caller).unwrap_err();
    assert_eq!(error.machine(), caller);
    assert_eq!(
        error.detail(),
        Some("descriptor state preparation is recursively in progress")
    );
}

#[test]
fn replacement_preserves_both_maps_in_pre_write_snapshot() {
    let slot = location(1);
    let query = DescriptorContentsQuery {
        root: slot.root,
        steps: Vec::new(),
    };
    let old = Some(OriginSet::from([Origin::Storage(location(2))]));
    let new = Some(OriginSet::from([Origin::Storage(location(3))]));
    let mut before = State::default();
    before.slots_mut().insert(slot.clone(), old.clone());
    before.contents_mut().insert(query.clone(), old.clone());
    let mut after = before.clone();
    DescriptorDataflow::install_contents(
        &mut after,
        vec![
            (DescriptorPayloadTarget::current(slot.clone()), new.clone()),
            (
                DescriptorPayloadTarget::Incoming(query.clone()),
                new.clone(),
            ),
        ],
    );
    after.contents_invalidated = true;
    assert_eq!(before.slots.get(&slot), Some(&old));
    assert_eq!(before.contents.get(&query), Some(&old));
    assert!(!before.contents_invalidated);
    assert_eq!(after.slots.get(&slot), Some(&new));
    assert_eq!(after.contents.get(&query), Some(&new));
}

#[test]
fn equal_input_states_still_materialize_incoming_contents_at_join() {
    let query = DescriptorContentsQuery {
        root: location(1).root,
        steps: Vec::new(),
    };
    let original = OriginSet::from([Origin::Storage(location(2))]);
    let mut before = State::default();
    before
        .contents_mut()
        .insert(query.clone(), Some(original.clone()));
    let mut joined = before.clone();
    assert!(merge_state(std::iter::empty(), &mut joined, &before));
    let mut expected = original.clone();
    expected.insert(Origin::IncomingContents(
        query.clone(),
        Projection::new(&[]),
    ));
    assert_eq!(joined.contents.get(&query), Some(&Some(expected)));
    assert_eq!(before.contents.get(&query), Some(&Some(original)));
    assert!(!merge_state(std::iter::empty(), &mut joined, &before));
}

#[test]
fn borrowed_contents_prefixes_distinguish_the_leaf_on_flat_and_chunked_pages() {
    for sibling_count in [0, 48] {
        let mut state = State::default();
        for index in 0..sibling_count {
            let mut sibling = location(1);
            sibling.path.push(DescriptorPathSegment::FixedIndex(index));
            state.slots_mut().insert(sibling, None);
        }
        let mut parent = location(1);
        parent.path = vec![DescriptorPathSegment::FixedIndex(24); 64];
        parent.path.push(DescriptorPathSegment::Referent);
        let mut leaf = parent.clone();
        leaf.path.push(DescriptorPathSegment::FixedIndex(5));
        let query = DescriptorContentsQuery::from_location(&leaf);
        let known = Some(OriginSet::singleton(Origin::Incoming(location(2))));
        let mut first = parent.clone();
        first.path.truncate(1);
        state.slots_mut().insert(first, known.clone());
        state.slots_mut().insert(parent.clone(), None);
        assert!(!state.slots.has_unknown_ancestor(&parent));
        assert!(state.slots.has_unknown_ancestor(&leaf));
        assert!(!state.any_unknown_prefix(&query, 64, |_, _| true));
        assert!(state.any_unknown_prefix(&query, 65, |depth, referent| depth == 65 && referent));
        assert!(state.contents_path_invalidated(&query));
        assert!(!state.leaf_known(&query));

        state.slots_mut().insert(leaf.clone(), known.clone());
        assert!(state.leaf_known(&query));
        assert!(!state.contents_path_invalidated(&query));
        let mut dynamic = query.clone();
        dynamic.steps[63] = DescriptorContentsStep::any_element(StructuralTypeId::new(1).unwrap());
        assert!(!state.leaf_known(&dynamic));
        assert!(state.contents_path_invalidated(&dynamic));
        assert!(!state.any_unknown_prefix(&dynamic, 64, |_, _| true));
        assert!(state.any_unknown_prefix(&dynamic, 65, |_, referent| referent));

        state.slots_mut().insert(parent, known);
        assert!(!state.contents_path_invalidated(&dynamic));
        state.slots_mut().insert(leaf.clone(), None);
        assert!(!state.slots.has_unknown_ancestor(&leaf));
        assert!(state.contents_path_invalidated(&query));
        assert!(
            state.any_unknown_prefix(&query, usize::MAX, |depth, referent| depth == 66
                && !referent)
        );
    }
}

#[test]
fn owned_resolutions_reuse_only_the_local_path() {
    let mut local = location(1);
    local.path.push(DescriptorPathSegment::FixedIndex(7));
    for resolution in [
        StorageResolution::Unique(local.clone()),
        StorageResolution::CapturedEntry {
            location: local.clone(),
            entry: location(2),
        },
        StorageResolution::OpaqueLocation(local.clone(), "opaque"),
    ] {
        let original = resolution.local_coordinate().unwrap().path.as_ptr();
        let moved = resolution.into_local_coordinate().unwrap();
        assert_eq!(moved, local);
        assert_eq!(moved.path.as_ptr(), original);
    }

    let argument = |source| DescriptorCallOrigin::Argument {
        source: location(source).root,
        projection: Projection::new(&[]),
    };
    for resolution in [
        StorageResolution::Projected(argument(1)),
        StorageResolution::OpaqueProjection(argument(1), "opaque"),
        StorageResolution::Alternatives(vec![argument(1), argument(2)]),
        StorageResolution::OpaqueAlternatives(vec![argument(1), argument(2)], "opaque"),
    ] {
        assert!(resolution.local_coordinate().is_none());
        assert!(resolution.into_local_coordinate().is_none());
    }
}

#[test]
fn slot_coordinates_move_the_local_path_or_the_projected_carrier() {
    let mut local = location(1);
    local.path.push(DescriptorPathSegment::FixedIndex(5));
    let mut carrier = location(2);
    carrier.path.push(DescriptorPathSegment::Referent);
    for resolution in [
        StorageResolution::Unique(local.clone()),
        StorageResolution::CapturedEntry {
            location: local.clone(),
            entry: location(3),
        },
        StorageResolution::OpaqueLocation(local.clone(), "opaque"),
    ] {
        let original = resolution.local_coordinate().unwrap().path.as_ptr();
        let slot = resolution.into_slot_coordinate(carrier.clone()).unwrap();
        assert_eq!(slot, local);
        assert_eq!(slot.path.as_ptr(), original);
    }
    let argument = |source| DescriptorCallOrigin::Argument {
        source: location(source).root,
        projection: Projection::new(&[]),
    };
    for resolution in [
        StorageResolution::Projected(argument(1)),
        StorageResolution::OpaqueProjection(argument(1), "opaque"),
    ] {
        let input = carrier.clone();
        let original = input.path.as_ptr();
        let slot = resolution.into_slot_coordinate(input).unwrap();
        assert_eq!(slot, carrier);
        assert_eq!(slot.path.as_ptr(), original);
    }
    for resolution in [
        StorageResolution::Alternatives(vec![argument(1), argument(2)]),
        StorageResolution::OpaqueAlternatives(vec![argument(1), argument(2)], "opaque"),
    ] {
        assert!(resolution.into_slot_coordinate(carrier.clone()).is_none());
    }
}

#[test]
fn initial_alias_lookup_handles_out_of_order_places() {
    let scalar = scalar_type(1);
    let array = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: scalar.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        ..scalar_type(2)
    };
    let reference = reference_type(3, scalar.id, StructuralAccess::SharedBorrow);
    let places = [3, 1, 4, 2].map(|number| DescriptorPlace {
        producer: None,
        place: location(number).root,
        definition: if number == 4 {
            DescriptorDefinition::Arrival {
                access: StructuralAccess::SharedBorrow,
            }
        } else {
            DescriptorDefinition::Local
        },
    });
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        places.into(),
        BTreeMap::from([
            (location(1).root, reference.id),
            (location(2).root, scalar.id),
            (location(3).root, array.id),
            (location(4).root, scalar.id),
        ]),
        BTreeSet::new(),
    );
    let types = [scalar, array, reference];
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let state = dataflow.initial(&machine).unwrap();
    let slots = &state.slots;
    assert!(slots.is_direct_storage(&location(3)));
    assert!(slots.is_direct_storage(&location(1)));
    assert!(slots.is_direct_storage(&location(2)));
    assert!(!slots.is_direct_storage(&location(4)));
    let mut element = location(3);
    element.path.push(DescriptorPathSegment::FixedIndex(1));
    assert!(slots.is_direct_storage(&element));
    let mut referent = location(1);
    referent.path.push(DescriptorPathSegment::Referent);
    assert!(!slots.is_direct_storage(&referent));
}

#[test]
fn canonical_storage_borrows_direct_paths_and_owns_resolved_coordinates() {
    let root = location(1);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![DescriptorPlace::local(root.root)],
        BTreeMap::from([(root.root, StructuralTypeId::new(1).unwrap())]),
        BTreeSet::new(),
    );
    let types = [scalar_type(1)];
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let mut state = State::default();
    assert!(matches!(
        dataflow.canonical_storage_cow(&machine, &state, &root, None),
        Some(std::borrow::Cow::Owned(resolved)) if resolved == root
    ));
    state.slots_mut().alias_index = Some(AliasIndex {
        independent: super::state::IndependentRoots::from_sorted(vec![(
            root.root,
            RootStorage::DirectFields,
        )]),
        indirect: Arc::default(),
    });
    let mut child = root;
    child.path.push(DescriptorPathSegment::FixedIndex(7));
    assert!(matches!(
        dataflow.canonical_storage_cow(&machine, &state, &child, None),
        Some(std::borrow::Cow::Borrowed(resolved)) if std::ptr::eq(resolved, &child)
    ));
    assert_eq!(
        dataflow.canonical_storage(&machine, &state, &child, None),
        Some(child)
    );
}

#[test]
fn access_reads_stop_at_the_nearest_stored_slot_even_when_unknown() {
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        Vec::new(),
        BTreeMap::new(),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &[],
        std::slice::from_ref(&machine),
        DescriptorSlotKind::AccessOrigins,
    );
    let root = location(1);
    let mut parent = root.clone();
    parent.path.push(DescriptorPathSegment::FixedIndex(2));
    let mut leaf = parent.clone();
    leaf.path.push(DescriptorPathSegment::FixedIndex(3));
    let mut state = State::default();
    state.slots_mut().alias_index = Some(AliasIndex {
        independent: super::state::IndependentRoots::from_sorted(vec![(
            root.root,
            RootStorage::DirectFields,
        )]),
        indirect: Arc::default(),
    });
    let incoming = |source| Some(OriginSet::singleton(Origin::Incoming(location(source))));
    let read = |state: &State| dataflow.read(&machine, state, &leaf);
    assert_eq!(read(&state), None);
    state.slots_mut().insert(root.clone(), incoming(5));
    assert_eq!(read(&state), incoming(5));
    state.slots_mut().insert(parent.clone(), incoming(6));
    assert_eq!(read(&state), incoming(6));
    state.slots_mut().insert(parent.clone(), None);
    assert_eq!(read(&state), None);
    state.slots_mut().insert(leaf.clone(), incoming(7));
    assert_eq!(read(&state), incoming(7));
    state.slots_mut().insert(parent, incoming(6));
    state.slots_mut().insert(leaf.clone(), None);
    assert_eq!(read(&state), None);
    state.slots_mut().insert(
        root,
        Some(OriginSet::singleton(Origin::Storage(location(9)))),
    );
    assert_eq!(read(&state), None);
}

#[test]
fn ordered_slot_join_preserves_absence_unknown_and_captured_origins() {
    let variants = [
        None,
        Some(None),
        Some(Some(OriginSet::new())),
        Some(Some(OriginSet::from([Origin::Storage(location(8))]))),
        Some(Some(OriginSet::from([Origin::Storage(location(9))]))),
        Some(Some(OriginSet::from([
            Origin::Storage(location(8)),
            Origin::Storage(location(9)),
        ]))),
        Some(Some(OriginSet::from([
            Origin::Storage(location(9)),
            Origin::Storage(location(10)),
        ]))),
    ];
    for left in &variants {
        for right in &variants {
            for (left_invalid, right_invalid) in
                [(false, false), (false, true), (true, false), (true, true)]
            {
                let mut before = State::default();
                let mut incoming = State::default();
                let mut descendant = location(3);
                descendant.path.push(DescriptorPathSegment::FixedIndex(2));
                for (key, value) in [
                    (location(1), left),
                    (location(3), right),
                    (descendant.clone(), left),
                ] {
                    if let Some(value) = value {
                        before.slots_mut().insert(key, value.clone());
                    }
                }
                for (key, value) in [
                    (location(2), right),
                    (location(3), left),
                    (descendant, right),
                    (location(5), left),
                ] {
                    if let Some(value) = value {
                        incoming.slots_mut().insert(key, value.clone());
                    }
                }
                before.contents_invalidated = left_invalid;
                incoming.contents_invalidated = right_invalid;
                let original_slots = (*before.slots).clone();
                let snapshot = before.clone();
                let mut expected = before.clone();
                expected.contents_invalidated |= right_invalid;
                let keys = before
                    .slots
                    .keys()
                    .chain(incoming.slots.keys())
                    .cloned()
                    .collect::<BTreeSet<_>>();
                for key in keys {
                    let value = match (before.slots.get(&key), incoming.slots.get(&key)) {
                        (Some(Some(left)), Some(Some(right))) => Some(left.union_with(right)),
                        _ => None,
                    };
                    expected.slots_mut().insert(key, value);
                }
                let expected_changed = expected != snapshot;
                let changed = merge_state(std::iter::empty(), &mut before, &incoming);
                assert_eq!(changed, expected_changed);
                assert_eq!(before.slots, expected.slots);
                assert_eq!(before.contents_invalidated, expected.contents_invalidated);
                assert!(before.contents == expected.contents);
                assert_eq!(*snapshot.slots, original_slots);
            }
        }
    }
}

#[test]
fn slot_joins_share_supersets_and_merge_distinct_sets_of_equal_size() {
    let key = location(1);
    let with_origins = |sources: &[u64]| {
        let mut state = State::default();
        let origins = sources
            .iter()
            .map(|&source| Origin::Storage(location(source)))
            .collect();
        state.slots_mut().insert(key.clone(), Some(origins));
        state
    };
    let smaller = with_origins(&[2]);
    let independent = with_origins(&[2, 3]);
    let mut separate = smaller.clone();
    assert!(merge_state(std::iter::empty(), &mut separate, &independent));
    assert_eq!(separate.slots, independent.slots);

    // Branches of one analysis can share the incoming value by ID.
    let mut larger = smaller.clone();
    larger.slots_mut().insert(
        key.clone(),
        Some(OriginSet::from([
            Origin::Storage(location(2)),
            Origin::Storage(location(3)),
        ])),
    );
    let mut joined = smaller.clone();
    assert!(merge_state(std::iter::empty(), &mut joined, &larger));
    assert!(std::ptr::eq(
        joined.slots.get(&key).unwrap(),
        larger.slots.get(&key).unwrap(),
    ));
    let retained = joined.clone();
    assert!(!merge_state(std::iter::empty(), &mut joined, &smaller));
    assert!(Arc::ptr_eq(&retained.slots, &joined.slots));

    let overlapping = with_origins(&[3, 4]);
    assert!(merge_state(std::iter::empty(), &mut joined, &overlapping));
    assert_eq!(joined.slots, with_origins(&[2, 3, 4]).slots);
    assert_eq!(retained.slots, larger.slots);
    assert!(!merge_state(std::iter::empty(), &mut joined, &overlapping));
}

#[test]
fn join_slot_updates_release_only_the_scratch_snapshot_before_writing() {
    let mut existing = State::default();
    for index in 1..=64 {
        existing.slots_mut().insert(
            location(index),
            Some(OriginSet::from([Origin::Storage(location(100 + index))])),
        );
    }
    let mut incoming = State {
        slots: Arc::new((*existing.slots).clone()),
        ..State::default()
    };
    incoming.slots_mut().insert(
        location(64),
        Some(OriginSet::from([Origin::Storage(location(200))])),
    );
    assert_eq!(Arc::strong_count(&existing.slots), 1);
    assert_eq!(Arc::weak_count(&existing.slots), 0);
    let unique_map = Arc::as_ptr(&existing.slots);
    assert!(merge_state(std::iter::empty(), &mut existing, &incoming));
    assert_eq!(Arc::as_ptr(&existing.slots), unique_map);
    assert_eq!(
        existing.slots.get(&location(64)),
        Some(&Some(OriginSet::from([
            Origin::Storage(location(164)),
            Origin::Storage(location(200)),
        ]))),
    );
    let retained = existing.clone();
    incoming.slots = Arc::new((*existing.slots).clone());
    assert!(!merge_state(std::iter::empty(), &mut existing, &incoming));
    assert!(Arc::ptr_eq(&existing.slots, &retained.slots));
    let original_slots = (*retained.slots).clone();
    incoming.slots_mut().insert(
        location(64),
        Some(OriginSet::from([Origin::Storage(location(201))])),
    );
    assert!(merge_state(std::iter::empty(), &mut existing, &incoming));
    assert!(!Arc::ptr_eq(&existing.slots, &retained.slots));
    assert_eq!(*retained.slots, original_slots);
    // Every unchanged origin set on the edited page stays shared with
    // the saved state, including after the two branches join.
    for root in 1..64 {
        assert!(std::ptr::eq(
            existing.slots.get(&location(root)).unwrap(),
            retained.slots.get(&location(root)).unwrap(),
        ));
    }
    assert_eq!(
        existing
            .slots
            .get(&location(64))
            .unwrap()
            .as_ref()
            .unwrap()
            .len(),
        3
    );
}

fn scalar_type(id: u64) -> StructuralTypeDeclaration {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::TerminalIdentityIndex;
    crate::fixtures::structural_type(
        StructuralTypeId::new(id).unwrap(),
        TerminalIdentityIndex(id as u32),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
    )
}

fn reference_type(
    id: u64,
    referent: StructuralTypeId,
    access: StructuralAccess,
) -> StructuralTypeDeclaration {
    let scalar = scalar_type(id);
    StructuralTypeDeclaration {
        id: StructuralTypeId::new(id).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(id as u32),
        shape: StructuralTypeShape::Reference { referent, access },
        ..scalar
    }
}

#[test]
fn owned_slot_lookup_matches_the_full_inventory() {
    use crate::descriptor_lifetimes::StructuralTypeIndex;
    use terminal_psi::ArrayExtent;

    let scalar = scalar_type(1);
    let reference = reference_type(2, scalar.id, StructuralAccess::SharedBorrow);
    let array = |id, length| StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: reference.id,
            length,
        },
        ..scalar_type(id)
    };
    let fixed = array(3, ArrayExtent::Literal(17));
    let symbolic = array(
        4,
        ArrayExtent::Parameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    let opaque = StructuralTypeDeclaration {
        shape: StructuralTypeShape::TypeParameter,
        ..scalar_type(5)
    };
    // The inventory preserves declaration order. Its sorted index must
    // still find fields on either side of the middle entry.
    let field_id = |id| semantic_vocabulary::StructuralFieldId::new(id).unwrap();
    let record = StructuralTypeDeclaration {
        shape: StructuralTypeShape::Record {
            fields: [3, 1, 2]
                .into_iter()
                .map(|id| terminal_psi::StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: field_id(id),
                    identity: terminal_psi::TerminalIdentityIndex(id as u32),
                    relevance: language_core::BindingRelevance::Relevant,
                    field_type: terminal_psi::StructuralFieldType::Structural(reference.id),
                    storage: None,
                })
                .collect(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
        ..scalar_type(6)
    };
    let types = [scalar, reference, fixed, symbolic, opaque, record];
    let index = StructuralTypeIndex::new(&types);
    let root = PlaceId::new(1).unwrap();
    let kind = DescriptorSlotKind::References;
    for declaration in &types {
        let slots = kind.owned_slots_indexed(&index, root, declaration.id);
        let check = |path: &[DescriptorPathSegment]| {
            let expected = slots.as_ref().map(|slots| {
                slots
                    .iter()
                    .any(|slot| slot.root == root && slot.path == path)
            });
            assert_eq!(
                kind.contains_owned_slot_indexed(&index, declaration.id, path),
                expected
            );
        };
        check(&[]);
        for id in 1..=4 {
            check(&[DescriptorPathSegment::Field(field_id(id))]);
        }
        for position in [0, 8, 16, 17] {
            let element = DescriptorPathSegment::FixedIndex(position);
            check(&[element]);
            check(&[element, DescriptorPathSegment::Referent]);
        }
    }
}

#[test]
fn retained_debts_follow_symbolic_elements_without_reentering_the_same_carrier() {
    use crate::descriptor_lifetimes::StructuralTypeIndex;
    use terminal_psi::{ArrayExtent, StructuralMultiplicity, StructuralParameterDeclaration};

    let array = |id, element| StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: StructuralTypeId::new(element).unwrap(),
            length: ArrayExtent::Parameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        },
        ..scalar_type(id)
    };
    let scalar = scalar_type(1);
    let reference = reference_type(2, scalar.id, StructuralAccess::SharedBorrow);
    let types = [
        scalar,
        reference,
        array(3, 2),
        array(4, 3),
        array(5, 5),
        array(6, 5),
    ];
    let index = StructuralTypeIndex::new(&types);
    let parameter = |position: u32, carrier, access| StructuralParameterDeclaration {
        place: PlaceId::new(u64::from(position) + 1).unwrap(),
        position,
        structural_type: StructuralTypeId::new(carrier).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let collect = |formals: &[StructuralParameterDeclaration]| {
        let debts = retained_input_debts_indexed(&index, formals);
        assert!(debts == retained_parameter_debts(&types, formals.iter().enumerate()));
        debts
    };
    let shared = StructuralAccess::SharedBorrow;
    let debts = collect(&[
        parameter(0, 2, StructuralAccess::Owned),
        parameter(1, 4, shared),
        parameter(2, 4, StructuralAccess::WriteOnlyBorrow),
    ])
    .unwrap();
    assert_eq!(debts.len(), 4);
    assert!(
        matches!(&debts[0].origin, DescriptorStoredOrigin::IncomingSlot { position: 0, path } if path.is_empty())
    );
    assert!(matches!(
        debts[1].origin,
        DescriptorStoredOrigin::Parameter { position: 1, .. }
    ));
    let DescriptorStoredOrigin::IncomingContents {
        position: 1, steps, ..
    } = &debts[2].origin
    else {
        panic!("the shared array must retain its nested reference");
    };
    assert_eq!(
        steps,
        &[
            DescriptorContentsStep::any_element(types[2].id),
            DescriptorContentsStep::any_element(types[1].id),
        ]
    );
    assert!(matches!(
        debts[3].origin,
        DescriptorStoredOrigin::Parameter { position: 2, .. }
    ));
    assert!(collect(&[parameter(0, 4, StructuralAccess::MutableBorrow)]).is_none());
    assert!(collect(&[parameter(0, 5, shared)]).is_none());
    assert!(collect(&[parameter(0, 6, shared)]).is_none());
}

fn bare_machine(
    id: MachineId,
    places: Vec<DescriptorPlace>,
    place_types: BTreeMap<PlaceId, StructuralTypeId>,
    storage_derivations: BTreeSet<(DescriptorPosition, DescriptorLocation, DescriptorLocation)>,
) -> DescriptorMachine {
    let entry = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    DescriptorMachine {
        places,
        place_types: place_types.into_iter().collect(),
        storage_derivations: storage_derivations.into_iter().collect(),
        normal_exits: vec![entry],
        ..DescriptorMachine::empty(id, entry)
    }
}

fn flow_step(
    targets: impl IntoIterator<Item = DescriptorPosition>,
) -> crate::descriptor_lifetimes::DescriptorFlowStep {
    use crate::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    DescriptorFlowStep {
        successors: targets
            .into_iter()
            .map(|target| DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::from([]),
                target,
                edge: None,
                effects: Vec::new(),
                definitions: Vec::new(),
                parameters: Vec::new(),
                bindings: Vec::new(),
            })
            .collect(),
        ..Default::default()
    }
}

#[test]
fn empty_interface_checks_shared_callees_once_and_rejects_reachable_writes() {
    use semantic_vocabulary::{OperationId, ReferenceOriginExtent};

    let [root, first, second, shared] =
        [1_000_000, 256, 4096, 4097].map(|raw| MachineId::new(raw).unwrap());
    let caller = |identity, target| {
        let mut body = bare_machine(identity, Vec::new(), BTreeMap::new(), BTreeSet::new());
        body.flow.insert(body.entry, flow_step([]));
        body.insert_call(
            body.entry,
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                target,
                arguments: Vec::new(),
                argument_contents: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        body
    };
    let dispatch = DescriptorInvocationTarget::Public {
        effects_machine: Some(first),
        realizations: vec![second, second],
        extent: ReferenceOriginExtent::Projected,
        results: Vec::new(),
        contents: Vec::new(),
        invalidates_contents: false,
    };
    let mut graph = [
        caller(root, dispatch),
        caller(first, DescriptorInvocationTarget::Machine(shared)),
        caller(second, DescriptorInvocationTarget::Machine(shared)),
        caller(shared, DescriptorInvocationTarget::Machine(root)),
    ];
    let eligible = |rows: &[DescriptorMachine]| {
        DescriptorDataflow::new(&[], rows)
            .empty_interface_summary(&rows[0])
            .is_some()
    };
    assert!(eligible(&graph));
    assert!(!eligible(&graph[..3]), "missing shared callee");
    // Both the effects machine and a realization can independently veto the shortcut.
    for branch in [1, 2] {
        let entry = graph[branch].entry;
        graph[branch].unresolved_contents_writes.insert(entry);
        assert!(!eligible(&graph));
        graph[branch].unresolved_contents_writes.clear();
    }
    let entry = graph[3].entry;
    graph[3].unresolved_contents_writes.insert(entry);
    assert!(!eligible(&graph));
    graph[3].unresolved_contents_writes.clear();
    let call = &mut graph[3].calls.get_mut(&entry).unwrap().as_mut().unwrap()[0];
    call.arguments.push(None);
    call.argument_contents.push(None);
    assert!(!eligible(&graph), "unknown argument contents in the cycle");
}

#[test]
fn empty_interface_rejects_writable_parameter_paths() {
    let scalar = scalar_type(1);
    let reference = reference_type(2, scalar.id, StructuralAccess::SharedBorrow);
    let types = [scalar, reference];
    let place = location(1).root;
    let structural_type = types[1].id;
    let eligible = |access| {
        let mut body = bare_machine(
            MachineId::new(1).unwrap(),
            vec![DescriptorPlace::parameter(
                place,
                0,
                access,
                structural_type,
            )],
            BTreeMap::from([(place, structural_type)]),
            BTreeSet::new(),
        );
        body.flow.insert(body.entry, flow_step([]));
        DescriptorDataflow::with_slot_kind(
            &types,
            std::slice::from_ref(&body),
            DescriptorSlotKind::References,
        )
        .empty_interface_summary(&body)
        .is_some()
    };
    assert!(eligible(StructuralAccess::SharedBorrow));
    assert!(!eligible(StructuralAccess::MutableBorrow));
}

#[test]
fn local_validation_shares_the_graph_for_a_sparse_machine_id() {
    let identity = MachineId::new(u64::MAX).unwrap();
    let mut machine = bare_machine(identity, Vec::new(), BTreeMap::new(), BTreeSet::new());
    machine.flow.insert(machine.entry, flow_step([]));
    let dataflow = DescriptorDataflow::new(&[], std::slice::from_ref(&machine));
    let first = dataflow.validate_graph_cached(&machine).unwrap();
    let second = dataflow.validate_graph_cached(&machine).unwrap();
    assert!(Arc::ptr_eq(&first, &second));
}

#[test]
fn dataflow_graph_visits_sparse_cycles_in_postorder_and_rejects_incomplete_flow() {
    let identity = MachineId::new(1).unwrap();
    let mut machine = bare_machine(identity, Vec::new(), BTreeMap::new(), BTreeSet::new());
    let block = machine.entry.0;
    let entry = (block, 90);
    let branch = (block, 10);
    let exit = (block, 130);
    machine.entry = entry;
    machine.normal_exits = vec![exit];
    machine.flow.insert(entry, flow_step([branch, exit]));
    machine.flow.insert(branch, flow_step([entry, exit]));
    let validate = |machine: &DescriptorMachine| {
        DescriptorDataflow::new(&[], std::slice::from_ref(machine)).validate_graph_cached(machine)
    };
    assert!(validate(&machine).is_none(), "the exit is missing");
    machine.flow.insert(exit, flow_step([]));
    assert_eq!(
        validate(&machine)
            .unwrap()
            .positions(machine.flow.as_slice()),
        vec![exit, branch, entry]
    );
    machine.flow.insert((block, 3), flow_step([]));
    assert!(validate(&machine).is_none(), "one row is unreachable");
    machine.flow.remove(&entry);
    assert!(validate(&machine).is_none(), "the entry is missing");
}

#[test]
fn passthrough_diamond_shares_one_snapshot_and_skips_missing_positions() {
    let identity = MachineId::new(1).unwrap();
    let mut machine = bare_machine(identity, Vec::new(), Default::default(), Default::default());
    let at = |ordinal| (machine.entry.0, ordinal);
    for (point, targets) in [(0, &[2, 4][..]), (2, &[6][..]), (4, &[6][..]), (6, &[][..])] {
        let mut step = flow_step(targets.iter().copied().map(at));
        for (index, edge) in step.successors.iter_mut().enumerate() {
            edge.edge = Some(
                semantic_vocabulary::EdgeId::new(u64::from(point) + index as u64 + 1).unwrap(),
            );
        }
        machine.flow.insert(at(point), step);
    }
    machine.normal_exits = vec![at(6)];
    let mut dataflow = DescriptorDataflow::new(&[], std::slice::from_ref(&machine));
    let states = dataflow.states(identity, 0).unwrap();
    assert_eq!(states.unique.len(), 1);
    assert_eq!(states.entries.len(), 4);
    assert!(states.unique.len() < states.entries.len());
    let mut cursor = 0;
    for (index, (&position, state)) in states.iter().enumerate() {
        assert_eq!(position, at(index as u32 * 2));
        assert!(std::ptr::eq(state, &states.unique[0]));
        assert!(std::ptr::eq(state, states.get(&position).unwrap()));
        assert!(std::ptr::eq(
            state,
            states.get_at_cursor(position, &mut cursor).unwrap()
        ));
        let missing = at(position.1 + 1);
        assert!(states.get(&missing).is_none());
        assert!(states.get_at_cursor(missing, &mut cursor).is_none());
    }
    assert!(states.get(&at(u32::MAX)).is_none());
    assert!(states.get_at_cursor(at(u32::MAX), &mut cursor).is_none());
}

#[test]
fn dataflow_joins_diamond_inputs_once_and_keeps_loop_effects() {
    let identity = MachineId::new(1).unwrap();
    let mut machine = bare_machine(identity, Vec::new(), BTreeMap::new(), BTreeSet::new());
    let block = machine.entry.0;
    let step = |targets: &[u32]| flow_step(targets.iter().map(|&index| (block, index)));
    // One arm invalidates contents, the other preserves them. Both feed a
    // long straight-line suffix, which should see the joined state once.
    const EXIT: u32 = 80;
    machine.normal_exits = vec![(block, EXIT)];
    machine.unresolved_contents_writes.insert((block, 1));
    machine.flow.insert((block, 1), step(&[3]));
    machine.flow.insert((block, 2), step(&[3]));
    for point in 3..EXIT {
        machine.flow.insert((block, point), step(&[point + 1]));
    }
    for arms in [[1, 2], [2, 1]] {
        machine.flow.insert(machine.entry, step(&arms));
        for backedge in [false, true] {
            machine
                .flow
                .insert((block, EXIT), if backedge { step(&[2]) } else { step(&[]) });
            let mut dataflow = DescriptorDataflow::new(&[], std::slice::from_ref(&machine));
            let states = dataflow.states(identity, 0).expect("complete control flow");
            assert_eq!(states.len(), machine.flow.len());
            for (&(_, point), state) in states.iter() {
                assert_eq!(
                    state.contents_invalidated,
                    point >= 3 || (backedge && point == 2)
                );
            }
            let prepared = dataflow.snapshots[&identity].ready().unwrap();
            if !backedge {
                assert_eq!(prepared.visits, states.len());
            }
            assert!(prepared.normal_exits[&(block, EXIT)].contents_invalidated);
        }
    }
}

#[test]
fn an_unresolved_write_only_invalidates_returns_it_can_reach() {
    let identity = MachineId::new(1).unwrap();
    let mut machine = bare_machine(identity, Vec::new(), BTreeMap::new(), BTreeSet::new());
    let entry = machine.entry;
    let write = (entry.0, 1);
    let normal = (entry.0, 2);
    let exits_process = (entry.0, 3);
    let step = |targets: &[DescriptorPosition]| flow_step(targets.iter().copied());
    machine.normal_exits.push(normal);
    machine.flow = FlatIdMap::from([
        (entry, step(&[normal, write])),
        (write, step(&[exits_process])),
        (normal, step(&[])),
        (exits_process, step(&[])),
    ])
    .into();
    // An unknown write at a normal exit counts, including its cleanup.
    for (site, invalidates_return) in [(write, false), (normal, true), (entry, true)] {
        machine.unresolved_contents_writes = FlatIdSet::from_iter([site]);
        let mut dataflow = DescriptorDataflow::new(&[], std::slice::from_ref(&machine));
        let summary = dataflow
            .summary(identity, 0)
            .expect("valid descriptor graph");
        assert_eq!(summary.invalidates_contents, invalidates_return);
    }
}

#[test]
fn native_borrow_results_follow_scalar_address_actuals_back_to_their_storage() {
    use crate::descriptors::descriptor_results::NativeAddressActual;
    use semantic_vocabulary::{OperationId, ValueId};

    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let types = [
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::SharedBorrow),
    ];
    let input = location(1);
    let local = location(2);
    let temporary = location(4);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(input.root, 0, StructuralAccess::SharedBorrow, scalar),
            DescriptorPlace::local(local.root),
            DescriptorPlace::local(temporary.root),
        ],
        BTreeMap::from([
            (input.root, scalar),
            (local.root, scalar),
            (temporary.root, reference),
        ]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::BorrowedStorage,
    );
    let state = dataflow.initial(&machine).unwrap();
    let mut observed = state.clone();
    observed.slots_mut().insert(
        temporary.clone(),
        Some(OriginSet::from([Origin::Storage(input.clone())])),
    );
    let formal = ValueId::new(1).unwrap();
    let forwarded = ValueId::new(2).unwrap();
    let make_origin = |parameters| DescriptorStoredOrigin::NativeAddress {
        opaque: false,
        exact_parameters: true,
        machine: MachineId::new(2).unwrap(),
        operation: OperationId::new(1).unwrap(),
        place: location(3).root,
        carrier: reference,
        projection: Projection::new(&[]),
        parameters,
    };
    let bind = |storage: Option<DescriptorLocation>,
                forwarded: Option<ValueId>,
                exact: bool,
                observed_type| {
        let native_address_arguments = [NativeAddressActual {
            opaque: storage.is_none() && forwarded.is_none(),
            parameter: formal,
            exact,
            sources: storage
                .into_iter()
                .map(|location| NativeAddressObservation {
                    at: machine.entry,
                    location,
                    projection: None,
                    pointee: observed_type,
                    storage_address: true,
                })
                .collect(),
            parameters: forwarded.into_iter().collect(),
        }];
        let history = States::from([(machine.entry, observed.clone())]);
        let reads = DescriptorReadDepth::at(&machine, &state, Some(HistoryStates::Map(&history)));
        let origins = dataflow.substitute_actuals_with_depth(
            &machine,
            &state,
            DescriptorActualInputs {
                native_address_arguments: &native_address_arguments,
                scalar_arguments: &[],
                arguments: &[],
                argument_contents: &[],
            },
            &make_origin(vec![formal]),
            &reads,
        )?;
        origins
            .iter()
            .map(|origin| dataflow.exported(&machine, origin))
            .collect::<Option<Vec<_>>>()
    };
    assert!(bind(Some(local.clone()), None, true, Some(scalar)).is_none());
    assert!(matches!(
        bind(Some(input.clone()), None, true, Some(scalar)).as_deref(),
        Some([DescriptorStoredOrigin::Parameter { position: 0, projection }]) if projection == &Projection::new(&[])
    ));
    // address_of(@input) forms its address through a temporary pointer. By
    // the time the scalar address is passed, that pointer has been released.
    let mut referent = temporary;
    referent.path.push(DescriptorPathSegment::Referent);
    assert!(matches!(
        bind(Some(referent), None, true, Some(scalar)).as_deref(),
        Some([DescriptorStoredOrigin::Parameter { position: 0, .. }])
    ));
    for relayed in [Some(forwarded), None] {
        assert!(matches!(
            bind(None, relayed, true, None).as_deref(),
            Some([DescriptorStoredOrigin::NativeAddress { parameters, .. }])
                if parameters == &relayed.into_iter().collect::<Vec<_>>()
        ));
    }
    for (exact, observed_type) in [(false, Some(scalar)), (true, Some(reference))] {
        assert!(bind(Some(local.clone()), None, exact, observed_type).is_none());
        let origins = bind(Some(input.clone()), None, exact, observed_type).unwrap();
        assert_eq!(origins.len(), 2);
        assert!(
            origins
                .iter()
                .any(|origin| matches!(origin, DescriptorStoredOrigin::NativeAddress { .. }))
        );
        assert!(origins.iter().any(|origin| matches!(origin,
            DescriptorStoredOrigin::Parameter { position: 0, projection } if projection.is_native_enclosing_storage()
        )));
    }
}

#[test]
fn native_writes_name_only_the_formals_or_storage_backing_the_written_reference() {
    use semantic_vocabulary::{OperationId, ValueId};

    let scalar = StructuralTypeId::new(1).unwrap();
    let pointer = StructuralTypeId::new(2).unwrap();
    let types = [
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let source = location(1);
    let descriptor = location(2);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(source.root, 0, StructuralAccess::SharedBorrow, scalar),
            DescriptorPlace::local(descriptor.root),
        ],
        BTreeMap::from([(source.root, scalar), (descriptor.root, pointer)]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::BorrowedStorage,
    );
    let mut state = dataflow.initial(&machine).unwrap();
    let address = ValueId::new(1).unwrap();
    let mut written = descriptor.clone();
    written.path.push(DescriptorPathSegment::Referent);
    for (origin, target) in [
        (
            DescriptorCallOrigin::NativeAddress {
                opaque: false,
                machine: machine.id,
                operation: OperationId::new(1).unwrap(),
                place: descriptor.root,
                carrier: pointer,
                projection: Projection::new(&[]),
                parameters: vec![address],
                exact_parameters: true,
            },
            StorageWriteTarget::NativeAddress(address),
        ),
        (
            DescriptorCallOrigin::Argument {
                source: source.root,
                projection: Projection::upgraded(),
            },
            StorageWriteTarget::Storage(source.clone()),
        ),
    ] {
        state.slots_mut().insert(
            descriptor.clone(),
            Some(OriginSet::from([Origin::Backing(origin)])),
        );
        assert_eq!(
            dataflow.native_write_targets(&machine, &state, &written),
            Some(vec![target])
        );
    }
    state.slots_mut().insert(
        descriptor.clone(),
        Some(OriginSet::from([
            Origin::Backing(DescriptorCallOrigin::NativeAddress {
                opaque: true,
                exact_parameters: false,
                parameters: Vec::new(),
                machine: machine.id,
                operation: OperationId::new(1).unwrap(),
                place: descriptor.root,
                carrier: pointer,
                projection: Projection::new(&[]),
            }),
            Origin::Backing(DescriptorCallOrigin::Argument {
                source: source.root,
                projection: Projection::new(&[]).into_native_enclosing_storage(),
            }),
        ])),
    );
    assert!(
        dataflow
            .native_write_targets(&machine, &state, &written)
            .unwrap()
            .contains(&StorageWriteTarget::Unlocated)
    );
}

#[test]
fn native_subobjects_and_header_only_calls_publish_their_checked_reference_type() {
    use semantic_vocabulary::OperationId;
    let scalar = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let base = StructuralTypeId::new(3).unwrap();
    let element = StructuralTypeId::new(4).unwrap();
    let mut array_row = scalar_type(2);
    array_row.shape = StructuralTypeShape::FixedArray {
        element: scalar,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let types = [
        scalar_type(1),
        array_row,
        reference_type(3, array, StructuralAccess::SharedBorrow),
        reference_type(4, scalar, StructuralAccess::SharedBorrow),
    ];
    let result = terminal_psi::StructuralResultDeclaration {
        place: location(1).root,
        structural_type: element,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    };
    let publish = |origin| {
        crate::reference_result_contents(
            &types,
            &[],
            &result,
            &DescriptorResultContents {
                slots: vec![DescriptorResultSlot {
                    path: Vec::new(),
                    origins: vec![origin],
                }],
                unknown_contents: Vec::new(),
                unresolved_slots: Vec::new(),
                package_referents: Default::default(),
                case_facts: Default::default(),
            },
        )
    };
    let native = |path| DescriptorStoredOrigin::NativeAddress {
        opaque: false,
        parameters: Vec::new(),
        exact_parameters: true,
        machine: MachineId::new(1).unwrap(),
        operation: OperationId::new(1).unwrap(),
        place: location(2).root,
        carrier: base,
        projection: Projection::new(path),
    };
    assert!(publish(native(&[StructuralPathSegment::FixedIndex(1)])).is_ok());
    assert!(publish(native(&[])).is_err());
    let public = |carrier_type| {
        let projection = Projection::declared_reference_region(&[StructuralPathSegment::Referent]);
        DescriptorStoredOrigin::Invocation {
            carrier_type,
            projection,
        }
    };
    assert!(publish(public(element)).is_ok());
    assert!(publish(public(base)).is_err());
}

#[test]
fn returned_storage_borrows_keep_the_resident_argument_after_replacement() {
    let scalar = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let reference = StructuralTypeId::new(3).unwrap();
    let mut array_declaration = scalar_type(2);
    array_declaration.shape = StructuralTypeShape::FixedArray {
        element: scalar,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let types = [
        scalar_type(1),
        array_declaration,
        reference_type(3, array, StructuralAccess::SharedBorrow),
    ];
    let resident = location(1);
    let replacement = location(2);
    let descriptor = location(3);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(resident.root, 0, StructuralAccess::MutableBorrow, array),
            DescriptorPlace::local(replacement.root),
            DescriptorPlace::local(descriptor.root),
        ],
        BTreeMap::from([
            (resident.root, array),
            (replacement.root, array),
            (descriptor.root, reference),
        ]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::BorrowedStorage,
    );
    let mut state = dataflow.initial(&machine).unwrap();
    state.slots_mut().insert(
        resident.clone(),
        Some(OriginSet::from([Origin::Storage(replacement.clone())])),
    );
    let arguments = [Some(resident.clone())];
    let contents = [Some(DescriptorContentsQuery::from_location(&resident))];
    let origin = DescriptorStoredOrigin::Parameter {
        position: 0,
        projection: Projection::new(&[StructuralPathSegment::FixedIndex(1)]),
    };
    let mut expected = resident.clone();
    expected.path.push(DescriptorPathSegment::FixedIndex(1));
    assert_eq!(
        dataflow.substitute_actuals(
            &machine,
            &state,
            DescriptorActualInputs {
                native_address_arguments: &[],
                scalar_arguments: &[],
                arguments: &arguments,
                argument_contents: &contents,
            },
            &origin,
        ),
        Some(OriginSet::from([Origin::Storage(expected)])),
    );

    // A stored reference still follows its current pointer value.
    // Changing it must not pin the result to the descriptor's home.
    let arguments = [Some(descriptor.clone())];
    let contents = [Some(DescriptorContentsQuery::from_location(&descriptor))];
    let origin = DescriptorStoredOrigin::Parameter {
        position: 0,
        projection: Projection::new(&[]),
    };
    for target in [resident, replacement] {
        state.slots_mut().insert(
            descriptor.clone(),
            Some(OriginSet::from([Origin::Storage(target.clone())])),
        );
        assert_eq!(
            dataflow.substitute_actuals(
                &machine,
                &state,
                DescriptorActualInputs {
                    native_address_arguments: &[],
                    scalar_arguments: &[],
                    arguments: &arguments,
                    argument_contents: &contents,
                },
                &origin,
            ),
            Some(OriginSet::from([Origin::Storage(target)])),
        );
    }
}

#[test]
fn absent_normal_body_observations_preserve_continuations_and_forget_results() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, OperationId, StructuralCaseId};
    use terminal_psi::{StructuralCaseDeclaration, TerminalIdentityIndex};
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let at = |index| (block, index);
    let input = location(1);
    let result = location(2);
    let scalar = scalar_type(1);
    let reference = reference_type(2, scalar.id, StructuralAccess::SharedBorrow);
    let tagged = StructuralTypeDeclaration {
        shape: StructuralTypeShape::Sum {
            cases: vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(1).unwrap(),
                identity: TerminalIdentityIndex(3),
                fields: Vec::new(),
            }],
        },
        ..scalar_type(3)
    };
    let types = vec![scalar, reference, tagged];
    // First the captured scalar-only tagged result; then a result
    // place reused across invocations and a mutable stored reference.
    for result_type in [types[2].id, types[1].id] {
        let mutable_slot = result_type == types[1].id;
        let mut body_places = vec![DescriptorPlace::local(result.root)];
        let mut body_types = BTreeMap::from([(result.root, result_type)]);
        if mutable_slot {
            body_places.insert(
                0,
                DescriptorPlace::parameter(
                    input.root,
                    0,
                    StructuralAccess::MutableBorrow,
                    types[1].id,
                ),
            );
            body_types.insert(input.root, types[1].id);
        }
        let mut body = bare_machine(callee, body_places, body_types, BTreeSet::new());
        body.returns = Some(Vec::new());
        body.normal_exits.clear();
        body.flow.insert(at(0), DescriptorFlowStep::default());
        let mut outer = bare_machine(
            caller,
            vec![
                DescriptorPlace::parameter(input.root, 0, StructuralAccess::Owned, types[1].id),
                DescriptorPlace {
                    producer: Some(at(0)),
                    place: result.root,
                    definition: DescriptorDefinition::Local,
                },
            ],
            BTreeMap::from([(input.root, types[1].id), (result.root, result_type)]),
            BTreeSet::new(),
        );
        let edge = |target| DescriptorFlowEdge {
            borrowed_header_ends: std::sync::Arc::from([]),
            effects: Vec::new(),
            edge: None,
            definitions: Vec::new(),
            target,
            parameters: Vec::new(),
            bindings: Vec::new(),
        };
        outer.flow = FlatIdMap::from([
            (
                at(0),
                DescriptorFlowStep {
                    definitions: vec![result.clone()],
                    derivations: if mutable_slot {
                        vec![(input.clone(), result.clone())]
                    } else {
                        Vec::new()
                    },
                    successors: vec![edge(at(1))],
                    ..Default::default()
                },
            ),
            (
                at(1),
                DescriptorFlowStep {
                    definitions: vec![result.clone()],
                    successors: vec![edge(at(2))],
                    ..Default::default()
                },
            ),
            (at(2), DescriptorFlowStep::default()),
        ])
        .into();
        let exit = if mutable_slot {
            outer.flow.get_mut(&at(2)).unwrap().successors = vec![edge(at(1)), edge(at(3))];
            outer.flow.insert(at(3), DescriptorFlowStep::default());
            at(3)
        } else {
            at(2)
        };
        outer.normal_exits = vec![exit];
        outer.returns = Some(vec![(exit, result.clone())]);
        let actuals = if mutable_slot {
            vec![Some(input.clone())]
        } else {
            Vec::new()
        };
        let contents = if mutable_slot {
            vec![Some(DescriptorContentsQuery::from_location(&input))]
        } else {
            Vec::new()
        };
        outer
            .insert_call(
                at(1),
                DescriptorInvocation {
                    native_address_arguments: Vec::new(),
                    scalar_arguments: Vec::new(),
                    owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                    target: DescriptorInvocationTarget::Machine(callee),
                    arguments: actuals.clone(),
                    argument_contents: contents.clone(),
                    result: Some(result.clone()),
                },
            )
            .unwrap();
        let mut graph = vec![outer, body];
        let mut dataflow =
            DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
        let states = dataflow.states(caller, 0).unwrap();
        assert!(
            states.contains_key(&at(2)),
            "the interface-visible continuation remains"
        );
        assert_eq!(states[&at(2)].slots.get(&result), Some(&None));
        if mutable_slot {
            assert!(states[&at(0)].slots.get(&input).unwrap().is_some());
            assert_eq!(states[&at(2)].slots.get(&input), Some(&None));
            assert_eq!(states[&exit].slots.get(&result), Some(&None));
        }
        assert!(dataflow.summary(callee, 0).unwrap().result.is_unobserved());
        let mut public = DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            target: DescriptorInvocationTarget::Public {
                effects_machine: Some(callee),
                realizations: Vec::new(),
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                results: if mutable_slot {
                    vec![DescriptorResultSlot {
                        path: Vec::new(),
                        origins: vec![DescriptorStoredOrigin::IncomingSlot {
                            position: 0,
                            path: Vec::new(),
                        }],
                    }]
                } else {
                    Vec::new()
                },
                contents: Vec::new(),
                invalidates_contents: false,
            },
            arguments: actuals,
            argument_contents: contents,
            result: Some(result.clone()),
        };
        let public_summary = dataflow.invocation_summary(&public, 0).unwrap();
        assert_eq!(
            public_summary.result.slots().unwrap().len(),
            usize::from(mutable_slot)
        );
        assert!(!public_summary.result.is_unobserved());
        assert!(matches!(
            public_summary.effects,
            EffectObservations::Incomplete { .. }
        ));
        let DescriptorInvocationTarget::Public {
            effects_machine,
            realizations,
            ..
        } = &mut public.target
        else {
            unreachable!()
        };
        *effects_machine = None;
        *realizations = vec![callee];
        let joined = dataflow.invocation_summary(&public, 0).unwrap();
        assert_eq!(
            joined.result.slots().unwrap().len(),
            usize::from(mutable_slot)
        );
        assert!(!joined.result.is_unobserved());
        assert!(matches!(
            joined.effects,
            EffectObservations::Incomplete { .. }
        ));
        if mutable_slot {
            assert!(
                matches!(&joined.result.slots().unwrap()[0].origins[0], DescriptorStoredOrigin::IncomingSlot { position: 0, path } if path.is_empty())
            );
        }
        drop(dataflow);
        let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
        assert!(analysis.flow_arc(caller).is_ok());
        assert!(analysis.result_slots(callee).is_none());
        assert!(analysis.stored_effects(callee).is_none());
        drop(analysis);
        // A purported normal return without a registered result
        // carrier is unavailable analysis, not absent observations.
        graph[1].normal_exits = vec![at(0)];
        graph[1].returns = Some(vec![(at(0), location(99))]);
        let mut rejected =
            DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
        assert!(rejected.summary(callee, 0).is_none());
    }
}

#[test]
fn storage_access_frames_keep_helper_identity_and_unknown_calls() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowSource, DescriptorFlowStep};
    use access_vocabulary::AccessOperation;
    use semantic_vocabulary::{BlockId, OperationId};

    let caller_id = MachineId::new(1).unwrap();
    let helper_id = MachineId::new(2).unwrap();
    let entry = (BlockId::new(1).unwrap(), 0);
    let parameter = location(1);
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let types = vec![
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let body = |id| {
        let mut body = bare_machine(
            id,
            vec![DescriptorPlace::parameter(
                parameter.root,
                0,
                StructuralAccess::MutableBorrow,
                reference,
            )],
            BTreeMap::from([(parameter.root, reference)]),
            BTreeSet::new(),
        );
        body.flow.insert(entry, DescriptorFlowStep::default());
        body
    };
    let mut caller = body(caller_id);
    let mut helper = body(helper_id);
    let source = DescriptorFlowSource::Location(DescriptorLocation {
        root: parameter.root,
        path: vec![DescriptorPathSegment::Referent],
    });
    // An event need not observe the old descriptor value. Keep its
    // original operand index and distinguish read from write.
    helper.flow.get_mut(&entry).unwrap().inputs = vec![
        (Some(parameter.clone()), None),
        (None, Some((AccessOperation::Read, source.clone()))),
        (None, Some((AccessOperation::Write, source.clone()))),
    ];
    caller.calls.insert(
        entry,
        Some(vec![DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            target: DescriptorInvocationTarget::Machine(helper_id),
            arguments: vec![Some(parameter.clone())],
            argument_contents: vec![Some(DescriptorContentsQuery::from_location(&parameter))],
            result: None,
        }]),
    );
    let mut graph = vec![caller, helper];
    {
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
        // The caller points to the helper in the existing invocation
        // graph. Its summary does not copy the helper's event rows.
        assert_eq!(
            analysis.storage_access_frame(caller_id).unwrap(),
            Some([].as_slice())
        );
        assert_eq!(
            graph[0].known_invocation(&entry).unwrap().callee(),
            Some(helper_id)
        );
        let inputs = analysis
            .storage_access_frame(helper_id)
            .unwrap()
            .unwrap()
            .to_vec();
        assert_eq!(inputs, [(entry, 1), (entry, 2)]);
        for (input, operation) in inputs
            .into_iter()
            .zip([AccessOperation::Read, AccessOperation::Write])
        {
            assert!(matches!(analysis.storage_access(helper_id, input),
                Some((actual_operation, DescriptorFlowSource::Location(actual)))
                if actual_operation == operation
                    && matches!(&source, DescriptorFlowSource::Location(expected) if actual == expected)
            ));
            // Equal instruction and operand numbers in a different
            // machine cannot select the helper's memory operation.
            assert!(analysis.storage_access(caller_id, input).is_none());
        }
    }
    graph[0].calls.insert(entry, None);
    assert!(
        DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .storage_access_frame(caller_id)
            .unwrap()
            .is_none()
    );
    graph[0].calls.clear();
    assert_eq!(
        DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .storage_access_frame(caller_id)
            .unwrap(),
        Some([].as_slice())
    );
    // Knowing a possible implementation does not publish its private
    // accesses as the public requirement's checked effects.
    graph[0].calls.insert(
        entry,
        Some(vec![DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            target: DescriptorInvocationTarget::Public {
                effects_machine: Some(helper_id),
                realizations: vec![],
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                results: vec![],
                contents: Vec::new(),
                invalidates_contents: false,
            },
            arguments: vec![Some(parameter.clone())],
            argument_contents: vec![Some(DescriptorContentsQuery::from_location(&parameter))],
            result: None,
        }]),
    );
    assert!(
        DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .storage_access_frame(caller_id)
            .unwrap()
            .is_none()
    );
    // A sealed transfer owns no worker execution. Only the matching step
    // must resolve the worker's actual accesses, including nested calls.
    let call = graph[0].calls.get_mut(&entry).unwrap().as_mut().unwrap();
    let DescriptorInvocationTarget::Public {
        effects_machine, ..
    } = &mut call[0].target
    else {
        unreachable!()
    };
    *effects_machine = None;
    graph[1].calls.insert(entry, None);
    let checked = OperationId::new(1).unwrap();
    let other = OperationId::new(2).unwrap();
    use crate::descriptor_lifetimes::ActivationAccess::{Prepare, Resume, Step};
    for (operation, access, complete) in [
        (checked, Prepare(helper_id), true),
        (checked, Resume, true),
        (other, Resume, false),
        (checked, Step(helper_id), false),
    ] {
        graph[0].flow.get_mut(&entry).unwrap().activation_access = Some((operation, access));
        assert_eq!(
            DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
                .storage_access_frame(caller_id)
                .unwrap()
                .is_some(),
            complete
        );
    }
    graph[1].calls.clear();
    assert!(
        DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .storage_access_frame(caller_id)
            .unwrap()
            .is_some()
    );
}

#[test]
fn exported_roster_preserves_relative_paths_and_incoming_origins_per_element() {
    let scalar = scalar_type(1);
    let reference = reference_type(2, scalar.id, StructuralAccess::SharedBorrow);
    let pair = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: reference.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        ..scalar_type(3)
    };
    let roster = StructuralTypeDeclaration {
        shape: StructuralTypeShape::ElementView {
            element: pair.id,
            access: None,
        },
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..scalar_type(4)
    };
    let first = location(1);
    let second = location(2);
    let result = location(3);
    let producer = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let parameter = |place, position| {
        DescriptorPlace::parameter(place, position, StructuralAccess::Owned, pair.id)
    };
    let mut machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            parameter(first.root, 0),
            parameter(second.root, 1),
            DescriptorPlace {
                producer: Some(producer),
                place: result.root,
                definition: DescriptorDefinition::Local,
            },
        ],
        BTreeMap::from([
            (first.root, pair.id),
            (second.root, pair.id),
            (result.root, roster.id),
        ]),
        BTreeSet::new(),
    );
    machine.originations.insert(
        producer,
        vec![(
            result.clone(),
            DescriptorCallOrigin::Argument {
                source: result.root,
                projection: Projection::new(&[]),
            },
        )],
    );
    let mut constructor = flow_step([]);
    constructor.inputs = vec![(Some(first), None), (Some(second), None)];
    machine.flow.insert(producer, constructor);
    let other_roster = StructuralTypeDeclaration {
        shape: StructuralTypeShape::ElementView {
            element: reference.id,
            access: None,
        },
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..scalar_type(5)
    };
    let pair_type = pair.id;
    let roster_type = roster.id;
    let wrong_type = other_roster.id;
    let types = [scalar, reference, pair, roster, other_roster];
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let states = States::from([(producer, dataflow.initial(&machine).unwrap())]);
    let export = |expected, depth, destination: &mut Vec<DescriptorStoredOrigin>| {
        dataflow.append_exported_result(
            &machine,
            HistoryStates::Map(&states),
            &Origin::Storage(result.clone()),
            Some(expected),
            depth,
            destination,
        )
    };
    let mut origins = vec![DescriptorStoredOrigin::Empty];
    assert!(export(wrong_type, 0, &mut origins).is_none());
    assert!(export(roster_type, 64, &mut origins).is_none());
    export(roster_type, 63, &mut origins).unwrap();
    let [
        DescriptorStoredOrigin::Empty,
        DescriptorStoredOrigin::Carried { element, elements },
    ] = origins.as_slice()
    else {
        panic!("expected the existing origin followed by one carried roster");
    };
    assert_eq!(*element, pair_type);
    assert_eq!(elements.len(), 2);
    for (ordinal, slots) in elements.iter().enumerate() {
        assert_eq!(slots.len(), 2);
        for (index, slot) in slots.iter().enumerate() {
            assert_eq!(slot.path, [DescriptorPathSegment::FixedIndex(index as u64)]);
            assert!(
                matches!(slot.origins.as_slice(), [DescriptorStoredOrigin::IncomingSlot { position, path }] if *position == ordinal && path == &slot.path)
            );
        }
    }
}

// An incomplete call leaves its callee summary unprepared. The
// caller's physical storage snapshot can nevertheless complete.
#[test]
fn late_return_summary_cannot_freeze_an_earlier_storage_query() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, OperationId};

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let point = |index| (block, index);
    let edge = |target| DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        effects: Vec::new(),
        edge: None,
        definitions: Vec::new(),
        target,
        parameters: Vec::new(),
        bindings: Vec::new(),
    };
    let scalar = scalar_type(1);
    let roster_id = StructuralTypeId::new(2).unwrap();
    let borrowed_id = StructuralTypeId::new(3).unwrap();
    let types = vec![
        scalar.clone(),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::ElementView {
                element: scalar.id,
                access: None,
            },
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            ..scalar_type(2)
        },
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::ElementView {
                element: scalar.id,
                access: Some(StructuralAccess::SharedBorrow),
            },
            ..scalar_type(3)
        },
    ];
    let returned = location(1);
    let borrowed = location(2);
    let mut caller = bare_machine(
        caller_id,
        vec![
            DescriptorPlace {
                producer: Some(point(0)),
                place: returned.root,
                definition: DescriptorDefinition::Local,
            },
            DescriptorPlace {
                producer: Some(point(1)),
                place: borrowed.root,
                definition: DescriptorDefinition::Arrival {
                    access: StructuralAccess::SharedBorrow,
                },
            },
        ],
        BTreeMap::from([(returned.root, roster_id), (borrowed.root, borrowed_id)]),
        BTreeSet::from([(point(1), returned.clone(), borrowed.clone())]),
    );
    caller.flow = FlatIdMap::from([
        (
            point(0),
            DescriptorFlowStep {
                definitions: vec![returned.clone()],
                successors: vec![edge(point(1))],
                ..Default::default()
            },
        ),
        (
            point(1),
            DescriptorFlowStep {
                definitions: vec![borrowed.clone()],
                derivations: vec![(returned.clone(), borrowed.clone())],
                successors: vec![edge(point(2))],
                ..Default::default()
            },
        ),
        (point(2), DescriptorFlowStep::default()),
    ])
    .into();
    caller.normal_exits = vec![point(2)];
    caller
        .insert_call(
            point(0),
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![None],
                argument_contents: vec![None],
                result: Some(returned.clone()),
            },
        )
        .unwrap();

    let empty = location(1);
    let unused_input = location(2);
    let mut callee = bare_machine(
        callee_id,
        vec![
            DescriptorPlace {
                producer: Some(point(0)),
                place: empty.root,
                definition: DescriptorDefinition::Local,
            },
            DescriptorPlace::parameter(
                unused_input.root,
                0,
                StructuralAccess::SharedBorrow,
                borrowed_id,
            ),
        ],
        BTreeMap::from([(empty.root, roster_id), (unused_input.root, borrowed_id)]),
        BTreeSet::new(),
    );
    callee.flow = FlatIdMap::from([
        (
            point(0),
            DescriptorFlowStep {
                definitions: vec![empty.clone()],
                successors: vec![edge(point(1))],
                ..Default::default()
            },
        ),
        (point(1), DescriptorFlowStep::default()),
    ])
    .into();
    callee
        .originations
        .insert(point(0), vec![(empty.clone(), DescriptorCallOrigin::Empty)]);
    callee.normal_exits = vec![point(1)];
    callee.returns = Some(vec![(point(1), empty)]);
    let graph = vec![caller, callee];

    // Pin both original answers against one unchanged caller snapshot.
    let mut dataflow = DescriptorDataflow::new(&types, &graph);
    let snapshots = dataflow.states(caller_id, 0).unwrap();
    assert!(!dataflow.summaries.contains_key(&callee_id));
    let before = &snapshots[&point(2)];
    assert_eq!(
        dataflow.canonical_storage(&graph[0], before, &borrowed, None),
        Some(returned.clone()),
    );
    let summary = dataflow.summary(callee_id, 0).unwrap();
    assert!(matches!(
        summary.result.slots().map(Vec::as_slice),
        Some([slot]) if matches!(slot.origins.as_slice(),
            [DescriptorStoredOrigin::Empty])
    ));
    assert_eq!(
        dataflow.canonical_storage(&graph[0], before, &borrowed, None),
        Some(borrowed.clone()),
    );
    drop(dataflow);

    // Preparing another machine is not a graph edit; the memo must
    // not freeze an answer depending on that unavailable summary.
    let mut analysis = DescriptorAnalysis::new(&types, &graph);
    assert_eq!(
        analysis.location(caller_id, point(2), &borrowed),
        Some(returned.clone()),
    );
    assert_eq!(
        analysis.location(caller_id, point(2), &borrowed),
        Some(returned),
    );
    assert!(analysis.result_slots(callee_id).is_some());
    assert_eq!(
        analysis.location(caller_id, point(2), &borrowed),
        Some(borrowed.clone()),
    );
    assert_eq!(
        analysis.location(caller_id, point(2), &borrowed),
        Some(borrowed),
    );
}

#[test]
fn a_transferred_reference_keeps_its_write_crossing_until_caller_substitution() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, OperationId};
    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let types = [
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let entry = (BlockId::new(1).unwrap(), 0);
    let call_at = (entry.0, 1);
    let parameter = |place, structural_type, access| {
        DescriptorPlace::parameter(place, 0, access, structural_type)
    };
    let mut caller = bare_machine(
        caller_id,
        vec![
            parameter(location(1).root, scalar, StructuralAccess::MutableBorrow),
            DescriptorPlace::local(location(2).root),
        ],
        BTreeMap::from([(location(1).root, scalar), (location(2).root, reference)]),
        BTreeSet::from([(entry, location(1), location(2))]),
    );
    caller.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                definitions: vec![location(2)],
                derivations: vec![(location(1), location(2))],
                successors: vec![DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::from([]),
                    definitions: Vec::new(),
                    edge: None,
                    effects: Vec::new(),
                    target: call_at,
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                }],
                ..Default::default()
            },
        ),
        (call_at, DescriptorFlowStep::default()),
    ])
    .into();
    caller.normal_exits = vec![call_at];
    caller
        .insert_call(
            call_at,
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![Some(location(2))],
                argument_contents: vec![Some(DescriptorContentsQuery::from_location(&location(2)))],
                result: None,
            },
        )
        .unwrap();
    let mut callee = bare_machine(
        callee_id,
        vec![parameter(
            location(1).root,
            reference,
            StructuralAccess::Owned,
        )],
        BTreeMap::from([(location(1).root, reference)]),
        BTreeSet::new(),
    );
    let mut written = location(1);
    written.path.push(DescriptorPathSegment::Referent);
    callee.flow = FlatIdMap::from([(
        entry,
        DescriptorFlowStep {
            definitions: vec![written.clone()],
            ..Default::default()
        },
    )])
    .into();
    let graph = [caller, callee];
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert_eq!(
        analysis.write_frame(caller_id).unwrap(),
        Some(vec![StorageWriteTarget::Storage(location(1))])
    );
}

#[test]
fn cleanup_actions_apply_in_order_at_their_real_edge_and_normal_exit() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, EdgeId};
    let identity = MachineId::new(1).unwrap();
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let types = [
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let entry = (BlockId::new(1).unwrap(), 0);
    let left = (BlockId::new(2).unwrap(), 0);
    let right = (BlockId::new(3).unwrap(), 0);
    let edge = |raw| EdgeId::new(raw).unwrap();
    let owner = |raw, action_ordinal| DescriptorInvocationOwner::Cleanup {
        edge: edge(raw),
        action_ordinal,
    };
    let mut machine = bare_machine(
        identity,
        (1..=3)
            .enumerate()
            .map(|(position, raw)| {
                DescriptorPlace::parameter(
                    location(raw).root,
                    position,
                    StructuralAccess::MutableBorrow,
                    reference,
                )
            })
            .collect(),
        (1..=3).map(|raw| (location(raw).root, reference)).collect(),
        BTreeSet::new(),
    );
    machine.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                successors: [(1, left), (2, right)]
                    .into_iter()
                    .map(|(raw, target)| DescriptorFlowEdge {
                        borrowed_header_ends: std::sync::Arc::from([]),
                        effects: Vec::new(),
                        edge: Some(edge(raw)),
                        target,
                        definitions: Vec::new(),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    })
                    .collect(),
                ..Default::default()
            },
        ),
        (left, DescriptorFlowStep::default()),
        (right, DescriptorFlowStep::default()),
    ])
    .into();
    machine.normal_exits = vec![left, right];
    let copy = |owner, destination, source| DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Provider {
            results: Vec::new(),
            invalidates_contents: false,
            write_effect: ProviderWriteEffect::Opaque,
            effects: vec![DescriptorStoredEffect {
                parameter: 0,
                steps: Vec::new(),
                origins: vec![DescriptorStoredOrigin::IncomingSlot {
                    position: 1,
                    path: Vec::new(),
                }],
            }],
        },
        arguments: vec![Some(location(destination)), Some(location(source))],
        argument_contents: vec![
            Some(DescriptorContentsQuery::from_location(&location(
                destination,
            ))),
            Some(DescriptorContentsQuery::from_location(&location(source))),
        ],
        result: None,
    };
    machine.insert_call(entry, copy(owner(1, 0), 1, 2)).unwrap();
    // A single cleanup on the left must prevent sharing across the entire branch.
    {
        let mut dataflow = DescriptorDataflow::with_slot_kind(
            &types,
            std::slice::from_ref(&machine),
            DescriptorSlotKind::References,
        );
        let states = dataflow.states(identity, 0).unwrap();
        assert!(states[&left] != states[&right]);
        assert!(states[&right] == states[&entry]);
        assert!(!std::ptr::eq(&states[&right], &states[&entry]));
        assert_eq!(
            dataflow.read(&machine, &states[&left], &location(1)),
            Some(OriginSet::from([Origin::Incoming(location(2))]))
        );
    }
    machine.insert_call(entry, copy(owner(1, 2), 3, 1)).unwrap();
    machine.insert_call(entry, copy(owner(2, 0), 3, 1)).unwrap();
    machine.insert_call(right, copy(owner(3, 0), 1, 2)).unwrap();
    let consumer_id = MachineId::new(2).unwrap();
    let mut consumer = bare_machine(
        consumer_id,
        vec![DescriptorPlace::parameter(
            location(1).root,
            0,
            StructuralAccess::SharedBorrow,
            reference,
        )],
        BTreeMap::from([(location(1).root, reference)]),
        BTreeSet::new(),
    );
    consumer.flow.insert(entry, DescriptorFlowStep::default());
    let observe = |owner| DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Machine(consumer_id),
        arguments: vec![Some(location(1))],
        argument_contents: vec![Some(DescriptorContentsQuery::from_location(&location(1)))],
        result: None,
    };
    machine.insert_call(entry, observe(owner(1, 3))).unwrap();
    machine.insert_call(entry, observe(owner(2, 1))).unwrap();
    let graph = [machine, consumer];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::References);
    dataflow.prepare_states(identity).unwrap();
    let expected = |raw| Some(OriginSet::from([Origin::Incoming(location(raw))]));
    let value = |state: &State, raw| dataflow.read(&graph[0], state, &location(raw));
    assert_eq!(
        value(
            dataflow
                .invocation_state(identity, entry, owner(1, 0))
                .unwrap(),
            1
        ),
        expected(1)
    );
    assert_eq!(
        value(
            dataflow
                .invocation_state(identity, entry, owner(1, 2))
                .unwrap(),
            1
        ),
        expected(2)
    );
    assert_eq!(
        value(
            dataflow
                .invocation_state(identity, entry, owner(2, 0))
                .unwrap(),
            1
        ),
        expected(1)
    );
    let entries = &dataflow
        .snapshots
        .get(&identity)
        .unwrap()
        .ready()
        .unwrap()
        .before;
    assert_eq!(value(entries.get(&left).unwrap(), 3), expected(2));
    assert_eq!(value(entries.get(&right).unwrap(), 3), expected(1));
    assert_eq!(value(entries.get(&right).unwrap(), 1), expected(1));
    let completed = &dataflow
        .snapshots
        .get(&identity)
        .unwrap()
        .ready()
        .unwrap()
        .normal_exits;
    assert_eq!(value(completed.get(&right).unwrap(), 1), expected(2));
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    let incoming = DescriptorSourceOrigin::IncomingSlot(location(1));
    assert_eq!(
        analysis.substitute_call_source_at(identity, entry, owner(1, 3), &incoming),
        Some(vec![DescriptorSourceOrigin::IncomingSlot(location(2))])
    );
    assert_eq!(
        analysis.substitute_call_source_at(identity, entry, owner(2, 1), &incoming),
        Some(vec![DescriptorSourceOrigin::IncomingSlot(location(1))])
    );
    assert!(
        analysis
            .substitute_call_source(identity, entry, &incoming)
            .is_none()
    );
    let mut referent = location(1);
    referent.path.push(DescriptorPathSegment::Referent);
    for (action, source) in [
        (owner(1, 3), location(2).root),
        (owner(2, 1), location(1).root),
    ] {
        assert_eq!(
            analysis
                .captured_storage_family_at(identity, entry, action, &referent)
                .unwrap(),
            vec![DescriptorCallOrigin::Argument {
                source,
                projection: Projection::new(&[StructuralPathSegment::Referent]),
            }],
            "cleanup must use its own prefix prestate at the shared position"
        );
    }
    assert_eq!(
        analysis.captured_storage_family_at(identity, entry, owner(1, 99), &referent),
        Err("captured storage action has no reachable prestate")
    );
    let flow = analysis.flow_arc(identity).unwrap();
    let edges = &flow.get(&entry).unwrap().successors;
    assert_eq!(
        edges[0]
            .effects
            .iter()
            .map(|(owner, _)| *owner)
            .collect::<Vec<_>>(),
        [owner(1, 0), owner(1, 2), owner(1, 3)]
    );
    assert_eq!(
        edges[1]
            .effects
            .iter()
            .map(|(owner, _)| *owner)
            .collect::<Vec<_>>(),
        [owner(2, 0), owner(2, 1)]
    );
}

#[test]
fn a_backedge_cannot_make_a_replaced_descriptor_preserve_its_input() {
    use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
    use semantic_vocabulary::{BlockId, OperationId};

    let caller_id = MachineId::new(1).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let view = StructuralTypeId::new(1).unwrap();
    let types = vec![StructuralTypeDeclaration {
        shape: StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
        ..scalar_type(1)
    }];
    let stored = location(1);
    let replacement = location(2);
    let entry = (BlockId::new(1).unwrap(), 0);
    let exit = (BlockId::new(2).unwrap(), 0);
    let replace = (BlockId::new(3).unwrap(), 0);
    let edge = |target| DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        effects: Vec::new(),
        edge: None,
        definitions: Vec::new(),
        target,
        parameters: vec![],
        bindings: vec![],
    };
    let machine = |id| {
        bare_machine(
            id,
            [
                (&stored, StructuralAccess::MutableBorrow),
                (&replacement, StructuralAccess::SharedBorrow),
            ]
            .into_iter()
            .enumerate()
            .map(|(position, (place, access))| {
                DescriptorPlace::parameter(place.root, position, access, view)
            })
            .collect(),
            BTreeMap::from([(stored.root, view), (replacement.root, view)]),
            BTreeSet::new(),
        )
    };
    let mut caller = machine(caller_id);
    caller.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                successors: vec![edge(exit)],
                ..Default::default()
            },
        ),
        (exit, DescriptorFlowStep::default()),
    ])
    .into();
    caller.normal_exits = vec![exit];
    caller
        .insert_call(
            entry,
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                target: DescriptorInvocationTarget::Machine(callee_id),
                arguments: vec![Some(stored.clone()), Some(replacement.clone())],
                argument_contents: vec![
                    Some(DescriptorContentsQuery::from_location(&stored)),
                    Some(DescriptorContentsQuery::from_location(&replacement)),
                ],
                result: None,
            },
        )
        .unwrap();
    let mut callee = machine(callee_id);
    callee.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                successors: vec![edge(exit), edge(replace)],
                ..Default::default()
            },
        ),
        (exit, DescriptorFlowStep::default()),
        (
            replace,
            DescriptorFlowStep {
                definitions: vec![stored.clone()],
                derivations: vec![(replacement.clone(), stored.clone())],
                successors: vec![edge(entry)],
                ..Default::default()
            },
        ),
    ])
    .into();
    callee.normal_exits = vec![exit];
    let graph = vec![caller, callee];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let states = dataflow.states(callee_id, 0).unwrap();
    let initial = dataflow.initial(&graph[1]).unwrap();
    let original = dataflow.read(&graph[1], &initial, &stored).unwrap();
    let joined_entry = dataflow.read(&graph[1], &states[&entry], &stored).unwrap();
    let returned = dataflow.read(&graph[1], &states[&exit], &stored).unwrap();
    // Both routes reach the return. The fixed-point entry already
    // includes the replacement and cannot stand for invocation entry.
    assert_eq!(original.len(), 1);
    assert_eq!(joined_entry.len(), 2);
    assert_ne!(joined_entry, original);
    assert_eq!(joined_entry, returned);

    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert!(
        !analysis
            .call_preserves_descriptor_storage(caller_id, entry, 0, &[])
            .unwrap()
    );
}

#[test]
fn referent_contents_keep_the_pointer_backing_origin() {
    let scalar = StructuralTypeId::new(1).unwrap();
    let carrier = StructuralTypeId::new(2).unwrap();
    let types = vec![
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let parameter = location(1);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![DescriptorPlace::parameter(
            parameter.root,
            0,
            StructuralAccess::MutableBorrow,
            carrier,
        )],
        BTreeMap::from([(parameter.root, carrier)]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let state = dataflow.initial(&machine).unwrap();
    let mut referent = parameter.clone();
    referent.path.push(DescriptorPathSegment::Referent);
    let query = DescriptorContentsQuery::from_location(&referent);
    let pointer = dataflow.read(&machine, &state, &parameter);
    assert_eq!(
        pointer,
        Some(OriginSet::from([Origin::Incoming(parameter.clone())]))
    );
    assert_eq!(dataflow.read_contents(&machine, &state, &query), pointer);
}

#[test]
fn incoming_reference_aliases_keep_the_original_referent_and_refuse_ambiguity() {
    let scalar = StructuralTypeId::new(1).unwrap();
    let carrier = StructuralTypeId::new(2).unwrap();
    let types = vec![
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::MutableBorrow),
    ];
    let original = location(1);
    let other = location(2);
    let returned = location(3);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(original.root, 0, StructuralAccess::Owned, carrier),
            DescriptorPlace::parameter(other.root, 1, StructuralAccess::Owned, carrier),
            DescriptorPlace::local(returned.root),
        ],
        BTreeMap::from([
            (original.root, carrier),
            (other.root, carrier),
            (returned.root, carrier),
        ]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let mut state = dataflow.initial(&machine).unwrap();
    state.slots_mut().insert(
        returned.clone(),
        Some(OriginSet::from([Origin::Incoming(original.clone())])),
    );
    let mut asked = returned.clone();
    asked.path.push(DescriptorPathSegment::Referent);
    let mut expected = original.clone();
    expected.path.push(DescriptorPathSegment::Referent);
    assert_eq!(
        dataflow.canonical_storage(&machine, &state, &asked, None),
        Some(expected.clone()),
    );
    let mut replacement = other.clone();
    replacement.path.push(DescriptorPathSegment::Referent);
    state.slots_mut().insert(
        original.clone(),
        Some(OriginSet::from([Origin::Storage(replacement)])),
    );
    assert_eq!(
        dataflow.canonical_storage(&machine, &state, &asked, None),
        Some(expected),
    );
    let held = dataflow
        .resolve_storage(&machine, &state, &asked, None)
        .unwrap();
    let held = dataflow
        .checked_storage_family(&machine, &state, held)
        .unwrap();
    assert_eq!(
        held,
        vec![DescriptorCallOrigin::Argument {
            source: original.root,
            projection: Projection::new(&[StructuralPathSegment::Referent]),
        }],
        "captured entry lineage survives replacement of its descriptor home"
    );
    state.slots_mut().insert(
        returned.clone(),
        Some(OriginSet::from([
            Origin::Incoming(original),
            Origin::Incoming(other),
        ])),
    );
    assert_eq!(
        dataflow.canonical_storage(&machine, &state, &asked, None),
        None
    );
    let alternatives = dataflow
        .resolve_storage(&machine, &state, &asked, None)
        .unwrap();
    assert_eq!(
        dataflow
            .checked_storage_family(&machine, &state, alternatives)
            .unwrap(),
        vec![
            DescriptorCallOrigin::Argument {
                source: location(1).root,
                projection: Projection::new(&[StructuralPathSegment::Referent])
            },
            DescriptorCallOrigin::Argument {
                source: location(2).root,
                projection: Projection::new(&[StructuralPathSegment::Referent])
            },
        ],
        "a complete incoming family preserves each original crossing"
    );
    state.slots_mut().insert(returned, None);
    let opaque = dataflow
        .resolve_storage(&machine, &state, &asked, None)
        .unwrap();
    assert!(
        dataflow
            .canonical_storage(&machine, &state, &asked, None)
            .is_some(),
        "the logical indirect coordinate is retained"
    );
    assert_eq!(
        dataflow.checked_storage_family(&machine, &state, opaque),
        Err("reference descriptor has no current origin account"),
        "a declaration does not prove completeness of the current unknown pointer"
    );
}

#[test]
fn exact_incoming_contents_keep_entry_identity_without_blessing_unknown_state() {
    let scalar = StructuralTypeId::new(1).unwrap();
    let inner = StructuralTypeId::new(2).unwrap();
    let outer = StructuralTypeId::new(3).unwrap();
    let types = vec![
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::SharedBorrow),
        reference_type(3, inner, StructuralAccess::SharedBorrow),
    ];
    let source = location(1);
    let held = location(2);
    let known = location(3);
    let unknown = location(4);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(source.root, 0, StructuralAccess::Owned, outer),
            DescriptorPlace::local(held.root),
            DescriptorPlace::arrival(known.root, StructuralAccess::SharedBorrow),
            DescriptorPlace::arrival(unknown.root, StructuralAccess::SharedBorrow),
        ],
        BTreeMap::from([
            (source.root, outer),
            (held.root, inner),
            (known.root, scalar),
            (unknown.root, scalar),
        ]),
        BTreeSet::new(),
    );
    let graph = [machine];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let machine = &graph[0];
    let mut state = dataflow.initial(machine).unwrap();
    let mut entry_descriptor = source.clone();
    entry_descriptor.path.push(DescriptorPathSegment::Referent);
    state.slots_mut().insert(
        held.clone(),
        Some(OriginSet::from([Origin::IncomingContents(
            DescriptorContentsQuery::from_location(&entry_descriptor),
            Projection::new(&[]),
        )])),
    );
    let mut asked = held.clone();
    asked.path.push(DescriptorPathSegment::Referent);
    let captured = dataflow
        .resolve_storage(machine, &state, &asked, None)
        .unwrap();
    let expected = vec![DescriptorCallOrigin::Argument {
        source: source.root,
        projection: Projection::new(&[
            StructuralPathSegment::Referent,
            StructuralPathSegment::Referent,
        ]),
    }];
    assert_eq!(
        dataflow
            .checked_storage_family(machine, &state, captured.clone())
            .unwrap(),
        expected
    );
    // The held pointer is an actual retained incoming-content value.
    // Replacing its original descriptor cannot retarget that value.
    let mut current = entry_descriptor.clone();
    current.path.push(DescriptorPathSegment::Referent);
    let incoming = dataflow
        .resolve_storage(machine, &state, &current, None)
        .unwrap();
    assert_eq!(
        dataflow
            .checked_storage_family(machine, &state, incoming)
            .unwrap(),
        expected,
        "the nested shared reference still points into the incoming argument"
    );
    let mut changed = state.clone();
    changed.slots_mut().insert(entry_descriptor, None);
    let lost = dataflow
        .resolve_storage(machine, &changed, &current, None)
        .unwrap();
    assert!(
        dataflow
            .checked_storage_family(machine, &changed, lost)
            .is_err()
    );
    state.slots_mut().insert(source.clone(), None);
    let captured_after_replacement = dataflow
        .resolve_storage(machine, &state, &asked, None)
        .unwrap();
    assert_eq!(
        dataflow
            .checked_storage_family(machine, &state, captured_after_replacement)
            .unwrap(),
        expected
    );
    let opaque = dataflow
        .resolve_storage(machine, &state, &current, None)
        .unwrap();
    assert!(
        dataflow
            .canonical_storage(machine, &state, &current, None)
            .is_some(),
        "logical indirect coordinate remains representable"
    );
    assert!(
        dataflow
            .checked_storage_family(machine, &state, opaque.clone())
            .is_err(),
        "a current unknown pointer is not a captured entry value"
    );
    assert_eq!(
        dataflow.resolved(machine, dataflow.captured_storage_origins(captured.clone())),
        Some(expected.clone()),
        "a retained incoming value can publish its captured address"
    );
    let logical = Origin::Storage(opaque.local_coordinate().unwrap().clone());
    assert_eq!(
        dataflow.resolved(machine, dataflow.captured_storage_origins(opaque.clone())),
        dataflow.resolved(machine, OriginSet::from([logical.clone()])),
        "unknown pointers retain their logical source for symbolic queries"
    );
    let parameter = |origin: &Origin| match dataflow.exported(machine, origin) {
        Some(DescriptorStoredOrigin::Parameter {
            position,
            projection,
        }) => Some((position, projection)),
        _ => None,
    };
    let expected_parameter = parameter(&logical).expect("the logical source names a parameter");
    assert_eq!(
        parameter(&Origin::CapturedStorage(opaque.clone())),
        Some(expected_parameter),
        "summary queries retain the same coordinate, without establishing a capture"
    );
    Arc::make_mut(&mut state.arrival_backing).insert(
        known.clone(),
        Some(dataflow.captured_storage_origins(captured)),
    );
    Arc::make_mut(&mut state.arrival_backing).insert(
        unknown.clone(),
        Some(dataflow.captured_storage_origins(opaque)),
    );
    state.slots_mut().insert(
        source.clone(),
        Some(OriginSet::from([Origin::Incoming(source)])),
    );
    let known_family = dataflow
        .resolve_storage(machine, &state, &known, None)
        .unwrap();
    assert_eq!(
        dataflow
            .checked_storage_family(machine, &state, known_family)
            .unwrap(),
        expected
    );
    let unknown_family = dataflow
        .resolve_storage(machine, &state, &unknown, None)
        .unwrap();
    assert!(
        dataflow
            .checked_storage_family(machine, &state, unknown_family)
            .is_err(),
        "forwarding and a later replacement cannot upgrade an unknown capture"
    );
    let mut mixed = state.arrival_backing.get(&known).unwrap().clone().unwrap();
    mixed.extend(
        state
            .arrival_backing
            .get(&unknown)
            .unwrap()
            .clone()
            .unwrap(),
    );
    Arc::make_mut(&mut state.arrival_backing).insert(known.clone(), Some(mixed));
    let mixed = dataflow
        .resolve_storage(machine, &state, &known, None)
        .unwrap();
    assert!(
        dataflow
            .checked_storage_family(machine, &state, mixed)
            .is_err(),
        "one unknown arrival poisons the family even when its logical coordinate coincides"
    );
}

#[test]
fn flow_location_checks_every_projected_origin() {
    let types = [scalar_type(1)];
    let variable = location(2);
    let source = location(1).root;
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::local(source),
            DescriptorPlace::local(variable.root),
        ],
        BTreeMap::from([(source, types[0].id), (variable.root, types[0].id)]),
        BTreeSet::new(),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::BorrowedStorage,
    );
    let state = State::default();
    assert_eq!(
        dataflow.flow_location(&machine, &state, &variable, None),
        Err(FlowLocationError::InexactReferenceBacking)
    );
    let flow = |resolution| dataflow.flow_location(&machine, &state, &variable, Some(resolution));
    let argument = |source| DescriptorCallOrigin::Argument {
        source,
        projection: Projection::new(&[]),
    };
    let stale = location(3).root;
    assert_eq!(
        flow(StorageResolution::Projected(argument(source))),
        Ok(variable.clone())
    );
    assert_eq!(
        flow(StorageResolution::Alternatives(vec![
            argument(source),
            argument(variable.root)
        ])),
        Ok(variable.clone())
    );
    let refused = Err(FlowLocationError::InvalidStorage(
        "captured storage source is absent or stale",
    ));
    assert_eq!(flow(StorageResolution::Projected(argument(stale))), refused);
    assert_eq!(
        flow(StorageResolution::Alternatives(vec![
            argument(source),
            argument(stale)
        ])),
        refused
    );
    assert_eq!(
        flow(StorageResolution::Alternatives(Vec::new())),
        Err(FlowLocationError::InvalidStorage(
            "captured storage family is empty"
        ))
    );
    assert_eq!(
        dataflow.checked_storage_family_if_active(
            &machine,
            &state,
            StorageResolution::Alternatives(Vec::new())
        ),
        Ok(None)
    );
    assert_eq!(
        flow(StorageResolution::OpaqueAlternatives(
            vec![argument(source), argument(stale)],
            "opaque"
        )),
        Err(FlowLocationError::InvalidStorage("opaque"))
    );
    assert_eq!(
        flow(StorageResolution::OpaqueProjection(
            argument(stale),
            "opaque"
        )),
        Ok(variable)
    );
}

#[test]
fn projected_reference_families_keep_the_declared_referee_type() {
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let record = StructuralTypeId::new(3).unwrap();
    let types = vec![
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::SharedBorrow),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            ..scalar_type(3)
        },
    ];
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(location(1).root, 0, StructuralAccess::SharedBorrow, scalar),
            DescriptorPlace::parameter(location(2).root, 1, StructuralAccess::SharedBorrow, record),
            DescriptorPlace::local(location(3).root),
        ],
        BTreeMap::from([
            (location(1).root, scalar),
            (location(2).root, record),
            (location(3).root, reference),
        ]),
        BTreeSet::new(),
    );
    let graph = [machine];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let machine = &graph[0];
    let mut asked = location(3);
    asked.path.push(DescriptorPathSegment::Referent);
    for retained in [false, true] {
        let mut state = dataflow.initial(machine).unwrap();
        let origin = |source| {
            let address = DescriptorCallOrigin::Argument {
                source,
                projection: Projection::new(&[]),
            };
            if retained {
                Origin::CapturedStorage(StorageResolution::Projected(address))
            } else {
                Origin::Backing(address)
            }
        };
        state.slots_mut().insert(
            location(3),
            Some(OriginSet::from([origin(location(1).root)])),
        );
        let valid = dataflow
            .resolve_storage(machine, &state, &asked, None)
            .unwrap();
        assert_eq!(
            dataflow
                .checked_storage_family(machine, &state, valid)
                .unwrap(),
            vec![DescriptorCallOrigin::Argument {
                source: location(1).root,
                projection: Projection::new(&[])
            }]
        );
        state.slots_mut().insert(
            location(3),
            Some(OriginSet::from([origin(location(2).root)])),
        );
        let invalid = dataflow
            .resolve_storage(machine, &state, &asked, None)
            .unwrap();
        let refusal = dataflow
            .checked_storage_family(machine, &state, invalid)
            .unwrap_err();
        assert!(refusal.contains("declared referee type"), "{refusal}");
    }
}

#[test]
fn an_indexed_reference_arrival_keeps_address_and_contents_separate() {
    use semantic_vocabulary::{BlockId, ObligationId, ValueId};
    let scalar = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let view = StructuralTypeId::new(3).unwrap();
    let types = [
        scalar_type(1),
        reference_type(2, scalar, StructuralAccess::SharedBorrow),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::ElementView {
                element: reference,
                access: Some(StructuralAccess::MutableBorrow),
            },
            ..scalar_type(3)
        },
    ];
    let captured = location(4);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![DescriptorPlace::arrival(
            captured.root,
            StructuralAccess::MutableBorrow,
        )],
        BTreeMap::from([
            (location(1).root, view),
            (location(2).root, scalar),
            (location(3).root, scalar),
            (captured.root, reference),
        ]),
        BTreeSet::new(),
    );
    let graph = [machine];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let address = DescriptorCallOrigin::Argument {
        source: location(1).root,
        projection: Projection::new(&[StructuralPathSegment::RuntimeIndex {
            index: ValueId::new(7).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        }])
        .at((BlockId::new(1).unwrap(), 0)),
    };
    let mut state = State::default();
    Arc::make_mut(&mut state.arrival_backing).insert(
        captured.clone(),
        Some(OriginSet::from([Origin::Backing(address.clone())])),
    );
    for referent in [location(2), location(3)] {
        let contents = OriginSet::from([Origin::Storage(referent)]);
        state
            .slots_mut()
            .insert(captured.clone(), Some(contents.clone()));
        assert_eq!(dataflow.read(&graph[0], &state, &captured), Some(contents));
        assert!(matches!(
            dataflow.resolve_storage(&graph[0], &state, &captured, None),
            Some(StorageResolution::Projected(held)) if held == address
        ));
    }
}

#[test]
fn opaque_contents_follow_the_reference_to_their_actual_input() {
    let value = StructuralTypeDeclaration {
        shape: StructuralTypeShape::TypeParameter,
        ..scalar_type(1)
    };
    let reference = reference_type(2, value.id, StructuralAccess::SharedBorrow);
    let source = location(1);
    let borrowed = location(2);
    let types = [value, reference];
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(source.root, 0, StructuralAccess::Owned, types[1].id),
            DescriptorPlace::local(borrowed.root),
        ],
        BTreeMap::from([(source.root, types[1].id), (borrowed.root, types[1].id)]),
        BTreeSet::new(),
    );
    let graph = [machine];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let machine = &graph[0];
    let mut state = dataflow.initial(machine).unwrap();
    let incoming = dataflow.read(machine, &state, &source).unwrap();
    state.slots_mut().insert(borrowed.clone(), Some(incoming));
    let packet = |mut location: DescriptorLocation| {
        location.path.extend([
            DescriptorPathSegment::Referent,
            DescriptorPathSegment::UnknownContents,
        ]);
        DescriptorContentsQuery::from_location(&location)
    };
    let query = packet(borrowed.clone());
    let expected = Origin::IncomingContents(packet(source), Projection::new(&[]));
    assert_eq!(
        dataflow.read_contents(machine, &state, &query),
        Some(OriginSet::from([expected]))
    );
    state.slots_mut().insert(borrowed, None);
    assert_eq!(dataflow.read_contents(machine, &state, &query), None);
}

#[test]
fn indexed_opaque_array_write_exports_incoming_contents_and_refuses_mismatched_type() {
    use crate::descriptors::descriptor_lifetimes::DescriptorFlowStep;
    use crate::descriptors::descriptor_results::DescriptorContentsTransfer;
    use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};
    let selector = Some(std::sync::Arc::new(ScalarTerm::value(
        ValueId::new(1).unwrap(),
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
    )));
    let t1 = StructuralTypeDeclaration {
        shape: StructuralTypeShape::TypeParameter,
        ..scalar_type(1)
    };
    let t2 = StructuralTypeDeclaration {
        shape: StructuralTypeShape::TypeParameter,
        ..scalar_type(2)
    };
    let arr1 = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: t1.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        ..scalar_type(3)
    };
    let arr2 = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: t2.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        ..scalar_type(4)
    };
    let types = [t1.clone(), t2.clone(), arr1.clone(), arr2.clone()];
    let build = |source_place: PlaceId, source_type: StructuralTypeId| {
        let dest = location(1);
        let entry = (BlockId::new(1).unwrap(), 0);
        let mut machine = bare_machine(
            MachineId::new(1).unwrap(),
            vec![
                DescriptorPlace::parameter(dest.root, 0, StructuralAccess::MutableBorrow, arr1.id),
                DescriptorPlace::parameter(
                    PlaceId::new(2).unwrap(),
                    1,
                    StructuralAccess::SharedBorrow,
                    arr2.id,
                ),
            ],
            BTreeMap::from([(dest.root, arr1.id), (PlaceId::new(2).unwrap(), arr2.id)]),
            BTreeSet::new(),
        );
        machine.normal_exits = vec![entry];
        machine.flow.insert(entry, DescriptorFlowStep::default());
        machine.contents_transfers.insert(
            entry,
            vec![DescriptorContentsTransfer {
                source: DescriptorContentsQuery {
                    root: source_place,
                    steps: vec![
                        DescriptorContentsStep::Element {
                            element: source_type,
                            selector: selector.clone(),
                        },
                        DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
                    ],
                },
                destination: DescriptorContentsQuery::from_location(&DescriptorLocation {
                    root: dest.root,
                    path: vec![
                        DescriptorPathSegment::FixedIndex(0),
                        DescriptorPathSegment::UnknownContents,
                    ],
                }),
                removes_source: false,
            }],
        );
        machine
    };

    let same = [build(PlaceId::new(1).unwrap(), t1.id)];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &same, DescriptorSlotKind::BorrowedStorage);
    let summary = dataflow.summary(MachineId::new(1).unwrap(), 0).unwrap();
    let effects = summary.effects.observed().unwrap();
    assert_eq!(effects.len(), 1);
    assert_eq!(effects[0].parameter, 0);
    assert_eq!(
        effects[0].steps,
        vec![
            DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(0)),
            DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
        ]
    );
    assert!(effects[0].origins.iter().any(|origin| matches!(
        origin,
        DescriptorStoredOrigin::IncomingContents {
            position: 0,
            steps,
            projection,
        } if *projection == Projection::new(&[])
            && steps
                == &vec![
                    DescriptorContentsStep::Element {
                        element: t1.id,
                        selector: selector.clone(),
                    },
                    DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
                ]
    )));

    let mismatched = [build(PlaceId::new(2).unwrap(), t2.id)];
    let mut dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        &mismatched,
        DescriptorSlotKind::BorrowedStorage,
    );
    assert!(dataflow.summary(MachineId::new(1).unwrap(), 0).is_none());

    // With no literal extent there are no inline slots to enumerate. Check
    // both a formal selector and a local one which cannot leave this body.
    let mut symbolic = types.clone();
    symbolic[2].shape = StructuralTypeShape::FixedArray {
        element: t1.id,
        length: terminal_psi::ArrayExtent::Parameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
        },
    };
    for selected in [selector.clone(), None] {
        let mut body = build(PlaceId::new(1).unwrap(), t1.id);
        let steps = vec![
            DescriptorContentsStep::Element {
                element: t1.id,
                selector: selected,
            },
            DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
        ];
        let transfer = &mut body.contents_transfers.get_mut(&body.entry).unwrap()[0];
        transfer.destination.steps.clone_from(&steps);
        // Read another input of the same opaque type.
        let mut inputs = symbolic.clone();
        inputs[3].shape = StructuralTypeShape::FixedArray {
            element: t1.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        };
        transfer.source.root = PlaceId::new(2).unwrap();
        let bodies = [body];
        let mut flow = DescriptorDataflow::with_slot_kind(
            &inputs,
            &bodies,
            DescriptorSlotKind::BorrowedStorage,
        );
        let summary = flow.summary(bodies[0].id, 0).unwrap();
        let [write] = summary.effects.observed().unwrap().as_slice() else {
            panic!("expected a single selected write")
        };
        assert_eq!(write.parameter, 0);
        assert_eq!(write.steps, steps);
        assert!(write.origins.iter().any(|origin| matches!(
            origin,
            DescriptorStoredOrigin::IncomingSlot { position: 1, .. }
                | DescriptorStoredOrigin::IncomingContents { position: 1, .. }
        )));
        if write.steps[0] == DescriptorContentsStep::any_element(t1.id) {
            assert!(write.origins.iter().any(|origin| matches!(
                origin,
                DescriptorStoredOrigin::IncomingContents { position: 0, .. }
            )));
        }
    }
}

#[test]
fn preparation_only_detaches_rows_with_changed_observations() {
    let types = [scalar_type(1)];
    let id = MachineId::new(1).unwrap();
    let ty = StructuralTypeId::new(1).unwrap();
    let input = location(1);
    let mut machine = bare_machine(
        id,
        vec![DescriptorPlace::local(input.root)],
        BTreeMap::from([(input.root, ty)]),
        BTreeSet::new(),
    );
    let entry = machine.entry;
    let exit = (entry.0, 1);
    let mut start = flow_step([exit]);
    start.replace_value_inputs([input.clone(), input.clone()]);
    machine.flow.insert(entry, start);
    machine.flow.insert(exit, flow_step([]));
    machine.normal_exits = vec![exit];
    let graph = [machine];
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    let prepared = analysis.flow_arc(id).unwrap();
    let raw = &graph[0].flow;
    assert_eq!(raw[&entry].inputs.len(), 2);
    assert_eq!(
        prepared[&entry].observed_inputs().collect::<Vec<_>>(),
        [&input]
    );
    assert!(!std::ptr::eq(&raw[&entry], &prepared[&entry]));
    assert!(std::ptr::eq(&raw[&exit], &prepared[&exit]));
    assert_eq!(
        prepared.iter().map(|(&at, _)| at).collect::<Vec<_>>(),
        [entry, exit]
    );
    let mut loan = std::sync::Arc::clone(&prepared);
    std::sync::Arc::make_mut(&mut loan)
        .get_mut(&exit)
        .unwrap()
        .may_escape = true;
    assert!(!raw[&exit].may_escape);
    assert!(!prepared[&exit].may_escape);
    assert!(loan[&exit].may_escape);
    assert_eq!(loan[&entry].inputs.len(), 1);
}

#[test]
fn residence_captures_share_the_prepared_flow() {
    use crate::descriptor_lifetimes::DescriptorResidenceRules;

    let types = [scalar_type(1)];
    let id = MachineId::new(1).unwrap();
    let ty = StructuralTypeId::new(1).unwrap();
    let mut machine = bare_machine(
        id,
        vec![
            DescriptorPlace::local(location(1).root),
            DescriptorPlace::local(location(2).root),
        ],
        BTreeMap::from([(location(1).root, ty), (location(2).root, ty)]),
        BTreeSet::new(),
    );
    let entry = machine.entry;
    machine.flow.insert(entry, flow_step([]));
    let graph = [machine];
    let mut analysis = DescriptorAnalysis::with_reference_slots(&types, &graph);
    let base = analysis.flow_arc(id).unwrap();
    let mut rules = DescriptorResidenceRules::default();
    rules.insert_capture(entry, location(1), location(2));
    let flow = analysis
        .residence_flow_if_needed(id, &mut rules)
        .unwrap()
        .unwrap();
    assert!(std::sync::Arc::ptr_eq(&base, &flow));
    assert!(rules.contains_capture(entry, &location(1), &location(2)));
    assert!(base[&entry].derivations.is_empty());
    assert!(std::ptr::eq(&base[&entry], &graph[0].flow[&entry]));
}

fn arrival_graph(access: StructuralAccess) -> (DescriptorMachine, DescriptorPosition) {
    use crate::descriptors::descriptor_lifetimes::{
        DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowStep,
    };
    let parameter = location(1);
    let arrival = location(2);
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let mut machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(parameter.root, 0, access, structural_type_id),
            DescriptorPlace::arrival(arrival.root, access),
        ],
        BTreeMap::from([
            (parameter.root, structural_type_id),
            (arrival.root, structural_type_id),
        ]),
        BTreeSet::new(),
    );
    let target = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    machine.flow.insert(
        machine.entry,
        DescriptorFlowStep {
            successors: vec![DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::from([]),
                edge: None,
                effects: Vec::new(),
                definitions: Vec::new(),
                target,
                parameters: vec![arrival.clone()],
                bindings: vec![
                    DescriptorFlowBinding::new(parameter.clone(), arrival.clone(), access, access)
                        .unwrap(),
                ],
            }],
            ..Default::default()
        },
    );
    machine.flow.insert(target, DescriptorFlowStep::default());
    (machine, target)
}

#[test]
fn an_owned_arrival_preserves_the_lender_of_an_erased_lifetime() {
    let types = [StructuralTypeDeclaration {
        shape: StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
        has_erased_lifetimes: true,
        ..scalar_type(1)
    }];
    let (machine, target) = arrival_graph(StructuralAccess::Owned);
    let graph = [machine];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let states = dataflow.states(graph[0].id, 0).unwrap();
    assert_eq!(
        dataflow.read(&graph[0], &states[&target], &location(2)),
        Some(OriginSet::from([Origin::Incoming(location(1))])),
    );
}

#[test]
fn an_opaque_arrival_keeps_its_input_loan_observations() {
    use crate::descriptors::descriptor_lifetimes::DescriptorFlowSource;
    let parameter = location(1);
    let arrival = location(2);
    let types = [StructuralTypeDeclaration {
        shape: StructuralTypeShape::TypeParameter,
        ..scalar_type(1)
    }];
    let (machine, target) = arrival_graph(StructuralAccess::MutableBorrow);
    let mut graph = [machine];
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let states = dataflow
        .states(graph[0].id, 0)
        .expect("the generic header accepts this borrow");
    let packet = |mut place: DescriptorLocation| {
        place.path.push(DescriptorPathSegment::UnknownContents);
        place
    };
    assert_eq!(
        dataflow.read(&graph[0], &states[&target], &packet(arrival)),
        Some(OriginSet::from([Origin::Incoming(packet(
            parameter.clone()
        ))])),
    );

    let entry = graph[0].entry;
    graph[0].flow.get_mut(&entry).unwrap().successors[0].bindings[0].source =
        DescriptorFlowSource::Unavailable(parameter.root);
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    assert!(dataflow.states(graph[0].id, 0).is_none());
}

#[test]
fn indexed_arrival_captures_backing_before_descriptor_replacement() {
    for contents_available in [true, false] {
        check_indexed_arrival_capture(contents_available);
    }
}

fn check_indexed_arrival_capture(contents_available: bool) {
    use crate::descriptors::descriptor_lifetimes::{
        DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    };
    use semantic_vocabulary::{BlockId, ObligationId, ValueId};
    let scalar = StructuralTypeId::new(1).unwrap();
    let view = StructuralTypeId::new(2).unwrap();
    let types = vec![
        scalar_type(1),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::ElementView {
                element: scalar,
                access: Some(StructuralAccess::MutableBorrow),
            },
            ..scalar_type(2)
        },
    ];
    let source = location(1);
    let replacement = location(2);
    let captured = location(3);
    let descriptor_alias = location(4);
    let forwarded = location(5);
    let entry = (BlockId::new(1).unwrap(), 0);
    let target = (BlockId::new(2).unwrap(), 0);
    let forwarded_target = (BlockId::new(3).unwrap(), 0);
    let mut machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(source.root, 0, StructuralAccess::MutableBorrow, view),
            DescriptorPlace::parameter(replacement.root, 1, StructuralAccess::MutableBorrow, view),
            DescriptorPlace::arrival(captured.root, StructuralAccess::MutableBorrow),
            DescriptorPlace::arrival(descriptor_alias.root, StructuralAccess::MutableBorrow),
            DescriptorPlace::arrival(forwarded.root, StructuralAccess::MutableBorrow),
        ],
        BTreeMap::from([
            (source.root, view),
            (replacement.root, view),
            (captured.root, scalar),
            (descriptor_alias.root, view),
            (forwarded.root, scalar),
        ]),
        BTreeSet::new(),
    );
    let index = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(7).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    };
    let projection = Projection::new(std::slice::from_ref(&index)).at(entry);
    let mut binding = DescriptorFlowBinding::new(
        DescriptorFlowSource::from_query(
            source.root,
            Some(DescriptorContentsQuery {
                root: source.root,
                steps: vec![
                    crate::descriptor_lifetimes::DescriptorContentsStep::any_element(scalar),
                ],
            }),
        ),
        captured.clone(),
        StructuralAccess::MutableBorrow,
        StructuralAccess::MutableBorrow,
    )
    .unwrap();
    binding.captured_storage = Some((source.clone(), projection.clone()));
    machine.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                successors: vec![DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::from([]),
                    edge: None,
                    effects: Vec::new(),
                    definitions: Vec::new(),
                    target,
                    parameters: vec![captured.clone(), descriptor_alias.clone()],
                    bindings: vec![
                        binding,
                        DescriptorFlowBinding::new(
                            source.clone(),
                            descriptor_alias.clone(),
                            StructuralAccess::MutableBorrow,
                            StructuralAccess::MutableBorrow,
                        )
                        .unwrap(),
                    ],
                }],
                ..Default::default()
            },
        ),
        (
            target,
            DescriptorFlowStep {
                successors: vec![DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::from([]),
                    edge: None,
                    effects: Vec::new(),
                    definitions: Vec::new(),
                    target: forwarded_target,
                    parameters: vec![forwarded.clone()],
                    bindings: vec![
                        DescriptorFlowBinding::new(
                            captured.clone(),
                            forwarded.clone(),
                            StructuralAccess::MutableBorrow,
                            StructuralAccess::MutableBorrow,
                        )
                        .unwrap(),
                    ],
                }],
                ..DescriptorFlowStep::default()
            },
        ),
        (forwarded_target, DescriptorFlowStep::default()),
    ])
    .into();
    let mut graph = vec![machine];
    if !contents_available {
        graph[0].flow.get_mut(&entry).unwrap().successors[0].bindings[0].source =
            DescriptorFlowSource::Unavailable(source.root);
    }
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let states = dataflow.states(graph[0].id, 0).unwrap();
    let expected = DescriptorCallOrigin::Argument {
        source: source.root,
        projection: projection.clone(),
    };
    assert!(
        matches!(
            dataflow.resolve_storage(&graph[0], &states[&forwarded_target], &forwarded, None),
            Some(StorageResolution::Projected(held)) if held == expected
        ),
        "a second borrowed-header edge preserves the original captured projection"
    );
    let mut after = states[&target].clone();
    assert!(
        matches!(
            dataflow.resolve_storage(&graph[0], &after, &descriptor_alias, None),
            Some(StorageResolution::Unique(_))
        ),
        "descriptor value transport must remain distinct from captured referent storage"
    );
    // Replacing the descriptor home cannot retarget its captured child.
    let new_origin = after.slots.get(&replacement).unwrap().clone();
    after.slots_mut().insert(source.clone(), new_origin);
    after.slots_mut().insert(
        captured.clone(),
        Some(OriginSet::from([Origin::Storage(replacement.clone())])),
    );
    let StorageResolution::Projected(DescriptorCallOrigin::Argument {
        source: original,
        projection: held,
    }) = dataflow
        .resolve_storage(&graph[0], &after, &captured, None)
        .unwrap()
    else {
        panic!("indexed arrival must retain its original projected backing");
    };
    assert_eq!(original, source.root);
    assert_eq!(held, projection);
    assert_eq!(held.captured_storage_path(), Some(vec![index.clone()]));
    assert!(
        Projection::new(std::slice::from_ref(&index))
            .captured_storage_path()
            .is_none()
    );
    assert!(
        held.clone()
            .without_runtime_coordinates()
            .captured_storage_path()
            .is_none()
    );
    let mut missing = after.clone();
    Arc::make_mut(&mut missing.arrival_backing).insert(captured.clone(), None);
    let mut joined_missing = after.clone();
    assert!(merge_state(
        std::iter::empty(),
        &mut joined_missing,
        &missing
    ));
    assert!(
        dataflow
            .resolve_storage(&graph[0], &joined_missing, &captured, None)
            .is_none()
    );
    Arc::make_mut(&mut after.arrival_backing).insert(
        captured.clone(),
        Some(OriginSet::from([
            Origin::Backing(DescriptorCallOrigin::Argument {
                source: source.root,
                projection: held.clone(),
            }),
            Origin::Backing(DescriptorCallOrigin::Argument {
                source: replacement.root,
                projection: held,
            }),
        ])),
    );
    assert!(matches!(
        dataflow.resolve_storage(&graph[0], &after, &captured, None),
        Some(StorageResolution::Alternatives(_))
    ));
    let case_storage = super::case_flow::Storage::new(&dataflow, &graph[0]);
    let edge = &graph[0].flow[&target].successors[0];
    for (alternative, before) in [&joined_missing, &after].into_iter().enumerate() {
        let arrived = dataflow
            .transfer_edge(
                &graph[0],
                before,
                before,
                edge,
                &case_storage,
                &DescriptorReadDepth::at(&graph[0], before, None),
            )
            .unwrap();
        let resolution = dataflow.resolve_storage(&graph[0], &arrived, &forwarded, None);
        if alternative == 0 {
            assert!(
                resolution.is_none(),
                "forwarding cannot establish missing backing"
            );
        } else {
            // Complete alternatives now survive forwarding. They are
            // not one backing from which a singular query may choose.
            let family = dataflow
                .checked_storage_family(&graph[0], &arrived, resolution.unwrap())
                .unwrap();
            assert_eq!(
                family,
                vec![
                    DescriptorCallOrigin::Argument {
                        source: source.root,
                        projection: projection.clone()
                    },
                    DescriptorCallOrigin::Argument {
                        source: replacement.root,
                        projection: projection.clone()
                    },
                ]
            );
        }
    }
    drop(dataflow);
    let mut other = graph[0].flow[&entry].successors[0].clone();
    other.bindings[0].captured_storage.as_mut().unwrap().0 = replacement.clone();
    graph[0]
        .flow
        .get_mut(&entry)
        .unwrap()
        .successors
        .push(other);
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    for (point, location) in [(target, &captured), (forwarded_target, &forwarded)] {
        assert_eq!(
            analysis
                .captured_storage_family(graph[0].id, point, location)
                .unwrap()
                .len(),
            2
        );
        assert!(
            analysis
                .storage_projection(graph[0].id, point, location)
                .is_none(),
            "forwarding cannot establish one backing from competing captures"
        );
    }
}

/// Trace the two actual edge bindings that a mixed input/captured
/// arrival produces, then forward the same address through another header.
fn mixed_storage_arrival() -> (Vec<StructuralTypeDeclaration>, DescriptorMachine) {
    use crate::descriptor_lifetimes::{
        DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    };
    use semantic_vocabulary::{BlockId, ObligationId, ValueId};
    let scalar = StructuralTypeId::new(1).unwrap();
    let view = StructuralTypeId::new(2).unwrap();
    let types = vec![
        scalar_type(1),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::ElementView {
                element: scalar,
                access: Some(StructuralAccess::SharedBorrow),
            },
            ..scalar_type(2)
        },
    ];
    let source = location(1);
    let independent = location(2);
    let captured = location(3);
    let forwarded = location(4);
    let entry = (BlockId::new(1).unwrap(), 0);
    let join = (BlockId::new(2).unwrap(), 0);
    let exit = (BlockId::new(3).unwrap(), 0);
    let mut machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(source.root, 0, StructuralAccess::SharedBorrow, view),
            DescriptorPlace::parameter(independent.root, 1, StructuralAccess::SharedBorrow, scalar),
            DescriptorPlace::arrival(captured.root, StructuralAccess::SharedBorrow),
            DescriptorPlace::arrival(forwarded.root, StructuralAccess::SharedBorrow),
        ],
        BTreeMap::from([
            (source.root, view),
            (independent.root, scalar),
            (captured.root, scalar),
            (forwarded.root, scalar),
        ]),
        BTreeSet::new(),
    );
    let mut indexed = DescriptorFlowBinding::new(
        DescriptorFlowSource::from_query(
            source.root,
            Some(DescriptorContentsQuery {
                root: source.root,
                steps: vec![
                    crate::descriptor_lifetimes::DescriptorContentsStep::any_element(scalar),
                ],
            }),
        ),
        captured.clone(),
        StructuralAccess::SharedBorrow,
        StructuralAccess::SharedBorrow,
    )
    .unwrap();
    indexed.captured_storage = Some((
        source.clone(),
        Projection::new(&[StructuralPathSegment::RuntimeIndex {
            index: ValueId::new(7).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        }])
        .at(entry),
    ));
    let edge = |target, parameter: DescriptorLocation, binding| DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        edge: None,
        effects: Vec::new(),
        definitions: Vec::new(),
        target,
        parameters: vec![parameter],
        bindings: vec![binding],
    };
    machine.flow = FlatIdMap::from([
        (
            entry,
            DescriptorFlowStep {
                successors: vec![
                    edge(join, captured.clone(), indexed),
                    edge(
                        join,
                        captured.clone(),
                        DescriptorFlowBinding::new(
                            independent,
                            captured.clone(),
                            StructuralAccess::SharedBorrow,
                            StructuralAccess::SharedBorrow,
                        )
                        .unwrap(),
                    ),
                ],
                ..Default::default()
            },
        ),
        (
            join,
            DescriptorFlowStep {
                inputs: vec![(Some(captured.clone()), None)],
                successors: vec![edge(
                    exit,
                    forwarded.clone(),
                    DescriptorFlowBinding::new(
                        captured,
                        forwarded,
                        StructuralAccess::SharedBorrow,
                        StructuralAccess::SharedBorrow,
                    )
                    .unwrap(),
                )],
                ..Default::default()
            },
        ),
        (exit, DescriptorFlowStep::default()),
    ])
    .into();
    machine.normal_exits = vec![exit];
    (types, machine)
}

#[test]
fn complete_storage_family_keeps_mixed_arrivals_and_forwarding() {
    let (types, machine) = mixed_storage_arrival();
    let graph = [machine];
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    let entry = graph[0].entry;
    let expected = BTreeSet::from([
        DescriptorCallOrigin::Argument {
            source: location(1).root,
            projection: graph[0].flow[&entry].successors[0].bindings[0]
                .captured_storage
                .as_ref()
                .unwrap()
                .1
                .clone(),
        },
        DescriptorCallOrigin::Argument {
            source: location(2).root,
            projection: Projection::new(&[]),
        },
    ])
    .into_iter()
    .collect::<Vec<_>>();
    let flow = analysis
        .flow_arc(graph[0].id)
        .expect("complete addresses retain the local reference variable");
    let join = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    assert!(
        flow[&join]
            .observed_inputs()
            .any(|input| *input == location(3))
    );
    for (block, descriptor) in [(2, location(3)), (3, location(4))] {
        let point = (semantic_vocabulary::BlockId::new(block).unwrap(), 0);
        let actual = analysis
            .captured_storage_family(graph[0].id, point, &descriptor)
            .unwrap();
        assert_eq!(
            actual, expected,
            "every real edge's captured address must survive"
        );
        assert_eq!(
            analysis
                .captured_storage_family(graph[0].id, point, &descriptor)
                .unwrap(),
            actual,
            "the existing query memo must preserve the complete family"
        );
        assert!(analysis.location(graph[0].id, point, &descriptor).is_none());
        assert!(
            analysis
                .storage_projection(graph[0].id, point, &descriptor)
                .is_none(),
            "a complete family is not one exact incoming loan"
        );
    }
}

#[test]
fn a_returned_element_family_keeps_its_slice_bounds_and_requires_a_live_capture() {
    let scalar = scalar_type(1);
    let array = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: scalar.id,
            length: terminal_psi::ArrayExtent::Literal(8),
        },
        ..scalar_type(2)
    };
    let types = [scalar, array];
    let root = location(1).root;
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let variable = semantic_vocabulary::ValueId::new(3).unwrap();
    let window = Projection::window(
        semantic_vocabulary::ValueId::new(1).unwrap(),
        semantic_vocabulary::ValueId::new(2).unwrap(),
        at,
    );
    let indexed = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index: variable,
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    }]);
    let literals = |value: semantic_vocabulary::ValueId| match value.get() {
        1 => Some(2),
        2 => Some(5),
        _ => None,
    };
    let array_id = types[1].id;
    let result = window
        .then(&indexed.clone().at(at))
        .without_runtime_coordinates_with(literals, |position| position == at);
    assert!(result.captured_address_path().is_err());
    assert_eq!(
        result
            .returned_element_addresses(&types, root, array_id)
            .map(|paths| paths.iter().map(|path| path.to_vec()).collect::<Vec<_>>()),
        Some(
            (2..5)
                .map(|index| vec![StructuralPathSegment::FixedIndex(index)])
                .collect()
        )
    );
    for missing in [
        window.then(&indexed),
        window.then(&indexed.clone().at((at.0, 1))),
        indexed.at(at).without_captured_address(),
    ] {
        assert!(
            missing
                .without_runtime_coordinates_with(literals, |position| position == at)
                .returned_element_addresses(&types, root, array_id)
                .is_none()
        );
    }
}

/// `slice[index] = value` stores through a header bound to one element. The
/// header's backing is a captured address into the collection, so the store
/// may have reached any member of a fixed collection and nothing outside it.
#[test]
fn a_store_through_a_captured_element_names_every_member_of_a_fixed_collection() {
    use semantic_vocabulary::{BlockId, ObligationId, ValueId};
    let element = scalar_type(1);
    let fixed = StructuralTypeDeclaration {
        shape: StructuralTypeShape::FixedArray {
            element: element.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        ..scalar_type(2)
    };
    // A slice has no member list to enumerate.
    let open = StructuralTypeDeclaration {
        shape: StructuralTypeShape::ElementView {
            element: element.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
        ..scalar_type(2)
    };
    let owner = location(1);
    let header = location(4);
    let at = (BlockId::new(1).unwrap(), 0);
    let indexed = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(7).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    }]);
    let window = Projection::window(ValueId::new(8).unwrap(), ValueId::new(9).unwrap(), at);
    let members = (0..2)
        .map(|index| DescriptorLocation {
            root: owner.root,
            path: vec![DescriptorPathSegment::FixedIndex(index)],
        })
        .collect::<Vec<_>>();
    for (collection, projection, expected) in [
        (fixed.clone(), indexed.clone().at(at), Some(members)),
        (open, indexed.clone().at(at), None),
        (fixed.clone(), window.then(&indexed.clone().at(at)), None),
        (fixed, indexed.at((at.0, 1)), None),
    ] {
        let types = [element.clone(), collection];
        let mut machine = bare_machine(
            MachineId::new(1).unwrap(),
            vec![
                DescriptorPlace::local(owner.root),
                DescriptorPlace::arrival(header.root, StructuralAccess::MutableBorrow),
            ],
            BTreeMap::from([(owner.root, types[1].id), (header.root, types[0].id)]),
            BTreeSet::new(),
        );
        machine.flow.insert(at, Default::default());
        let graph = [machine];
        let dataflow =
            DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
        let mut state = State::default();
        state.slots_mut().insert(
            owner.clone(),
            Some(OriginSet::from([Origin::Storage(owner.clone())])),
        );
        Arc::make_mut(&mut state.arrival_backing).insert(
            header.clone(),
            Some(OriginSet::from([Origin::Backing(
                DescriptorCallOrigin::Argument {
                    source: owner.root,
                    projection,
                },
            )])),
        );
        assert_eq!(
            dataflow.storage_origins(&graph[0], &state, &header),
            expected
        );
    }
}

#[test]
fn complete_storage_family_refuses_missing_capture_unknown_and_stale_inputs() {
    let (types, machine) = mixed_storage_arrival();
    let point = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    let captured = location(3);
    for mutation in 0..5 {
        let (_, mut changed) = mixed_storage_arrival();
        match mutation {
            0 => {
                let (_, projection) = changed.flow.get_mut(&changed.entry).unwrap().successors[0]
                    .bindings[0]
                    .captured_storage
                    .as_mut()
                    .unwrap();
                *projection = Projection::new(&projection.path);
            }
            1 => {
                let (_, projection) = changed.flow.get_mut(&changed.entry).unwrap().successors[0]
                    .bindings[0]
                    .captured_storage
                    .as_mut()
                    .unwrap();
                *projection = projection.clone().without_runtime_coordinates();
            }
            2 => {
                changed.flow.get_mut(&changed.entry).unwrap().successors[1].bindings[0].source =
                    crate::descriptor_lifetimes::DescriptorFlowSource::Unavailable(
                        location(2).root,
                    );
            }
            3 => {
                let (_, projection) = changed.flow.get_mut(&changed.entry).unwrap().successors[0]
                    .bindings[0]
                    .captured_storage
                    .as_mut()
                    .unwrap();
                *projection = Projection::new(&projection.path)
                    .at((semantic_vocabulary::BlockId::new(99).unwrap(), 0));
            }
            _ => {
                changed.flow.get_mut(&changed.entry).unwrap().successors[0].bindings[0]
                    .captured_storage
                    .as_mut()
                    .unwrap()
                    .0 = location(99);
            }
        }
        let graph = [changed];
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
        assert!(
            analysis
                .captured_storage_family(graph[0].id, point, &captured)
                .is_err(),
            "mutation {mutation} cannot return only the known sibling or an invented capture"
        );
        assert!(
            analysis
                .storage_projection(graph[0].id, point, &captured)
                .is_none(),
            "mutation {mutation} cannot establish a singular captured address"
        );
        assert!(
            analysis.flow_arc(graph[0].id).is_err(),
            "mutation {mutation} cannot establish reference flow"
        );
    }
    let graph = [machine];
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert_eq!(
        analysis.captured_storage_family(MachineId::new(99).unwrap(), point, &captured),
        Err("captured storage machine is absent or stale")
    );
    assert_eq!(
        analysis.captured_storage_family(
            graph[0].id,
            (semantic_vocabulary::BlockId::new(99).unwrap(), 0),
            &captured
        ),
        Err("captured storage position has no reachable snapshot")
    );
}

#[test]
fn dataflow_lookup_requires_a_unique_identity_in_any_row_order() {
    let machine = |number| {
        bare_machine(
            MachineId::new(number).unwrap(),
            Vec::new(),
            BTreeMap::new(),
            BTreeSet::new(),
        )
    };
    for identities in [
        [1, 2, 2, 4, 5, 7, 7, 20, 20, 99],
        [20, 1, 5, 4, 99, 7, 20, 2, 7, 2],
    ] {
        let rows = identities.map(machine);
        let dataflow = DescriptorDataflow::new(&[], &rows);
        for number in [1, 2, 3, 4, 5, 6, 7, 20, 99, 100] {
            let identity = MachineId::new(number).unwrap();
            let mut matches = rows.iter().filter(|row| row.id == identity);
            let expected = matches.next().filter(|_| matches.next().is_none());
            assert_eq!(
                dataflow.machine(identity).map(|row| row.id),
                expected.map(|row| row.id)
            );
        }
    }
}

#[test]
fn dataflow_machine_table_preserves_sparse_and_contiguous_entries() {
    let mut table = MachineTable::new();
    for number in [1, 3, 4, 5, 6, 7, 8, 9, 2, 99] {
        let identity = MachineId::new(number).unwrap();
        assert_eq!(table.insert(identity, number * 10), None);
    }
    let ninth = MachineId::new(9).unwrap();
    assert_eq!(table.insert(ninth, 91), Some(90));
    *table.get_mut(&ninth).unwrap() += 1;
    for number in [1, 2, 3, 4, 5, 6, 7, 8, 9, 99] {
        let identity = MachineId::new(number).unwrap();
        let expected = if number == 9 { 92 } else { number * 10 };
        assert_eq!(table.get(&identity), Some(&expected));
    }
    assert!(!table.contains_key(&MachineId::new(10).unwrap()));
}

#[test]
fn storage_queries_reject_duplicate_machine_ids() {
    let (types, first) = mixed_storage_arrival();
    let (_, second) = mixed_storage_arrival();
    let id = first.id;
    let graph = [first, second];
    let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    let point = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    let captured = location(3);
    assert_eq!(
        analysis.captured_storage_family(id, point, &captured),
        Err("captured storage machine is absent or stale")
    );
    assert_eq!(analysis.location(id, point, &captured), None);
    assert_eq!(
        analysis.flow_arc(id).err(),
        Some(DescriptorGraphError::MissingOrAmbiguousMachine(id))
    );
}

#[test]
fn branch_selected_storage_keeps_every_backing_origin() {
    let tag = StructuralTypeId::new(1).unwrap();
    let empty = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
    let present = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
    let types = [StructuralTypeDeclaration {
        shape: StructuralTypeShape::Sum {
            cases: [empty, present]
                .map(|id| terminal_psi::StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id,
                    identity: terminal_psi::TerminalIdentityIndex(id.get() as u32),
                    fields: Vec::new(),
                })
                .to_vec(),
        },
        ..scalar_type(1)
    }];
    let left = location(1);
    let right = location(2);
    let selected = location(3);
    let captured = location(4);
    let position = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![
            DescriptorPlace::parameter(left.root, 0, StructuralAccess::MutableBorrow, tag),
            DescriptorPlace::parameter(right.root, 1, StructuralAccess::MutableBorrow, tag),
            DescriptorPlace::arrival(selected.root, StructuralAccess::MutableBorrow),
            DescriptorPlace::local(captured.root),
        ],
        BTreeMap::from([
            (left.root, tag),
            (right.root, tag),
            (selected.root, tag),
            (captured.root, tag),
        ]),
        BTreeSet::from([(position, selected.clone(), captured.clone())]),
    );
    let dataflow = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::References,
    );
    let origins = OriginSet::from([
        Origin::Storage(left.clone()),
        Origin::Storage(right.clone()),
    ]);
    let mut before = State::default();
    Arc::make_mut(&mut before.arrival_backing).insert(selected.clone(), Some(origins));
    let case_storage = super::case_flow::Storage::new(&dataflow, &machine);
    let facts = [&left, &right].map(|place| DescriptorCasePredicate {
        subject: DescriptorFlowSource::Location(place.clone()),
        case: empty,
    });
    for fact in &facts {
        super::case_flow::establish(&dataflow, &machine, &mut before, fact).unwrap();
    }
    let after = dataflow
        .transfer(
            &machine,
            &before,
            std::slice::from_ref(&captured),
            &[],
            [(&selected, &captured)].into_iter(),
            super::case_flow::Transfer::Operation {
                position,
                reads: &DescriptorReadDepth::at(&machine, &before, None),
            },
            &case_storage,
        )
        .unwrap();
    assert!(matches!(
        dataflow.resolve_storage(&machine, &before, &selected, None),
        Some(StorageResolution::Alternatives(_))
    ));
    // A family keeps complete address accounts for both inputs.
    // Capturing it must neither choose one input nor invent a new home.
    let held = OriginSet::from([
        Origin::Backing(DescriptorCallOrigin::Argument {
            source: left.root,
            projection: Projection::new(&[]),
        }),
        Origin::Backing(DescriptorCallOrigin::Argument {
            source: right.root,
            projection: Projection::new(&[]),
        }),
    ]);
    assert_eq!(after.slots.get(&captured), Some(&Some(held.clone())));
    assert_eq!(dataflow.read(&machine, &after, &captured), Some(held));

    // A store through the choice can change either candidate's tag.
    // Neither earlier membership can justify a later dispatch.
    for fact in &facts {
        assert!(super::case_flow::established(
            &dataflow, &machine, &before, fact
        ));
    }
    let written = dataflow
        .transfer(
            &machine,
            &before,
            std::slice::from_ref(&selected),
            &[],
            std::iter::empty(),
            super::case_flow::Transfer::Operation {
                position,
                reads: &DescriptorReadDepth::at(&machine, &before, None),
            },
            &case_storage,
        )
        .unwrap();
    for fact in &facts {
        assert!(!super::case_flow::established(
            &dataflow, &machine, &written, fact
        ));
    }
}

#[test]
fn stepping_an_owner_returns_its_original_stack_and_keeps_other_loans_private() {
    use semantic_vocabulary::{BoundaryMachineId, OperationId};
    let owner = location(1);
    let mut hidden = owner.clone();
    hidden.path.push(DescriptorPathSegment::UnknownContents);
    let preparation = BoundaryMachineId::new(1).unwrap();
    let other_preparation = BoundaryMachineId::new(2).unwrap();
    let identity = MachineId::new(1).unwrap();
    let value_type = StructuralTypeDeclaration {
        shape: StructuralTypeShape::BorrowingOpaque {
            lifetime_count: 1.try_into().unwrap(),
        },
        ..scalar_type(1)
    };
    let id = value_type.id;
    let machine = bare_machine(
        identity,
        vec![DescriptorPlace::parameter(
            owner.root,
            0,
            StructuralAccess::Owned,
            id,
        )],
        [(owner.root, id)].into(),
        BTreeSet::new(),
    );
    let types = [value_type];
    let graph = [machine];
    let machine = &graph[0];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let locations = [Some(owner.clone())];
    let inputs = [Some(DescriptorContentsQuery::from_location(&owner))];
    let actuals = DescriptorActualInputs {
        arguments: &locations,
        argument_contents: &inputs,
        scalar_arguments: &[],
        native_address_arguments: &[],
    };
    let query = |preparation, worker_result| {
        DescriptorStoredOrigin::OwnerBacking(OwnerBacking {
            preparation,
            owner: std::sync::Arc::new(DescriptorStoredOrigin::IncomingSlot {
                position: 0,
                path: hidden.path.clone(),
            }),
            projection: Projection::new(&[]),
            worker_result,
        })
    };
    let mut state = State::default();
    state.slots_mut().insert(
        hidden.clone(),
        Some([Origin::Incoming(hidden.clone())].into()),
    );
    let formal = dataflow
        .substitute_actuals(machine, &state, actuals, &query(preparation, None))
        .expect("a helper can retain the backing query for its incoming owner");
    assert_eq!(formal.len(), 1);
    let symbolic = dataflow.symbolic(machine, formal.clone()).unwrap();
    assert!(
        matches!(symbolic.as_slice(), [DescriptorSourceOrigin::OwnerBacking(held)]
        if held.preparation == preparation && held.worker_result.is_none()
        && held.owner_query().and_then(|query| query.exact_location()).as_ref() == Some(&owner))
    );
    let observed = dataflow.resolved(machine, formal.clone()).unwrap();
    assert!(
        matches!(observed.as_slice(), [DescriptorCallOrigin::Argument { source, projection }]
        if *source == owner.root && projection.indirect && !projection.exact)
    );
    let summary = dataflow.exported(machine, formal.first().unwrap()).unwrap();
    // Two activations of the same worker each return their own caller storage.
    for stack_slot in [2, 4] {
        let stack = Origin::Storage(location(stack_slot));
        let argument_loan = Origin::Storage(location(3));
        let packet = ProducedContents {
            producer: DescriptorInvocationSite {
                machine: identity,
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            },
            path: hidden.path.clone(),
            structural_type: id,
            lifetime_dependencies: vec![DescriptorLifetimeDebt {
                origin: argument_loan.clone(),
                access: StructuralAccess::SharedBorrow,
            }],
            activation_backing: Some(ActivationBacking {
                preparation,
                sources: vec![stack.clone()],
                worker_result: {
                    let mut table = super::super::WorkerResultTable::default();
                    table.push(&[], [argument_loan.clone()]);
                    table
                },
            }),
        };
        state.slots_mut().insert(
            hidden.clone(),
            Some([Origin::ProducedContents(packet)].into()),
        );
        assert_eq!(
            dataflow.substitute_actuals(machine, &state, actuals, &summary),
            Some([stack].into())
        );
        assert_eq!(
            dataflow.substitute_actuals(
                machine,
                &state,
                actuals,
                &query(preparation, Some(vec![]))
            ),
            Some([argument_loan].into())
        );
        assert!(
            dataflow
                .substitute_actuals(
                    machine,
                    &state,
                    actuals,
                    &query(preparation, Some(hidden.path.clone()))
                )
                .is_none()
        );
        assert!(
            dataflow
                .substitute_actuals(machine, &state, actuals, &query(other_preparation, None))
                .is_none()
        );
    }
}

#[test]
fn descriptor_backing_storage_resolves_projected_and_external_views_without_reappending_slot_path()
{
    use semantic_vocabulary::{BoundaryMachineId, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    let identity = MachineId::new(1).unwrap();
    let scalar = scalar_type(1);
    let array = StructuralTypeDeclaration {
        id: StructuralTypeId::new(2).unwrap(),
        shape: StructuralTypeShape::FixedArray {
            element: scalar.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
        ..scalar.clone()
    };
    let view = StructuralTypeDeclaration {
        id: StructuralTypeId::new(3).unwrap(),
        shape: StructuralTypeShape::ElementView {
            element: scalar.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
        ..scalar.clone()
    };
    let view_field = StructuralFieldId::new(10).unwrap();
    let holder = StructuralTypeDeclaration {
        id: StructuralTypeId::new(4).unwrap(),
        shape: StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: view_field,
                identity: TerminalIdentityIndex(10),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(view.id),
                storage: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
        ..scalar.clone()
    };
    let bytes_loc = location(1);
    let holder_loc = location(2);
    let incoming_view_loc = location(3);
    let mut holder_view_loc = holder_loc.clone();
    holder_view_loc
        .path
        .push(DescriptorPathSegment::Field(view_field));

    let machine = bare_machine(
        identity,
        vec![
            DescriptorPlace::local(bytes_loc.root),
            DescriptorPlace::local(holder_loc.root),
            DescriptorPlace::parameter(incoming_view_loc.root, 0, StructuralAccess::Owned, view.id),
        ],
        [
            (bytes_loc.root, array.id),
            (holder_loc.root, holder.id),
            (incoming_view_loc.root, view.id),
        ]
        .into(),
        BTreeSet::new(),
    );
    let types = [scalar, array, view, holder];
    let graph = [machine];
    let machine = &graph[0];
    let dataflow =
        DescriptorDataflow::with_slot_kind(&types, &graph, DescriptorSlotKind::BorrowedStorage);
    let state = State::default();
    let depth = DescriptorReadDepth::at(machine, &state, None);

    // Positive 1: a view held in a projected struct field (`holder.view`)
    // backed by `bytes` resolves to `bytes` without re-appending `.view`.
    let captured_bytes: OriginSet = [Origin::CapturedStorage(StorageResolution::Unique(
        bytes_loc.clone(),
    ))]
    .into();
    let resolution = dataflow
        .descriptor_backing_storage(machine, &state, &holder_view_loc, &captured_bytes, &depth)
        .expect("projected view descriptor backed by local array must resolve");
    let family = dataflow
        .checked_storage_family(machine, &state, resolution)
        .expect("resolved backing must validate against the array type");
    assert_eq!(
        family,
        vec![DescriptorCallOrigin::Argument {
            source: bytes_loc.root,
            projection: Projection::new(&[]),
        }]
    );

    // Positive 2: a projected view field backed by an incoming parameter
    // resolves to that incoming parameter without re-appending `.view`.
    let incoming_origin: OriginSet = [Origin::Incoming(incoming_view_loc.clone())].into();
    let resolution = dataflow
        .descriptor_backing_storage(machine, &state, &holder_view_loc, &incoming_origin, &depth)
        .expect("projected view descriptor backed by incoming view must resolve");
    let family = dataflow
        .checked_storage_family(machine, &state, resolution)
        .expect("incoming backing must validate against the parameter type");
    assert_eq!(
        family,
        vec![DescriptorCallOrigin::Argument {
            source: incoming_view_loc.root,
            projection: Projection::new(&[]),
        }]
    );

    // Positive 3: an external `OwnerBacking` view (such as `ActivationStep::Returned.retained`)
    // resolves to the displayed descriptor slot itself.
    let owner_backing: OriginSet = [Origin::OwnerBacking(OwnerBacking {
        preparation: BoundaryMachineId::new(1).unwrap(),
        owner: std::sync::Arc::new(Origin::Incoming(incoming_view_loc.clone())),
        worker_result: None,
        projection: Projection::new(&[]),
    })]
    .into();
    let resolution = dataflow
        .descriptor_backing_storage(machine, &state, &holder_view_loc, &owner_backing, &depth)
        .expect("external OwnerBacking view must resolve to its displayed slot");
    let family = dataflow
        .checked_storage_family(machine, &state, resolution)
        .expect("displayed slot must validate against the holder type");
    assert_eq!(
        family,
        vec![DescriptorCallOrigin::Argument {
            source: holder_loc.root,
            projection: Projection::new(&[StructuralPathSegment::Field(TerminalIdentityIndex(10))]),
        }]
    );

    // A mixed view retains both local sources and the displayed external slot.
    let mut mixed = captured_bytes
        .union_with(&incoming_origin)
        .into_union(owner_backing);
    mixed.insert(Origin::Backing(DescriptorCallOrigin::Empty));
    let resolution = dataflow
        .descriptor_backing_storage(machine, &state, &holder_view_loc, &mixed, &depth)
        .expect("mixed descriptor backing must resolve");
    let mixed_family = dataflow
        .checked_storage_family(machine, &state, resolution)
        .expect("all three backing coordinates must validate");
    assert_eq!(
        mixed_family,
        vec![
            DescriptorCallOrigin::Argument {
                source: bytes_loc.root,
                projection: Projection::new(&[]),
            },
            DescriptorCallOrigin::Argument {
                source: holder_loc.root,
                projection: Projection::new(&[StructuralPathSegment::Field(
                    TerminalIdentityIndex(10)
                )]),
            },
            DescriptorCallOrigin::Argument {
                source: incoming_view_loc.root,
                projection: Projection::new(&[]),
            },
        ]
    );

    // Recast formation captures the backing range before appending the viewed type.
    for (source, start, end, valid) in [
        (bytes_loc.root, 1, 4, true),
        (bytes_loc.root, 1, 5, false),
        (bytes_loc.root, 3, 2, false),
        (holder_loc.root, 0, 1, false),
    ] {
        let origin = DescriptorCallOrigin::Argument {
            source,
            projection: Projection::new(&[StructuralPathSegment::FixedRange { start, end }]),
        };
        let family = dataflow.checked_storage_family(
            machine,
            &state,
            StorageResolution::Projected(origin.clone()),
        );
        if valid {
            assert_eq!(family, Ok(vec![origin]));
        } else {
            assert_eq!(
                family,
                Err("captured storage source has no exact declared path")
            );
        }
    }

    // Negative twin: an empty/inactive origin set is refused (returns `None`),
    // and an invalid backing projection is still rejected with no exact declared path.
    let empty_origins: OriginSet = [Origin::Backing(DescriptorCallOrigin::Empty)].into();
    assert!(
        dataflow
            .descriptor_backing_storage(machine, &state, &holder_view_loc, &empty_origins, &depth)
            .is_none()
    );

    let bogus_backing: OriginSet = [Origin::Backing(DescriptorCallOrigin::Argument {
        source: bytes_loc.root,
        projection: Projection::new(&[StructuralPathSegment::Field(TerminalIdentityIndex(999))]),
    })]
    .into();
    let bogus_resolution = dataflow
        .descriptor_backing_storage(machine, &state, &holder_view_loc, &bogus_backing, &depth)
        .expect("bogus projection returns Projected for validation");
    assert_eq!(
        dataflow.checked_storage_family(machine, &state, bogus_resolution),
        Err("captured storage source has no exact declared path")
    );
}

#[test]
fn reference_slot_dataflow_treats_untracked_view_scalar_writes_as_untracked_and_fails_closed_for_references()
 {
    use semantic_vocabulary::{BlockId, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    let scalar = scalar_type(1);
    let reference = StructuralTypeDeclaration {
        identity: TerminalIdentityIndex(2),
        id: StructuralTypeId::new(2).unwrap(),
        shape: StructuralTypeShape::Reference {
            referent: scalar.id,
            access: StructuralAccess::MutableBorrow,
        },
        ..scalar.clone()
    };
    let holder = StructuralTypeDeclaration {
        identity: TerminalIdentityIndex(3),
        id: StructuralTypeId::new(3).unwrap(),
        shape: StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: TerminalIdentityIndex(30),
                inline_carrier: None,
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(31),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(reference.id),
                storage: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
        ..scalar.clone()
    };
    let types = vec![scalar.clone(), reference.clone(), holder.clone()];

    let entry = (BlockId::new(1).unwrap(), 0);
    let write_pos = (BlockId::new(2).unwrap(), 0);
    let arrival = location(1);

    let build_machine = |arrival_type: StructuralTypeId| {
        let mut machine = bare_machine(
            MachineId::new(1).unwrap(),
            vec![DescriptorPlace::arrival(
                arrival.root,
                StructuralAccess::MutableBorrow,
            )],
            BTreeMap::from([(arrival.root, arrival_type)]),
            BTreeSet::new(),
        );
        machine.flow = FlatIdMap::from([
            (
                entry,
                DescriptorFlowStep {
                    successors: vec![crate::descriptor_lifetimes::DescriptorFlowEdge {
                        borrowed_header_ends: std::sync::Arc::from([]),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: write_pos,
                        parameters: vec![arrival.clone()],
                        bindings: Vec::new(),
                    }],
                    ..DescriptorFlowStep::default()
                },
            ),
            (
                write_pos,
                DescriptorFlowStep {
                    definitions: vec![arrival.clone()],
                    ..DescriptorFlowStep::default()
                },
            ),
        ])
        .into();
        machine
    };

    // Positive: under `DescriptorSlotKind::References`, writing through a
    // borrowed arrival with missing `arrival_backing` (captured from an
    // untracked local view) succeeds when the destination carries zero tracked
    // reference slots.
    let plain_graph = vec![build_machine(scalar.id)];
    let mut ref_plain =
        DescriptorDataflow::with_slot_kind(&types, &plain_graph, DescriptorSlotKind::References);
    assert!(
        ref_plain.states(plain_graph[0].id, 0).is_some(),
        "plain scalar arrival write under ReferenceSlots cannot overwrite any reference slot"
    );

    // Negative twin A: under `DescriptorSlotKind::References`, writing through
    // a borrowed arrival with missing `arrival_backing` MUST fail closed when
    // the destination carries a stored reference slot.
    let holder_graph = vec![build_machine(holder.id)];
    let mut ref_holder =
        DescriptorDataflow::with_slot_kind(&types, &holder_graph, DescriptorSlotKind::References);
    assert!(
        ref_holder.states(holder_graph[0].id, 0).is_none(),
        "reference-bearing arrival write with unresolved backing must fail closed"
    );

    // Negative twin B: under `DescriptorSlotKind::BorrowedStorage`, views are
    // tracked, so an unresolved arrival write MUST still fail closed even for
    // a non-reference-bearing destination.
    let mut borrowed_plain = DescriptorDataflow::with_slot_kind(
        &types,
        &plain_graph,
        DescriptorSlotKind::BorrowedStorage,
    );
    assert!(
        borrowed_plain.states(plain_graph[0].id, 0).is_none(),
        "BorrowedStorage tracks views and must fail closed on unresolved arrival backing"
    );
}

#[test]
fn pruned_case_arm_snapshots_stay_queryable_without_leaking_into_reachable_exits_or_summaries() {
    use crate::descriptors::dataflow::DescriptorCasePredicate;
    use semantic_vocabulary::{StructuralCaseId, StructuralTypeId};
    use terminal_psi::{StructuralCaseDeclaration, TerminalIdentityIndex};

    let sum_id = StructuralTypeId::new(1).unwrap();
    let scalar_id = StructuralTypeId::new(2).unwrap();
    let ref_id = StructuralTypeId::new(3).unwrap();
    let case_one = StructuralCaseId::new(1).unwrap();
    let case_two = StructuralCaseId::new(2).unwrap();

    let sum_type = crate::fixtures::structural_type(
        sum_id,
        TerminalIdentityIndex(1),
        StructuralTypeShape::Sum {
            cases: [case_one, case_two]
                .into_iter()
                .enumerate()
                .map(|(ordinal, id)| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id,
                    identity: TerminalIdentityIndex(ordinal as u32 + 1),
                    fields: Vec::new(),
                })
                .collect(),
        },
    );
    let scalar = scalar_type(scalar_id.get());
    let shared_ref = StructuralTypeDeclaration {
        id: ref_id,
        identity: TerminalIdentityIndex(3),
        shape: StructuralTypeShape::Reference {
            referent: scalar_id,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar.clone()
    };
    let types = vec![sum_type, scalar, shared_ref];

    let sum_place = PlaceId::new(1).unwrap();
    let target_place = PlaceId::new(2).unwrap();
    let ref_place = PlaceId::new(3).unwrap();

    let build_machine = |establish_case_one: bool| {
        let id = MachineId::new(1).unwrap();
        let mut body = bare_machine(
            id,
            vec![
                DescriptorPlace::parameter(
                    target_place,
                    0,
                    StructuralAccess::SharedBorrow,
                    scalar_id,
                ),
                DescriptorPlace::local(sum_place),
                DescriptorPlace::local(ref_place),
            ],
            BTreeMap::from([
                (sum_place, sum_id),
                (target_place, scalar_id),
                (ref_place, ref_id),
            ]),
            BTreeSet::new(),
        );
        let at = |ordinal| (body.entry.0, ordinal);
        body.flow.insert(at(0), flow_step([at(1)]));
        body.flow.insert(at(1), flow_step([at(2), at(3)]));
        body.flow.insert(at(2), flow_step([]));
        body.flow.insert(at(3), flow_step([at(4)]));
        body.flow.insert(at(4), flow_step([]));
        body.normal_exits = vec![at(2), at(4)];

        // Establish a live outer borrow `ref_place -> target_place` at entry.
        body.originations.insert(
            at(0),
            vec![(
                DescriptorLocation::whole(ref_place),
                DescriptorCallOrigin::Argument {
                    source: target_place,
                    projection: Projection::new(&[]),
                },
            )],
        );

        let pred_one = DescriptorCasePredicate {
            subject: DescriptorFlowSource::Location(DescriptorLocation::whole(sum_place)),
            case: case_one,
        };
        let pred_two = DescriptorCasePredicate {
            subject: DescriptorFlowSource::Location(DescriptorLocation::whole(sum_place)),
            case: case_two,
        };
        if establish_case_one {
            body.case_constructors.insert(at(0), vec![pred_one.clone()]);
        }
        body.case_successors
            .insert(at(1), vec![(pred_one, true), (pred_two, true)]);

        // An unresolved contents write in the Case(2) arm invalidates contents at `at(4)`.
        body.unresolved_contents_writes.insert(at(3));
        body
    };

    // Pruned twin: Case(1) is established at `at(0)`, so Case(2) (`at(3)` -> `at(4)`) is pruned.
    let pruned_machine = build_machine(true);
    let at = |ordinal| (pruned_machine.entry.0, ordinal);
    let mut pruned_df = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&pruned_machine),
        DescriptorSlotKind::References,
    );
    pruned_df.prepare_states(pruned_machine.id).unwrap();
    let prepared = pruned_df
        .snapshots
        .get(&pruned_machine.id)
        .and_then(PreparedStateCache::ready)
        .expect("prepared states present");

    assert_eq!(
        prepared.before.reachability(&at(0)),
        Some(Reachability::Reachable)
    );
    assert_eq!(
        prepared.before.reachability(&at(1)),
        Some(Reachability::Reachable)
    );
    assert_eq!(
        prepared.before.reachability(&at(2)),
        Some(Reachability::Reachable)
    );
    assert_eq!(
        prepared.before.reachability(&at(3)),
        Some(Reachability::PrunedCaseArm)
    );
    assert_eq!(
        prepared.before.reachability(&at(4)),
        Some(Reachability::PrunedCaseArm)
    );

    // Positive: unified lookup & cursor scan find pruned-arm snapshots with outer borrows intact.
    let pruned_state_3 = prepared
        .before
        .get(&at(3))
        .expect("pruned arm entry snapshot present in unified States");
    assert!(std::ptr::eq(
        pruned_state_3,
        prepared.state_at(&at(3)).unwrap()
    ));
    let mut cursor = 0;
    assert!(std::ptr::eq(
        pruned_state_3,
        prepared.before.get_at_cursor(at(3), &mut cursor).unwrap()
    ));
    let origins_in_pruned = pruned_state_3
        .slots
        .get(&DescriptorLocation::whole(ref_place))
        .and_then(|slot| slot.as_ref())
        .expect("live outer borrow survives into pruned case arm");
    assert_eq!(
        origins_in_pruned.iter().collect::<Vec<_>>(),
        vec![&Origin::Backing(DescriptorCallOrigin::Argument {
            source: target_place,
            projection: Projection::new(&[]),
        })]
    );
    assert!(
        prepared
            .before
            .get(&at(4))
            .expect("pruned arm successor snapshot present")
            .contents_invalidated,
        "pruned-arm transfer still records local invalidation inside pruned snapshot"
    );

    // Negative: pruned snapshots never leak into reachable-only views, exits, or summary invalidation.
    assert!(prepared.before.get_reachable(&at(2)).is_some());
    assert!(prepared.before.get_reachable(&at(3)).is_none());
    assert!(prepared.before.get_reachable(&at(4)).is_none());
    assert_eq!(
        prepared
            .before
            .reachable_keys()
            .copied()
            .collect::<Vec<_>>(),
        vec![at(0), at(1), at(2)]
    );
    assert!(prepared.normal_exits.contains_key(&at(2)));
    assert!(!prepared.normal_exits.contains_key(&at(4)));
    assert!(
        !prepared.before.any_reachable_invalidates_contents(),
        "pruned-arm contents invalidation must not poison reachable invalidation flag"
    );
    let pruned_summary = pruned_df.summary(pruned_machine.id, 0).unwrap();
    assert!(!pruned_summary.invalidates_contents);

    // Contrast twin: without establishing Case(1), the exact same Case(2) arm is reachable and
    // its invalidation propagates to reachable queries, normal_exits, and the machine summary.
    let reachable_machine = build_machine(false);
    let mut reachable_df = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&reachable_machine),
        DescriptorSlotKind::References,
    );
    reachable_df.prepare_states(reachable_machine.id).unwrap();
    let reachable_prepared = reachable_df
        .snapshots
        .get(&reachable_machine.id)
        .and_then(PreparedStateCache::ready)
        .expect("prepared states present");
    assert_eq!(
        reachable_prepared.before.reachability(&at(3)),
        Some(Reachability::Reachable)
    );
    assert_eq!(
        reachable_prepared.before.reachability(&at(4)),
        Some(Reachability::Reachable)
    );
    assert!(reachable_prepared.before.get_reachable(&at(3)).is_some());
    assert!(reachable_prepared.before.get_reachable(&at(4)).is_some());
    assert!(reachable_prepared.normal_exits.contains_key(&at(4)));
    assert!(
        reachable_prepared
            .before
            .any_reachable_invalidates_contents()
    );
    let reachable_summary = reachable_df.summary(reachable_machine.id, 0).unwrap();
    assert!(reachable_summary.invalidates_contents);
}

#[test]
fn descriptor_free_scalar_subfield_write_skips_spurious_tombstone_while_descriptor_field_updates() {
    use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, ScalarType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    let scalar_field_id = StructuralFieldId::new(1).unwrap();
    let scalar_field_identity = TerminalIdentityIndex(10);
    let view_field_id = StructuralFieldId::new(2).unwrap();
    let view_field_identity = TerminalIdentityIndex(11);
    let u64_type = StructuralTypeId::new(1).unwrap();
    let bytes_type = StructuralTypeId::new(2).unwrap();
    let state_record_type = StructuralTypeId::new(3).unwrap();
    let decl = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let types = vec![
        decl(
            u64_type,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
        ),
        decl(
            bytes_type,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        decl(
            state_record_type,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: scalar_field_id,
                        identity: scalar_field_identity,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(u64_type),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: view_field_id,
                        identity: view_field_identity,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(bytes_type),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];

    let record_place = PlaceId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let position = (block, 0);
    let scalar_subfield = DescriptorLocation {
        root: record_place,
        path: vec![DescriptorPathSegment::Field(scalar_field_id)],
    };
    let view_subfield = DescriptorLocation {
        root: record_place,
        path: vec![DescriptorPathSegment::Field(view_field_id)],
    };
    let machine = bare_machine(
        MachineId::new(1).unwrap(),
        vec![DescriptorPlace::parameter(
            record_place,
            0,
            StructuralAccess::Owned,
            state_record_type,
        )],
        BTreeMap::from([(record_place, state_record_type)]),
        BTreeSet::new(),
    );
    let df = DescriptorDataflow::with_slot_kind(
        &types,
        std::slice::from_ref(&machine),
        DescriptorSlotKind::BorrowedStorage,
    );
    let mut initial_state = State::default();
    let initial_view_origin = Origin::Backing(DescriptorCallOrigin::Argument {
        source: record_place,
        projection: Projection::new(&[StructuralPathSegment::Field(view_field_identity)]),
    });
    let initial_slots = Arc::make_mut(&mut initial_state.slots);
    initial_slots.alias_index = Some(AliasIndex {
        independent: super::state::IndependentRoots::from_sorted(vec![(
            record_place,
            RootStorage::DirectFields,
        )]),
        indirect: Arc::default(),
    });
    initial_slots.insert(
        view_subfield.clone(),
        Some(OriginSet::singleton(initial_view_origin)),
    );
    let case_storage = super::case_flow::Storage::new(&df, &machine);
    let mut assigned = Vec::new();
    let reads = DescriptorReadDepth::at(&machine, &initial_state, None);

    // Positive: writing the descriptor-free `u64` subfield must not insert a
    // `None` tombstone into `state.slots` and leaves the sibling byte view intact.
    let after_scalar_write = df
        .transfer_states(
            &machine,
            (&initial_state, &initial_state),
            std::slice::from_ref(&scalar_subfield),
            &[],
            std::iter::empty(),
            super::case_flow::Transfer::Operation {
                position,
                reads: &reads,
            },
            &case_storage,
            &mut assigned,
        )
        .expect("scalar subfield write transfers cleanly");
    assert!(
        after_scalar_write.slots.get(&scalar_subfield).is_none(),
        "descriptor-free scalar subfield must not record a spurious None tombstone"
    );
    assert_eq!(
        after_scalar_write.slots.get(&view_subfield),
        initial_state.slots.get(&view_subfield),
        "sibling borrowed byte-view subfield must survive scalar subfield write"
    );

    // Negative twin: writing the descriptor-bearing `ByteSequence` subfield
    // MUST clear its tracked descriptor slot (never skipped as descriptor-free).
    let after_view_write = df
        .transfer_states(
            &machine,
            (&initial_state, &initial_state),
            std::slice::from_ref(&view_subfield),
            &[],
            std::iter::empty(),
            super::case_flow::Transfer::Operation {
                position,
                reads: &reads,
            },
            &case_storage,
            &mut assigned,
        )
        .expect("view subfield write transfers cleanly");
    assert_eq!(
        after_view_write.slots.get(&view_subfield),
        Some(&None),
        "descriptor-bearing byte-view subfield write must clear its tracked slot"
    );
}
