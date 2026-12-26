//! Pins a shared summary to the one an unshared analysis finds. Two top
//! machines reach one middle machine, which calls a leaf. Every analysis
//! with the table must answer as a fresh analysis does and keep the same
//! summaries afterwards, whichever analysis analyzed a callee first.

use super::*;
use crate::descriptors::dataflow::engine::{DescriptorDataflow, PreparedStateCache};
use crate::descriptors::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
use crate::descriptors::descriptor_results::*;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralTypeId};
use std::mem::{Discriminant, discriminant};
use terminal_psi::StructuralTypeShape;

// One slice, so the table and every analysis name the same nominal calls.
static NOMINAL: &[NominalCallType] = &[];

const TOP: u64 = 1;
const MIDDLE: u64 = 2;
const LEAF: u64 = 3;
const OTHER_TOP: u64 = 4;

fn id(number: u64) -> MachineId {
    MachineId::new(number).unwrap()
}

fn point(index: u32) -> DescriptorPosition {
    (BlockId::new(1).unwrap(), index)
}

fn types() -> Vec<StructuralTypeDeclaration> {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let scalar = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: StructuralTypeId::new(1).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
        scalar_restriction: None,
    };
    let view = StructuralTypeDeclaration {
        id: StructuralTypeId::new(2).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(2),
        shape: StructuralTypeShape::ElementView {
            element: scalar.id,
            access: None,
        },
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        ..scalar.clone()
    };
    vec![scalar, view]
}

/// A machine that returns one view: the leaf's is empty, and a caller's
/// is the one its callee returns.
fn returning(identity: u64, callee: Option<u64>) -> DescriptorMachine {
    let returned = DescriptorLocation::whole(PlaceId::new(1).unwrap());
    let mut machine = DescriptorMachine {
        id: id(identity),
        returns: Some(vec![(point(1), returned.clone())]),
        places: vec![DescriptorPlace {
            producer: Some(point(0)),
            place: returned.root,
            definition: DescriptorDefinition::Local,
        }],
        place_types: crate::descriptors::descriptor_results::FlatIdMap::from([(
            returned.root,
            StructuralTypeId::new(2).unwrap(),
        )]),
        entry: point(0),
        flow: FlatIdMap::from([
            (
                point(0),
                DescriptorFlowStep {
                    definitions: vec![returned.clone()],
                    successors: vec![DescriptorFlowEdge {
                        borrowed_header_ends: std::sync::Arc::from([]),
                        effects: Vec::new(),
                        edge: None,
                        definitions: Vec::new(),
                        target: point(1),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    }],
                    ..Default::default()
                },
            ),
            (point(1), DescriptorFlowStep::default()),
        ]),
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
        normal_exits: vec![point(1)],
    };
    match callee {
        None => {
            machine
                .originations
                .insert(point(0), vec![(returned, DescriptorCallOrigin::Empty)]);
        }
        Some(callee) => {
            machine
                .insert_call(
                    point(0),
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                        target: DescriptorInvocationTarget::Machine(id(callee)),
                        arguments: Vec::new(),
                        argument_contents: Vec::new(),
                        result: Some(returned),
                    },
                )
                .unwrap();
        }
    }
    machine
}

fn graph() -> Vec<DescriptorMachine> {
    vec![
        returning(TOP, Some(MIDDLE)),
        returning(MIDDLE, Some(LEAF)),
        returning(LEAF, None),
        returning(OTHER_TOP, Some(MIDDLE)),
    ]
}

type Shape = Option<Vec<(usize, Vec<Discriminant<DescriptorStoredOrigin>>)>>;

/// What a summary tells its callers, without its storage frame.
fn shape(summary: &Summary) -> (Shape, Option<usize>, bool) {
    let slots = summary.result.slots().map(|slots| {
        slots
            .iter()
            .map(|slot| {
                (
                    slot.path.len(),
                    slot.origins.iter().map(discriminant).collect(),
                )
            })
            .collect()
    });
    let effects = summary.effects.observed().map(Vec::len);
    (slots, effects, summary.invalidates_contents)
}

type Left = Vec<(MachineId, Option<(Shape, Option<usize>, bool)>)>;

/// Every summary an analysis keeps after answering.
fn left(dataflow: &DescriptorDataflow<'_>) -> Left {
    dataflow
        .summaries
        .iter()
        .map(|(machine, summary)| (*machine, summary.as_deref().map(shape)))
        .collect()
}

fn table<'m>(
    types: &'m [StructuralTypeDeclaration],
    dynamic: Vec<MachineId>,
) -> ModuleSummaries<'m> {
    ModuleSummaries::over(
        types,
        NOMINAL,
        [TOP, MIDDLE, LEAF, OTHER_TOP].map(id),
        dynamic,
    )
}

fn dataflow<'a>(
    types: &'a [StructuralTypeDeclaration],
    graph: &'a [DescriptorMachine],
    shared: Option<&'a ModuleSummaries<'a>>,
) -> DescriptorDataflow<'a> {
    let mut dataflow =
        DescriptorDataflow::with_slot_kind(types, graph, DescriptorSlotKind::BorrowedStorage);
    dataflow.shared = shared;
    dataflow
}

fn unshared(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    root: u64,
    depth: usize,
) -> (Option<(Shape, Option<usize>, bool)>, Left) {
    let mut alone = dataflow(types, graph, None);
    let answer = alone.summary(id(root), depth).as_deref().map(shape);
    (answer, left(&alone))
}

fn mutable_parameter(identity: u64, ty: StructuralTypeId) -> DescriptorMachine {
    let mut machine = returning(identity, None);
    machine.returns = None;
    machine.originations.clear();
    machine.flow.get_mut(&point(0)).unwrap().definitions.clear();
    let parameter = &mut machine.places[0];
    parameter.producer = None;
    parameter.definition = DescriptorDefinition::Parameter {
        position: 0,
        structural_type: ty,
        access: terminal_psi::StructuralAccess::MutableBorrow,
    };
    machine.place_types.insert(parameter.place, ty);
    machine
}

#[test]
fn dataflow_requires_the_exact_opaque_entry_contents_even_after_summary_sharing() {
    let mut types = types();
    types.truncate(1);
    types[0].shape = StructuralTypeShape::TypeParameter;
    let parameter_type = types[0].id;
    for invalidate in [false, true] {
        let mut leaf = mutable_parameter(LEAF, parameter_type);
        if invalidate {
            leaf.unresolved_contents_writes.insert(point(0));
        }
        let graph = [leaf];
        let shared = table(&types, Vec::new());
        for summaries in [None, Some(&shared), Some(&shared)] {
            let mut dataflow = dataflow(&types, &graph, summaries);
            let effects = dataflow
                .summary(id(LEAF), 0)
                .and_then(|s| s.effects.observed().cloned());
            assert_eq!(
                effects.map(|effects| effects.len()),
                (!invalidate).then_some(0)
            );
        }
    }
}

#[test]
fn an_opaque_write_invalidates_its_argument_and_requires_concrete_loan_origins() {
    use crate::descriptors::descriptor_lifetimes::DescriptorContentsQuery;
    let mut types = types();
    let scalar = types[0].id;
    let view = types[1].id;
    let generic = StructuralTypeId::new(3).unwrap();
    types.push(StructuralTypeDeclaration {
        id: generic,
        identity: terminal_psi::TerminalIdentityIndex(3),
        shape: StructuralTypeShape::TypeParameter,
        ..types[0].clone()
    });
    for actual in [generic, scalar, view] {
        let mut leaf = mutable_parameter(LEAF, generic);
        leaf.unresolved_contents_writes.insert(point(0));
        let mut caller = mutable_parameter(TOP, actual);
        let argument = DescriptorLocation::whole(caller.places[0].place);
        caller
            .insert_call(
                point(0),
                DescriptorInvocation {
                    native_address_arguments: Vec::new(),
                    scalar_arguments: Vec::new(),
                    owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                    target: DescriptorInvocationTarget::Machine(id(LEAF)),
                    arguments: vec![Some(argument.clone())],
                    argument_contents: vec![Some(DescriptorContentsQuery::from_location(
                        &argument,
                    ))],
                    result: None,
                },
            )
            .unwrap();
        let graph = [leaf, caller];
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
        assert!(analysis.stored_effects(id(LEAF)).is_none());
        // A bare payload can be forgotten; concrete borrowed storage requires
        // an actual post-call backing, so its receipt cannot be discarded.
        assert_eq!(analysis.flow_arc(id(TOP)).is_ok(), actual != view);
        if actual == generic {
            let packet = DescriptorLocation {
                root: argument.root,
                path: vec![DescriptorPathSegment::UnknownContents],
            };
            let mut dataflow = dataflow(&types, &graph, None);
            let states = dataflow.states(id(TOP), 0).unwrap();
            assert!(
                dataflow
                    .read(&graph[1], &states[&point(0)], &packet)
                    .is_some()
            );
            assert!(
                dataflow
                    .read(&graph[1], &states[&point(1)], &packet)
                    .is_none()
            );
            assert!(analysis.stored_effects(id(TOP)).is_none());
        }
    }
}

#[test]
fn an_unknown_write_cannot_hide_an_observed_replacement_packet() {
    let mut types = types();
    types[0].shape = StructuralTypeShape::TypeParameter;
    let mut machine = mutable_parameter(LEAF, types[0].id);
    let packet = DescriptorLocation {
        root: machine.places[0].place,
        path: vec![DescriptorPathSegment::UnknownContents],
    };
    machine.unresolved_contents_writes.insert(point(0));
    machine.originations.insert(
        point(0),
        vec![(packet.clone(), DescriptorCallOrigin::Empty)],
    );
    let graph = [machine];
    let mut dataflow = dataflow(&types, &graph, None);
    let states = dataflow.states(id(LEAF), 0).unwrap();
    assert_eq!(
        dataflow.read(&graph[0], &states[&point(1)], &packet),
        Some(crate::descriptors::dataflow::engine::OriginSet::singleton(
            crate::descriptors::dataflow::engine::Origin::Backing(DescriptorCallOrigin::Empty)
        )),
    );
    assert!(dataflow.summary(id(LEAF), 0).is_none());
}

#[test]
fn an_adopted_summary_is_the_one_its_caller_would_compute() {
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());

    let mut first = dataflow(&types, &graph, Some(&shared));
    let answer = first.summary(id(TOP), 0).as_deref().map(shape);
    assert!(answer.as_ref().is_some_and(|(slots, _, _)| slots.is_some()));
    assert_eq!((answer, left(&first)), unshared(&types, &graph, TOP, 0));
    assert_eq!(shared.get(id(LEAF)).unwrap().height, Some(0));
    assert_eq!(shared.get(id(MIDDLE)).unwrap().height, Some(1));
    let published = shared.get(id(MIDDLE)).unwrap();
    let prepared = first.snapshots.get(&id(MIDDLE)).unwrap().ready().unwrap();
    assert_eq!(&*published.callees, &[id(LEAF)]);
    assert!(Arc::ptr_eq(&prepared.callees, &published.callees));
    assert_eq!(shared.get(id(TOP)).unwrap().height, Some(2));
    assert!(shared.get(id(OTHER_TOP)).is_none());

    // The second top machine adopts the middle machine and its leaf rather
    // than recomputing their states, and keeps what a standalone analysis keeps.
    let mut second = dataflow(&types, &graph, Some(&shared));
    let answer = second.summary(id(OTHER_TOP), 0).as_deref().map(shape);
    assert_eq!(
        (answer, left(&second)),
        unshared(&types, &graph, OTHER_TOP, 0)
    );
    assert!(second.snapshots.contains_key(&id(OTHER_TOP)));
    assert!(!second.snapshots.contains_key(&id(MIDDLE)));
    assert!(!second.snapshots.contains_key(&id(LEAF)));
    // States it later needs for an adopted machine derive from the adopted
    // callee summaries, as after `release_storage_snapshots`.
    assert!(second.prepare_states(id(MIDDLE)).is_some());
}

#[test]
fn permission_histories_require_the_same_rows_and_available_callees() {
    use crate::descriptors::dataflow::engine::PermissionStates;
    let types = types();
    let other = graph();
    let graph = graph();
    let shared = table(&types, Vec::new());
    let new_analysis = || {
        let mut analysis =
            DescriptorAnalysis::with_borrowed_storage_slots(&types, graph.as_slice());
        assert!(analysis.share_summaries(&shared, NOMINAL));
        analysis
    };
    let histories = PermissionStates::new(&new_analysis());
    let analysis = || new_analysis().with_permission_states(&histories).dataflow;
    // A single visit does not retain a history. The second publishes it.
    let first = analysis().states(id(TOP), 0).unwrap();
    let second = analysis().states(id(TOP), 0).unwrap();
    assert!(!Arc::ptr_eq(&first, &second));
    let mut third = analysis();
    let hit = third.states(id(TOP), 0).unwrap();
    assert!(Arc::ptr_eq(&second, &hit));
    assert!(third.summaries.get(&id(MIDDLE)).unwrap().is_some());
    assert!(third.summaries.get(&id(LEAF)).unwrap().is_some());

    let mut blocked = analysis();
    blocked.summaries.insert(id(LEAF), None);
    assert!(blocked.states(id(TOP), 0).is_none());
    let mut preparing = analysis();
    preparing
        .snapshots
        .insert(id(LEAF), PreparedStateCache::Preparing);
    assert!(preparing.states(id(TOP), 0).is_none());
    let mut failed = analysis();
    let failure = DescriptorGraphError::MissingOrAmbiguousMachine(id(LEAF));
    failed
        .snapshots
        .insert(id(LEAF), PreparedStateCache::Failed(failure));
    assert!(failed.states(id(TOP), 0).is_none());
    assert!(analysis().states(id(TOP), 126).is_none());
    assert!(analysis().states(id(TOP), 128).is_none());

    let mut unrelated = DescriptorAnalysis::with_borrowed_storage_slots(&types, other.as_slice());
    assert!(unrelated.share_summaries(&shared, NOMINAL));
    let fresh = unrelated
        .with_permission_states(&histories)
        .dataflow
        .states(id(TOP), 0)
        .unwrap();
    assert!(!Arc::ptr_eq(&hit, &fresh));
    let other_owner = table(&types, Vec::new());
    let mut isolated = DescriptorAnalysis::with_borrowed_storage_slots(&types, graph.as_slice());
    assert!(isolated.share_summaries(&other_owner, NOMINAL));
    let fresh = isolated
        .with_permission_states(&histories)
        .dataflow
        .states(id(TOP), 0)
        .unwrap();
    assert!(!Arc::ptr_eq(&hit, &fresh));
}

#[test]
fn permission_history_reserve_shares_only_completed_hot_preparations() {
    use crate::descriptors::dataflow::engine::PermissionStates;
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());
    let new_analysis = || {
        let mut analysis =
            DescriptorAnalysis::with_borrowed_storage_slots(&types, graph.as_slice());
        assert!(analysis.share_summaries(&shared, NOMINAL));
        analysis
    };
    let mut histories = PermissionStates::new(&new_analysis());
    histories.exhaust_base();
    let analysis = || new_analysis().with_permission_states(&histories).dataflow;
    let visits: [_; 5] = std::array::from_fn(|_| analysis().states(id(TOP), 0).unwrap());
    for pair in visits.windows(2) {
        assert!(pair[0] == pair[1]);
    }
    assert!(
        visits[..4]
            .windows(2)
            .all(|pair| !Arc::ptr_eq(&pair[0], &pair[1]))
    );
    assert!(Arc::ptr_eq(&visits[3], &visits[4]));
    let mut blocked = analysis();
    blocked.summaries.insert(id(LEAF), None);
    assert!(blocked.states(id(TOP), 0).is_none());
}

#[test]
fn permission_history_cannot_extend_the_receiver_depth_budget() {
    use crate::descriptors::dataflow::engine::PermissionStates;
    let types = types();
    let graph = graph();
    let mut shared = table(&types, Vec::new());
    dataflow(&types, &graph, Some(&shared))
        .summary(id(TOP), 0)
        .unwrap();
    // Simulate a published callee that would use the last depth slot.
    // The short actual graph lets us distinguish fallback from refusal.
    let middle = shared.rank(id(MIDDLE)).unwrap();
    shared.tables.slots[middle]
        .published
        .get_mut()
        .unwrap()
        .height = Some(127);
    let analysis = || {
        let mut analysis =
            DescriptorAnalysis::with_borrowed_storage_slots(&types, graph.as_slice());
        assert!(analysis.share_summaries(&shared, NOMINAL));
        analysis
    };
    let histories = PermissionStates::new(&analysis());
    let prepare = || {
        analysis()
            .with_permission_states(&histories)
            .dataflow
            .states(id(TOP), 0)
            .unwrap()
    };
    let _first = prepare();
    let second = prepare();
    let third = prepare();
    assert!(second == third);
    assert!(!Arc::ptr_eq(&second, &third));
}

#[test]
fn an_adoption_that_could_reach_the_depth_bound_recomputes_instead() {
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());
    dataflow(&types, &graph, Some(&shared)).summary(id(TOP), 0);

    // The middle machine computes states one call below itself. From 126 a
    // standalone analysis stays within the bound; from 127 its leaf reaches it.
    for (depth, adopts) in [(126, true), (127, false), (usize::MAX, false)] {
        let mut late = dataflow(&types, &graph, Some(&shared));
        let answer = late.summary(id(MIDDLE), depth).as_deref().map(shape);
        let expected = unshared(&types, &graph, MIDDLE, depth);
        assert_eq!(expected.0.is_some(), adopts);
        assert_eq!((answer, left(&late)), expected);
        assert_eq!(late.snapshots.contains_key(&id(MIDDLE)), !adopts);
    }
}

#[test]
fn adoption_checks_both_branches_before_caching_a_shared_leaf() {
    let types = types();
    let mut graph = graph();
    // Both children of TOP request LEAF. The walk visits OTHER_TOP first.
    graph[3] = returning(OTHER_TOP, Some(LEAF));
    graph[0]
        .insert_call(
            point(1),
            DescriptorInvocation {
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(2).unwrap()),
                target: DescriptorInvocationTarget::Machine(id(OTHER_TOP)),
                arguments: Vec::new(),
                argument_contents: Vec::new(),
                result: None,
            },
        )
        .unwrap();
    let shared = table(&types, Vec::new());
    let mut producer = dataflow(&types, &graph, Some(&shared));
    producer.summary(id(TOP), 0).unwrap();
    assert_eq!(
        &*shared.get(id(TOP)).unwrap().callees,
        &[id(MIDDLE), id(OTHER_TOP)]
    );

    let mut consumer = dataflow(&types, &graph, Some(&shared));
    let answer = consumer.summary(id(TOP), 0).as_deref().map(shape);
    assert_eq!((answer, left(&consumer)), unshared(&types, &graph, TOP, 0));
    assert!(consumer.snapshots.is_empty());

    // The first call fails during fresh analysis. Neither the other branch
    // nor the leaf should have been installed by the abandoned walk.
    let mut blocked = dataflow(&types, &graph, Some(&shared));
    blocked.summaries.insert(id(MIDDLE), None);
    assert!(blocked.summary(id(TOP), 0).is_none());
    assert!(!blocked.summaries.contains_key(&id(OTHER_TOP)));
    assert!(!blocked.summaries.contains_key(&id(LEAF)));
}

#[test]
fn a_callee_unavailable_here_refuses_adoption() {
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());
    dataflow(&types, &graph, Some(&shared)).summary(id(TOP), 0);

    // An analysis that recorded the leaf as unavailable, or as in progress,
    // answers the middle machine from that record, not from the table.
    let prior: [fn(&mut DescriptorDataflow<'_>); 2] = [
        |dataflow| {
            dataflow.summaries.insert(id(LEAF), None);
        },
        |dataflow| {
            dataflow
                .snapshots
                .insert(id(LEAF), PreparedStateCache::Preparing);
        },
    ];
    for record in prior {
        let mut alone = dataflow(&types, &graph, None);
        record(&mut alone);
        let expected = alone.summary(id(MIDDLE), 0).as_deref().map(shape);
        assert!(expected.is_none());
        let mut sharing = dataflow(&types, &graph, Some(&shared));
        record(&mut sharing);
        let answer = sharing.summary(id(MIDDLE), 0).as_deref().map(shape);
        assert_eq!((answer, left(&sharing)), (expected, left(&alone)));
    }
}

#[test]
fn only_rows_the_table_was_built_from_share_it() {
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());
    let other_types = types.clone();
    assert!(
        DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .share_summaries(&shared, NOMINAL)
    );
    // Other declarations, another slot kind, or a closure with a dynamic call.
    assert!(
        !DescriptorAnalysis::with_borrowed_storage_slots(&other_types, &graph)
            .share_summaries(&shared, NOMINAL)
    );
    assert!(
        !DescriptorAnalysis::with_reference_slots(&types, &graph).share_summaries(&shared, NOMINAL)
    );
    let dynamic = table(&types, vec![id(MIDDLE)]);
    assert!(
        !DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph)
            .share_summaries(&dynamic, NOMINAL)
    );
    // An analysis that already computed summaries keeps its own summaries.
    let mut started = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert!(started.result_slots(id(LEAF)).is_some());
    assert!(!started.share_summaries(&shared, NOMINAL));
}

#[test]
fn dataflow_finds_each_row_of_an_unsorted_slice_and_refuses_a_repeated_identity() {
    let types = types();
    // Declaration order differs from identity order, and the leaf appears
    // twice, so the sorted lookup must find each row and refuse the leaf.
    let graph = [
        returning(OTHER_TOP, Some(MIDDLE)),
        returning(LEAF, None),
        returning(TOP, Some(MIDDLE)),
        returning(MIDDLE, Some(LEAF)),
        returning(LEAF, None),
    ];
    let dataflow = dataflow(&types, &graph, None);
    assert!(dataflow.machine(id(LEAF)).is_none());
    for (identity, row) in [(OTHER_TOP, 0), (TOP, 2), (MIDDLE, 3)] {
        assert!(std::ptr::eq(
            dataflow.machine(id(identity)).unwrap(),
            &graph[row]
        ));
    }
    assert!(dataflow.machine(id(5)).is_none());
    assert!(dataflow.machines.unique(id(LEAF)).is_none());
}

#[test]
fn precise_write_frames_share_across_analyses_and_clear_on_mutation() {
    let types = types();
    let graph = graph();
    let shared = table(&types, Vec::new());

    let mut unshared = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    let expected = unshared
        .precise_write_frame(id(TOP))
        .expect("unshared precise write frame")
        .expect("top frame populated");

    let mut first = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert!(first.share_summaries(&shared, NOMINAL));
    let first_frame = first
        .precise_write_frame(id(TOP))
        .expect("first shared precise write frame")
        .expect("top frame cached");
    assert_eq!(first_frame.as_ref(), expected.as_ref());
    assert!(shared.precise_write_frame(id(TOP)).is_some());
    assert!(shared.precise_write_frame(id(MIDDLE)).is_some());
    assert!(shared.precise_write_frame(id(LEAF)).is_some());

    let mut second = DescriptorAnalysis::with_borrowed_storage_slots(&types, &graph);
    assert!(second.share_summaries(&shared, NOMINAL));
    let second_frame = second
        .precise_write_frame(id(TOP))
        .expect("second shared precise write frame")
        .expect("top frame reused");
    assert!(Arc::ptr_eq(&first_frame, &second_frame));
}
