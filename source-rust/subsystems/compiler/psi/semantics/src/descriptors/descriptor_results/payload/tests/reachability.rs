// Unit tests for backward predicate-aware reachability, parameter rebinding,
// and history-extension frontiers over descriptor flow graphs.

use super::*;
use crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge;
use semantic_vocabulary::BlockId;

fn position(block: u64) -> DescriptorPosition {
    (BlockId::new(block).unwrap(), 0)
}
fn value(index: u64) -> ValueId {
    ValueId::new(index).unwrap()
}
fn boolean(index: u64) -> ScalarTerm {
    ScalarTerm::value(
        value(index),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    )
}
fn selected(index: u64, polarity: bool) -> Option<Proposition> {
    Some(Proposition::Equal(
        ScalarTerm::Boolean(polarity),
        boolean(index),
    ))
}
fn step(targets: &[u64]) -> DescriptorFlowStep {
    DescriptorFlowStep {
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
    }
}

#[derive(Default)]
struct Graph {
    flow: FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    predicates: crate::descriptors::descriptor_results::FlatIdSlices<
        DescriptorPosition,
        Option<Proposition>,
    >,
    bindings: crate::descriptors::descriptor_results::FlatIdSlices<
        (DescriptorPosition, usize),
        (ValueId, ScalarTerm),
    >,
    parameters: FlatIdMap<BlockId, ScalarIdList>,
    definitions: FlatIdMap<DescriptorPosition, ScalarIdList>,
}
impl Graph {
    fn query(&self) -> QueryFlow<'_> {
        QueryFlow {
            flow: &self.flow,
            predicates: &self.predicates,
            bindings: &self.bindings,
            parameters: &self.parameters,
            definitions: &self.definitions,
        }
    }
}

#[test]
fn long_payload_paths_resolve_entry_and_every_feasible_predecessor() {
    // One linear chain with more edges than the former worklist cutoff.
    let last = 65_538u64;
    let positions: Vec<_> = (1..=last).map(position).collect();
    let incoming = IncomingFlow {
        node_offsets: std::iter::once(0)
            .chain(0..positions.len())
            .zip((0..positions.len()).chain(std::iter::once(positions.len() - 1)))
            .collect(),
        edges: (0..positions.len() - 1)
            .map(|source| (source, 0, source))
            .collect(),
        forward_targets: (1..positions.len()).collect(),
        def_roots: Vec::new(),
        param_roots: Vec::new(),
        derivation_nodes: Vec::new(),
        entry_reachable: std::sync::OnceLock::new(),
        rpo_order: std::sync::OnceLock::new(),
        positions,
    };
    let check = |graph: &Graph, reachable: bool| {
        let query = graph.query();
        let mut known = vec![false; incoming.len()];
        assert_eq!(
            query.reaches_entry_with_incoming(position(1), &incoming, position(last), &mut known),
            Some(reachable)
        );
        let predecessors = query
            .predecessors_with_incoming(&incoming, position(last))
            .unwrap();
        assert_eq!(predecessors.contains(position(1)), reachable);
        assert_eq!(predecessors.includes_edge(position(1), 0), reachable);
        assert!(predecessors.contains(position(2)));
        let edge_mask = query
            .predecessor_edge_mask_with_incoming(&incoming, position(last))
            .unwrap();
        assert_eq!((edge_mask[0] & 1) != 0, reachable);
        assert_ne!((edge_mask[0] & 2), 0);
    };
    let mut graph = Graph::default();
    check(&graph, true);
    graph
        .predicates
        .insert(position(last - 1), [selected(1, true)]);
    check(&graph, true);
    graph.predicates.insert(position(1), [selected(1, false)]);
    check(&graph, false);
}

#[test]
fn differently_bound_edges_to_one_target_remain_distinct() {
    use crate::descriptors::descriptor_results::FlatIdSlices;
    let mut graph = Graph {
        flow: FlatIdMap::from([
            (position(1), step(&[2, 2])),
            (position(2), step(&[3, 4])),
            (position(3), step(&[])),
            (position(4), step(&[])),
        ]),
        predicates: FlatIdSlices::from([(position(2), [selected(1, true), selected(1, false)])]),
        bindings: FlatIdSlices::from([
            ((position(1), 0), [(value(1), ScalarTerm::Boolean(true))]),
            ((position(1), 1), [(value(1), ScalarTerm::Boolean(false))]),
        ]),
        parameters: FlatIdMap::from([(position(2).0, ScalarIdList::Single(value(1)))]),
        ..Default::default()
    };
    let reachable = graph.query().predecessors(position(3)).unwrap();
    assert!(reachable.includes_edge(position(1), 0));
    assert!(!reachable.includes_edge(position(1), 1));
    assert!(!reachable.contains(position(4)));
    graph.bindings.get_mut(&(position(1), 1)).unwrap()[0].1 = boolean(7);
    let reachable = graph.query().predecessors(position(3)).unwrap();
    assert!(reachable.includes_edge(position(1), 1));
    graph.bindings.get_mut(&(position(1), 1)).unwrap()[0].1 =
        ScalarTerm::boolean_equal(boolean(7), boolean(8)).unwrap();
    assert!(
        graph
            .query()
            .predecessors(position(3))
            .unwrap()
            .includes_edge(position(1), 1)
    );
    graph.bindings.clear();
    assert!(
        graph
            .query()
            .predecessors(position(3))
            .unwrap()
            .includes_edge(position(1), 1)
    );
}

#[test]
fn pre_definition_and_post_definition_queries_observe_different_instances() {
    use crate::descriptors::descriptor_results::FlatIdSlices;
    let before = position(1);
    let after = (before.0, 1);
    let mut operation = step(&[]);
    operation.successors.push(DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        edge: None,
        effects: Vec::new(),
        definitions: Vec::new(),
        target: after,
        parameters: Vec::new(),
        bindings: Vec::new(),
    });
    let graph = Graph {
        flow: FlatIdMap::from([
            (before, operation),
            (after, step(&[2, 3])),
            (position(2), step(&[])),
            (position(3), step(&[])),
        ]),
        predicates: FlatIdSlices::from([(after, [selected(1, true), selected(1, false)])]),
        definitions: FlatIdMap::from([(before, ScalarIdList::Single(value(1)))]),
        ..Default::default()
    };
    assert!(!graph.query().predecessors(before).unwrap().contains(after));
    assert!(graph.query().predecessors(after).unwrap().contains(before));
    let requirements = FlatIdMap::from([(value(1), true)]);
    assert_eq!(
        graph.query().before_edge(before, 0, after, &requirements),
        Some(FlatIdMap::new())
    );
}

#[test]
fn parameter_rebinding_is_simultaneous_and_missing_bindings_forget_demands() {
    use crate::descriptors::descriptor_results::FlatIdSlices;
    let mut graph = Graph {
        parameters: FlatIdMap::from([(
            position(2).0,
            ScalarIdList::from(vec![value(1), value(2)]),
        )]),
        bindings: FlatIdSlices::from([(
            (position(1), 0),
            [(value(1), boolean(2)), (value(2), boolean(1))],
        )]),
        ..Default::default()
    };
    let demands = FlatIdMap::from([(value(1), true), (value(2), false)]);
    assert_eq!(
        graph
            .query()
            .before_edge(position(1), 0, position(2), &demands),
        Some(FlatIdMap::from([(value(1), false), (value(2), true)]))
    );
    graph.bindings.clear();
    assert_eq!(
        graph
            .query()
            .before_edge(position(1), 0, position(2), &demands),
        Some(FlatIdMap::new())
    );
}

#[test]
fn query_keeps_backedges_and_retires_new_scalar_instances() {
    use crate::descriptors::descriptor_results::FlatIdSlices;
    let mut graph = Graph {
        flow: FlatIdMap::from([
            (position(1), step(&[2])),
            (position(2), step(&[3, 5])),
            (position(3), step(&[4])),
            (position(4), step(&[2])),
            (position(5), step(&[])),
        ]),
        predicates: FlatIdSlices::from([(position(2), [selected(1, true), selected(1, false)])]),
        parameters: FlatIdMap::from([(position(2).0, ScalarIdList::Single(value(1)))]),
        bindings: FlatIdSlices::from([
            ((position(1), 0), [(value(1), ScalarTerm::Boolean(true))]),
            ((position(4), 0), [(value(1), boolean(7))]),
        ]),
        definitions: FlatIdMap::from([(position(4), ScalarIdList::Single(value(7)))]),
    };
    let reachable = graph.query().predecessors(position(3)).unwrap();
    assert!(reachable.includes_edge(position(3), 0));
    assert!(reachable.includes_edge(position(4), 0));
    assert!(!reachable.contains(position(5)));
    let demands = FlatIdMap::from([(value(7), true)]);
    assert_eq!(
        graph
            .query()
            .before_edge(position(4), 0, position(3), &demands),
        Some(FlatIdMap::new())
    );
    graph.definitions.clear();
    assert_eq!(
        graph
            .query()
            .before_edge(position(4), 0, position(3), &demands),
        Some(demands)
    );
}

#[test]
fn conflicting_unknown_successors_weaken_demands_and_reopen_predecessors() {
    use crate::descriptors::descriptor_results::FlatIdSlices;
    let graph = Graph {
        flow: FlatIdMap::from([
            (position(1), step(&[2])),
            (position(2), step(&[3, 4])),
            (position(3), step(&[5])),
            (position(4), step(&[6])),
            (position(6), step(&[5])),
            (position(5), step(&[])),
        ]),
        predicates: FlatIdSlices::from([(position(2), [selected(1, true), selected(1, false)])]),
        parameters: FlatIdMap::from([(position(2).0, ScalarIdList::Single(value(1)))]),
        bindings: FlatIdSlices::from([(
            (position(1), 0),
            [(value(1), ScalarTerm::Boolean(false))],
        )]),
        ..Default::default()
    };
    let reachable = graph.query().predecessors(position(5)).unwrap();
    assert!(reachable.includes_edge(position(1), 0));
    assert!(reachable.includes_edge(position(2), 0));
    assert!(reachable.includes_edge(position(2), 1));
}

#[test]
fn history_extension_requires_identical_incoming_edges_for_every_retained_position() {
    let graph = Graph {
        flow: FlatIdMap::from([
            (position(1), step(&[2, 3])),
            (position(2), step(&[4])),
            (position(3), step(&[4])),
            (position(4), step(&[5])),
            (position(5), step(&[])),
        ]),
        ..Default::default()
    };
    let before = graph.query().predecessors(position(4)).unwrap();
    let after = graph.query().predecessors(position(5)).unwrap();
    assert_eq!(
        after.extension_frontier(&before, &graph.flow).unwrap(),
        VecDeque::from([position(4)])
    );
    assert!(before.extension_frontier(&after, &graph.flow).is_none());
    assert!(
        before
            .extension_frontier(&before, &graph.flow)
            .unwrap()
            .is_empty()
    );
    let filtered = Reachability {
        positions: [position(1), position(2), position(4)]
            .into_iter()
            .collect(),
        edges: [(position(1), 0), (position(2), 0)].into_iter().collect(),
    };
    assert!(after.extension_frontier(&filtered, &graph.flow).is_none());
    assert!(after.compatible_frontier(&filtered, &graph.flow).is_none());
    assert!(filtered.compatible_frontier(&after, &graph.flow).is_none());

    let mut left = graph.query().predecessors(position(2)).unwrap();
    let right = graph.query().predecessors(position(3)).unwrap();
    assert_eq!(
        right.compatible_frontier(&left, &graph.flow).unwrap(),
        VecDeque::from([position(1)])
    );
    left.merge(right);
    assert_eq!(
        after.compatible_frontier(&left, &graph.flow).unwrap(),
        VecDeque::from([position(2), position(3)])
    );
}
