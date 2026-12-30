// Verifies that observed storage locations and captured SSA scalars remain
// unmodified along every feasible control-flow path from producer or entry to use.

use super::{
    DescriptorAnalysis, DescriptorContentsQuery, DescriptorMachine, DescriptorPayloadTarget,
    FlatIdMap, descriptor_machine,
};
use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPosition,
};
use semantic_vocabulary::MachineId;
use semantic_vocabulary::ValueId;
use std::collections::VecDeque;
use terminal_psi::StructuralTypeDeclaration;

struct ScalarCaptureEdge {
    target: usize,
    parameters: Vec<ValueId>,
}

struct ScalarCaptureStep {
    definitions: Vec<ValueId>,
    successors: Vec<ScalarCaptureEdge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScalarCaptureFailure {
    UnknownPosition(DescriptorPosition),
    InvalidFlow,
}

pub(crate) struct ScalarCaptureAnalysis {
    coordinates: Vec<DescriptorPosition>, // Sorted positions; indices are the dense node IDs for `steps` and buffers.
    entry: usize,                         // Dense index of the machine's entry position.
    steps: Vec<ScalarCaptureStep>,        // Parallel to `coordinates`.
    versions: Vec<Option<bool>>, // Reusable per-solve must-analysis lattice (`None` = unvisited).
    queued: Vec<bool>, // Reusable worklist membership flags preventing duplicate enqueues.
    pending: VecDeque<usize>, // Reusable BFS worklist cleared at the start of each `solve`.
}

impl ScalarCaptureAnalysis {
    pub fn new(machine: &DescriptorMachine) -> Result<Self, &'static str> {
        let coordinates: Vec<DescriptorPosition> = machine.flow.keys().copied().collect();
        let entry = coordinates
            .binary_search(&machine.entry)
            .map_err(|_| "scalar capture graph has no entry")?;
        let mut steps = Vec::with_capacity(coordinates.len());
        for (&position, step) in &machine.flow {
            let mut successors = Vec::with_capacity(step.successor_count());
            let mut missing_target = false;
            step.for_each_successor_target(|target_pos| {
                if missing_target {
                    return;
                }
                let Ok(target) = coordinates.binary_search(&target_pos) else {
                    missing_target = true;
                    return;
                };
                let parameters = if target_pos.1 == 0 {
                    machine
                        .payload_scalar_parameters
                        .get(&target_pos.0)
                        .map(|ids| ids.as_slice().to_vec())
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                successors.push(ScalarCaptureEdge { target, parameters });
            });
            if missing_target {
                return Err("scalar capture graph has an absent target");
            }
            steps.push(ScalarCaptureStep {
                definitions: machine
                    .payload_scalar_definitions
                    .get(&position)
                    .map(|ids| ids.as_slice().to_vec())
                    .unwrap_or_default(),
                successors,
            });
        }
        Ok(Self {
            entry,
            versions: vec![None; steps.len()],
            queued: vec![false; steps.len()],
            pending: VecDeque::new(),
            coordinates,
            steps,
        })
    }

    fn require_on_edges(
        &mut self,
        source: DescriptorPosition,
        observation: DescriptorPosition,
        values: &[ValueId],
        includes_edge: impl Fn(DescriptorPosition, usize) -> bool,
    ) -> Result<bool, ScalarCaptureFailure> {
        let source = self
            .coordinates
            .binary_search(&source)
            .map_err(|_| ScalarCaptureFailure::UnknownPosition(source))?;
        let observation = self
            .coordinates
            .binary_search(&observation)
            .map_err(|_| ScalarCaptureFailure::UnknownPosition(observation))?;
        if values.len() <= 1 || values.windows(2).all(|pair| pair[0] < pair[1]) {
            return self.solve(source, observation, values, includes_edge);
        }
        let mut values = values.to_vec();
        if !values.is_sorted() {
            values.sort_unstable();
        }
        values.dedup();
        self.solve(source, observation, &values, includes_edge)
    }

    fn solve(
        &mut self,
        source: usize,
        observation: usize,
        values: &[ValueId],
        includes_edge: impl Fn(DescriptorPosition, usize) -> bool,
    ) -> Result<bool, ScalarCaptureFailure> {
        let contains_value = |value: &ValueId| match values {
            [] => false,
            [only] => value == only,
            _ => values.binary_search(value).is_ok(),
        };
        self.versions.fill(None);
        self.queued.fill(false);
        self.pending.clear();
        self.versions[self.entry] = Some(false);
        self.queued[self.entry] = true;
        self.pending.push_back(self.entry);
        while let Some(current) = self.pending.pop_front() {
            self.queued[current] = false;
            let before = self.versions[current].ok_or(ScalarCaptureFailure::InvalidFlow)?;
            let step = &self.steps[current];
            let after = if current == source {
                true
            } else {
                before && (values.is_empty() || !step.definitions.iter().any(contains_value))
            };
            for (ordinal, edge) in step.successors.iter().enumerate() {
                if !includes_edge(self.coordinates[current], ordinal) {
                    continue;
                }
                let arrival =
                    after && (values.is_empty() || !edge.parameters.iter().any(contains_value));
                let joined = self.versions[edge.target].map_or(arrival, |old| old && arrival);
                if self.versions[edge.target] != Some(joined) {
                    self.versions[edge.target] = Some(joined);
                    if !self.queued[edge.target] {
                        self.queued[edge.target] = true;
                        self.pending.push_back(edge.target);
                    }
                }
            }
        }
        Ok(self.versions[observation] == Some(true))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProducedPayloadVersion {
    pub producer: DescriptorPosition, // Unique local whole-value producer step for `payload.root`.
    pub payload: DescriptorLocation, // Unmodified whole-value storage home observed at the query point.
}

pub fn unchanged_payload_producer(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    observation: DescriptorPosition,
    query: &DescriptorContentsQuery,
) -> Result<ProducedPayloadVersion, &'static str> {
    let machine =
        descriptor_machine(graph, identity).ok_or("produced payload machine is absent")?;
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, graph);
    let targets = analysis
        .payload_targets(identity, observation, query)
        .ok_or("produced payload borrow has unresolved backing")?;
    let [
        DescriptorPayloadTarget::Storage {
            location: payload,
            completed: None,
        },
    ] = targets.as_slice()
    else {
        return Err("produced payload borrow does not resolve to one original storage home");
    };
    let mut producers = machine
        .payload_producers
        .iter()
        .filter(|(_, root)| **root == payload.root);
    let (&producer, _) = producers
        .next()
        .ok_or("observed payload has no local whole-value producer")?;
    if producers.next().is_some() {
        return Err("observed payload has multiple whole-value producers");
    }
    require_version(machine, &mut analysis, producer, observation, payload)?;
    Ok(ProducedPayloadVersion {
        producer,
        payload: payload.clone(),
    })
}

pub(crate) fn require_unchanged_produced_payload(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    producer: DescriptorPosition,
    observation: DescriptorPosition,
    payload: &DescriptorLocation,
) -> Result<(), &'static str> {
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, graph);
    require_unchanged_produced_payload_in(
        types,
        graph,
        &mut analysis,
        identity,
        producer,
        observation,
        payload,
    )
}

/// Reuse the caller's prepared storage history. A missing or changed
/// version is an error, including an unresolved write on any arrival.
pub(crate) fn require_unchanged_produced_payload_in<'rows>(
    types: &[StructuralTypeDeclaration],
    graph: impl Into<crate::module_analyses::DescriptorRowView<'rows>>,
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    producer: DescriptorPosition,
    observation: DescriptorPosition,
    payload: &DescriptorLocation,
) -> Result<(), &'static str> {
    let graph = graph.into();
    if !analysis.uses_source_graph(types, graph) {
        return Err("produced storage analysis belongs to another immutable source graph");
    }
    let machine = graph
        .find(identity)
        .ok_or("produced payload machine is absent")?;
    require_version(machine, analysis, producer, observation, payload)
}

fn require_version(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    producer: DescriptorPosition,
    observation: DescriptorPosition,
    payload: &DescriptorLocation,
) -> Result<(), &'static str> {
    if !payload.path.is_empty()
        || machine.payload_producers.get(&producer) != Some(&payload.root)
        || producer == observation
    {
        return Err("payload query does not name a completed whole-value producer");
    }
    require_unchanged_between(
        machine,
        analysis,
        producer,
        observation,
        &DescriptorPayloadTarget::current(payload.clone()),
    )
}

pub fn require_unchanged_observed_storage(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    completed_observation: DescriptorPosition,
    use_position: DescriptorPosition,
    storage: &DescriptorPayloadTarget,
) -> Result<(), &'static str> {
    require_preserved_observed_storage(
        types,
        graph,
        identity,
        completed_observation,
        use_position,
        storage,
        |_| false,
    )
}

/// Check the observation on every path, permitting only writes proved to preserve
/// the property being observed. Ordinary value and descriptor observations permit none.
pub(crate) fn require_preserved_observed_storage(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    completed_observation: DescriptorPosition,
    use_position: DescriptorPosition,
    storage: &DescriptorPayloadTarget,
    preserved_write: impl Fn(DescriptorPosition) -> bool,
) -> Result<(), &'static str> {
    let machine =
        descriptor_machine(graph, identity).ok_or("observed storage machine is absent")?;
    if completed_observation == use_position {
        return Err("storage observation has not completed before its use");
    }
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, graph);
    require_preserved_from(
        machine,
        &mut analysis,
        VersionStart::Completed(completed_observation),
        use_position,
        storage,
        None,
        preserved_write,
    )
}

/// Compare the inputs observed by two instructions. A write by the first
/// instruction itself already changes the second observation.
pub(crate) fn require_unchanged_between_inputs(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    analysis: &mut DescriptorAnalysis<'_>,
    machine: MachineId,
    first: DescriptorPosition,
    later: DescriptorPosition,
    storage: &DescriptorPayloadTarget,
) -> Result<(), &'static str> {
    if !analysis.uses_source_graph(types, graph) {
        return Err("input observations belong to another immutable source graph");
    }
    let machine = descriptor_machine(graph, machine).ok_or("observed storage machine is absent")?;
    require_unchanged_from(
        machine,
        analysis,
        VersionStart::Before(first),
        later,
        storage,
        None,
    )
}

fn require_unchanged_between(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    producer: DescriptorPosition,
    observation: DescriptorPosition,
    payload: &DescriptorPayloadTarget,
) -> Result<(), &'static str> {
    require_unchanged_from(
        machine,
        analysis,
        VersionStart::Completed(producer),
        observation,
        payload,
        None,
    )
}

pub fn require_unchanged_entry_storage(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    observation: DescriptorPosition,
    payload: &DescriptorPayloadTarget,
) -> Result<(), &'static str> {
    if !analysis.uses_source_graph(types, graph) {
        return Err("entry storage analysis belongs to another immutable source graph");
    }
    let machine = descriptor_machine(graph, identity).ok_or("entry payload machine is absent")?;
    require_unchanged_from(
        machine,
        analysis,
        VersionStart::Entry,
        observation,
        payload,
        None,
    )
}

pub(crate) fn require_unchanged_entry_storage_with_incoming(
    types: &[StructuralTypeDeclaration],
    graph: crate::module_analyses::DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    observation: DescriptorPosition,
    payload: &DescriptorPayloadTarget,
    incoming: &super::payload_reachability::IncomingFlow,
) -> Result<(), &'static str> {
    if !analysis.uses_source_graph(types, graph) {
        return Err("entry storage analysis belongs to another immutable source graph");
    }
    let machine = graph
        .find(identity)
        .ok_or("entry payload machine is absent")?;
    require_unchanged_from(
        machine,
        analysis,
        VersionStart::Entry,
        observation,
        payload,
        Some(incoming),
    )
}

#[derive(Clone, Copy)]
enum VersionStart {
    Entry, // Alive before the entry instruction (so a write at entry invalidates it).
    Before(DescriptorPosition), // Alive before `position` executes (so a write by `position` itself invalidates it).
    Completed(DescriptorPosition), // Becomes alive only after `position` completes.
}

fn require_unchanged_from(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    start: VersionStart,
    observation: DescriptorPosition,
    payload: &DescriptorPayloadTarget,
    incoming: Option<&super::payload_reachability::IncomingFlow>,
) -> Result<(), &'static str> {
    require_preserved_from(
        machine,
        analysis,
        start,
        observation,
        payload,
        incoming,
        |_| false,
    )
}

fn require_preserved_from(
    machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    start: VersionStart,
    observation: DescriptorPosition,
    payload: &DescriptorPayloadTarget,
    incoming: Option<&super::payload_reachability::IncomingFlow>,
    preserved_write: impl Fn(DescriptorPosition) -> bool,
) -> Result<(), &'static str> {
    let identity = machine.id;
    let owned_incoming;
    let incoming = match incoming {
        Some(incoming) => incoming,
        None => {
            owned_incoming = super::payload_reachability::incoming_flow(&machine.flow)
                .ok_or("produced payload observation has unresolved control flow")?;
            &owned_incoming
        }
    };
    let observation_index = incoming
        .index(observation)
        .ok_or("produced payload observation has unresolved control flow")?;
    let home = match payload {
        DescriptorPayloadTarget::Storage {
            location,
            completed: None,
        } => location.clone(),
        DescriptorPayloadTarget::Storage {
            completed: Some(_), ..
        } => return Err("a captured constructor value is not current mutable storage"),
        DescriptorPayloadTarget::Incoming(query) => DescriptorLocation::whole(query.root),
    };
    let overlaps =
        |location: &DescriptorLocation| home.contains(location) || location.contains(&home);
    let has_unresolved = !machine.unresolved_contents_writes.is_empty();
    let has_invalidations = !machine.payload_invalidations.is_empty();
    let has_def_root = incoming.has_def_root(home.root);
    let has_param_root = incoming.has_param_root(home.root);
    let steps = machine.flow.as_slice();
    // Fast path for entry storage when no definition, invalidation, parameter
    // rebinding, or reachable derivation can overlap `home`.
    if matches!(start, VersionStart::Entry)
        && !has_unresolved
        && !has_invalidations
        && !has_def_root
        && !has_param_root
    {
        let _entry_index = incoming
            .index(machine.entry)
            .ok_or("payload version flow names an absent position")?;
        let no_predicates = machine.payload_edge_predicates.is_empty();
        let mut all_clear = true;
        'derivations: for &node_idx in incoming.derivation_nodes() {
            if no_predicates && !incoming.is_entry_reachable(machine.entry, node_idx) {
                continue;
            }
            let (position, ref step) = steps[node_idx];
            if preserved_write(position) {
                continue;
            }
            for (_, destination) in &step.derivations {
                if machine.payload_producers.get(&position) == Some(&destination.root) {
                    continue;
                }
                let Some(destinations) = analysis.storage_origins(identity, position, destination)
                else {
                    all_clear = false;
                    break 'derivations;
                };
                if destinations.iter().any(overlaps) {
                    all_clear = false;
                    break 'derivations;
                }
            }
        }
        if all_clear {
            let reaches = if no_predicates {
                incoming.is_entry_reachable(machine.entry, observation_index)
            } else {
                let mut known = vec![false; incoming.len()];
                super::payload_reachability::reaches_entry_with_incoming(
                    machine,
                    incoming,
                    observation,
                    &mut known,
                )
                .ok_or("produced payload observation has unresolved control flow")?
            };
            return if reaches {
                Ok(())
            } else {
                Err(
                    "produced payload is absent, replaced or possibly modified before this observation",
                )
            };
        }
    }
    let edge_mask = super::payload_reachability::predecessor_edge_mask_with_incoming(
        machine,
        incoming,
        observation,
    )
    .ok_or("produced payload observation has unresolved control flow")?;
    let unchanged = version_flow_from_dense(
        &machine.flow,
        incoming,
        machine.entry,
        start,
        observation_index,
        &edge_mask,
        |position, step| {
            if preserved_write(position) {
                return Ok(false);
            }
            if has_unresolved && machine.unresolved_contents_writes.contains(&position) {
                return Ok(true);
            }
            if has_def_root && step.definitions.iter().any(overlaps) {
                return Ok(true);
            }
            if has_invalidations {
                for query in machine
                    .payload_invalidations
                    .get(&position)
                    .into_iter()
                    .flatten()
                {
                    let Some(targets) = query
                        .as_ref()
                        .and_then(|query| analysis.payload_targets(identity, position, query))
                    else {
                        return Ok(true);
                    };
                    if targets.iter().any(|target| match target {
                        DescriptorPayloadTarget::Storage {
                            location,
                            completed: None,
                        } => overlaps(location),
                        DescriptorPayloadTarget::Storage {
                            completed: Some(_), ..
                        } => true,
                        DescriptorPayloadTarget::Incoming(_) => true,
                    }) {
                        return Ok(true);
                    }
                }
            }
            for (_, destination) in &step.derivations {
                if machine.payload_producers.get(&position) == Some(&destination.root) {
                    continue;
                }
                let Some(destinations) = analysis.storage_origins(identity, position, destination)
                else {
                    return Ok(true);
                };
                if destinations.iter().any(overlaps) {
                    return Ok(true);
                }
            }
            Ok(false)
        },
        |edge| {
            has_param_root
                && edge
                    .parameters
                    .iter()
                    .any(|parameter| parameter.contains(&home) || home.contains(parameter))
        },
    )?;
    if unchanged {
        Ok(())
    } else {
        Err("produced payload is absent, replaced or possibly modified before this observation")
    }
}

pub(crate) fn require_completed_scalar_capture(
    graph: &[DescriptorMachine],
    identity: MachineId,
    source: DescriptorPosition,
    observation: DescriptorPosition,
    values: &[ValueId],
) -> Result<(), &'static str> {
    if source == observation {
        return Err("evidence capture has not completed before use");
    }
    let machine =
        descriptor_machine(graph, identity).ok_or("evidence capture machine is absent")?;
    let relevant = super::payload_reachability::predecessors(machine, observation)
        .ok_or("evidence capture has unresolved incoming control flow")?;
    let mut analysis = ScalarCaptureAnalysis::new(machine)
        .map_err(|_| "payload version flow names an absent position")?;
    let valid = analysis
        .require_on_edges(source, observation, values, |position, ordinal| {
            relevant.includes_edge(position, ordinal)
        })
        .map_err(|reason| match reason {
            ScalarCaptureFailure::UnknownPosition(_) => {
                "payload version flow names an absent position"
            }
            ScalarCaptureFailure::InvalidFlow => "payload version arrival is absent",
        })?;
    if valid {
        Ok(())
    } else {
        Err("evidence capture is absent or its SSA instance was renewed before use")
    }
}

// Forward must-analysis over the predecessor-filtered edge mask: every feasible
// path from `entry` to `observation_index` must carry `true` (via `old && arrival`)
// with no intervening write or edge parameter replacement. `writes` memoizes
// `modifies` per node so worklist revisits do not repeat alias queries.
fn version_flow_from_dense(
    flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    incoming: &super::payload_reachability::IncomingFlow,
    entry: DescriptorPosition,
    start: VersionStart,
    observation_index: usize,
    edge_mask: &[u64],
    mut modifies: impl FnMut(DescriptorPosition, &DescriptorFlowStep) -> Result<bool, &'static str>,
    replaces_on_arrival: impl Fn(&crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge) -> bool,
) -> Result<bool, &'static str> {
    let steps = flow.as_slice();
    let entry_index = incoming
        .index(entry)
        .ok_or("payload version flow names an absent position")?;
    let start_index = match start {
        VersionStart::Entry => None,
        VersionStart::Completed(producer) | VersionStart::Before(producer) => Some(
            incoming
                .index(producer)
                .ok_or("payload version flow names an absent position")?,
        ),
    };
    let mut versions = vec![None; steps.len()];
    let mut writes = vec![None; steps.len()];
    let mut queued = vec![false; steps.len()];
    versions[entry_index] = Some(matches!(start, VersionStart::Entry));
    queued[entry_index] = true;
    let mut pending = VecDeque::from([entry_index]);
    while let Some(current_index) = pending.pop_front() {
        queued[current_index] = false;
        let (current, ref step) = steps[current_index];
        let before = versions[current_index].ok_or("payload version arrival is absent")?;
        let after =
            if matches!(start, VersionStart::Completed(_)) && start_index == Some(current_index) {
                true
            } else if before
                || (matches!(start, VersionStart::Before(_)) && start_index == Some(current_index))
            {
                let modifies = match writes[current_index] {
                    Some(modifies) => modifies,
                    None => {
                        let result = modifies(current, step)?;
                        writes[current_index] = Some(result);
                        result
                    }
                };
                !modifies
            } else {
                false
            };
        let edge_base = incoming.forward_range(current_index).start;
        match step.flow_successors() {
            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(_) => {
                let edge_id = edge_base;
                if (edge_mask[edge_id / 64] & (1u64 << (edge_id % 64))) != 0 {
                    let target_index = incoming.forward_target(edge_id);
                    let joined = versions[target_index].map_or(after, |old| old && after);
                    if versions[target_index] != Some(joined) {
                        versions[target_index] = Some(joined);
                        if !queued[target_index] {
                            queued[target_index] = true;
                            pending.push_back(target_index);
                        }
                    }
                }
            }
            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                for (ordinal, edge) in edges.iter().enumerate() {
                    let edge_id = edge_base + ordinal;
                    if (edge_mask[edge_id / 64] & (1u64 << (edge_id % 64))) == 0 {
                        continue;
                    }
                    let target_index = incoming.forward_target(edge_id);
                    let arrival = after && !replaces_on_arrival(edge);
                    let joined = versions[target_index].map_or(arrival, |old| old && arrival);
                    if versions[target_index] != Some(joined) {
                        versions[target_index] = Some(joined);
                        if !queued[target_index] {
                            queued[target_index] = true;
                            pending.push_back(target_index);
                        }
                    }
                }
            }
        }
    }
    Ok(versions[observation_index] == Some(true))
}

#[cfg(test)]
fn version_flow_from(
    flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
    start: VersionStart,
    observation: DescriptorPosition,
    includes_edge: impl Fn(DescriptorPosition, usize) -> bool,
    modifies: impl FnMut(DescriptorPosition, &DescriptorFlowStep) -> Result<bool, &'static str>,
    replaces_on_arrival: impl Fn(&crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge) -> bool,
) -> Result<bool, &'static str> {
    let incoming = super::payload_reachability::incoming_flow(flow)
        .ok_or("payload version flow names an absent position")?;
    let observation_index = incoming
        .index(observation)
        .ok_or("payload version flow names an absent position")?;
    let mut edge_mask = vec![0u64; incoming.edge_count().div_ceil(64)];
    for (src_idx, (position, step)) in flow.as_slice().iter().enumerate() {
        let base = incoming.forward_range(src_idx).start;
        for ordinal in 0..step.successor_count() {
            if includes_edge(*position, ordinal) {
                let edge_id = base + ordinal;
                edge_mask[edge_id / 64] |= 1u64 << (edge_id % 64);
            }
        }
    }
    version_flow_from_dense(
        flow,
        &incoming,
        entry,
        start,
        observation_index,
        &edge_mask,
        modifies,
        replaces_on_arrival,
    )
}

#[cfg(test)]
pub(crate) fn unchanged_stored_sources<Source: Ord>(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    identity: MachineId,
    value: ValueId,
    actual_writes: impl FnMut(DescriptorPosition) -> Vec<(DescriptorLocation, Source)>,
) -> Option<Vec<Source>> {
    let machine = descriptor_machine(graph, identity)?;
    let mut reads = machine
        .scalar_payload_reads
        .iter()
        .flat_map(|(position, rows)| {
            rows.iter().filter_map(move |(location, term)| {
                matches!(term, semantic_vocabulary::ScalarTerm::Value { id, .. } if *id == value)
                    .then_some((*position, location))
            })
        });
    let (observation, observed) = reads.next()?;
    if reads.next().is_some() {
        return None;
    }
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, graph);
    unchanged_stored_projection_sources_in(
        types,
        graph,
        &mut analysis,
        identity,
        observation,
        observed,
        actual_writes,
    )
}

pub(crate) fn unchanged_stored_projection_sources_in<Source: Ord>(
    types: &[StructuralTypeDeclaration],
    graph: &[DescriptorMachine],
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    observation: DescriptorPosition,
    observed: &DescriptorLocation,
    actual_writes: impl FnMut(DescriptorPosition) -> Vec<(DescriptorLocation, Source)>,
) -> Option<Vec<Source>> {
    projected_stored_sources_in(
        types,
        graph,
        analysis,
        identity,
        observation,
        observed,
        actual_writes,
        |source, suffix| suffix.is_empty().then_some(source),
    )
}

pub fn projected_stored_sources_in<'rows, Source: Ord>(
    types: &[StructuralTypeDeclaration],
    graph: impl Into<crate::module_analyses::DescriptorRowView<'rows>>,
    analysis: &mut DescriptorAnalysis<'_>,
    identity: MachineId,
    observation: DescriptorPosition,
    observed: &DescriptorLocation,
    mut actual_writes: impl FnMut(DescriptorPosition) -> Vec<(DescriptorLocation, Source)>,
    mut project: impl FnMut(
        Source,
        &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
    ) -> Option<Source>,
) -> Option<Vec<Source>> {
    let graph = graph.into();
    if !analysis.uses_source_graph(types, graph) {
        return None;
    }
    let machine = graph.find(identity)?;
    if !machine.flow.contains_key(&observation) {
        return None;
    }
    let home = direct_owned_storage(types, machine, observed)
        .or_else(|| analysis.location(identity, observation, observed))?;
    let mut sources = Vec::new();
    let mut target = None;
    for &producer in machine.flow.keys() {
        if producer == observation {
            continue;
        }
        for (written, id) in actual_writes(producer) {
            let destination = if machine.payload_producers.get(&producer) == Some(&written.root) {
                written
            } else {
                let Some(destination) = direct_owned_storage(types, machine, &written)
                    .or_else(|| analysis.location(identity, producer, &written))
                else {
                    continue;
                };
                destination
            };
            if destination.root != home.root || !home.path.starts_with(&destination.path) {
                continue;
            }
            let Some(id) = project(id, &home.path[destination.path.len()..]) else {
                continue;
            };
            let current_target =
                target.get_or_insert_with(|| DescriptorPayloadTarget::current(home.clone()));
            if require_unchanged_between(machine, analysis, producer, observation, current_target)
                .is_ok()
            {
                sources.push(id);
            }
        }
    }
    if sources.len() > 1 && !sources.windows(2).all(|pair| pair[0] < pair[1]) {
        if !sources.is_sorted() {
            sources.sort_unstable();
        }
        sources.dedup();
    }
    (!sources.is_empty()).then_some(sources)
}

fn direct_owned_storage(
    types: &[StructuralTypeDeclaration],
    machine: &DescriptorMachine,
    location: &DescriptorLocation,
) -> Option<DescriptorLocation> {
    let place = machine.unique_place(location.root)?;
    if !matches!(place.definition, super::DescriptorDefinition::Local) {
        return None;
    }
    let value_type = *machine.place_types.get(&location.root)?;
    if !super::plain_owned_shape(types.iter(), value_type) {
        return None;
    }
    crate::descriptors::descriptor_lifetimes::descriptor_path(types, value_type, &location.path)?;
    Some(location.clone())
}

#[cfg(test)]
#[path = "tests/versions.rs"]
mod tests;
