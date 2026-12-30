// Builds compact CSR incoming/forward flow graphs and runs backward
// predicate-aware reachability queries over descriptor flow steps.

use super::*;
use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};
use std::collections::VecDeque;

type Conditions = FlatIdMap<ValueId, bool>;

pub(crate) struct Reachability {
    positions: Vec<DescriptorPosition>, // Sorted unique reachable positions (binary-searched).
    edges: Vec<(DescriptorPosition, usize)>, // Sorted unique `(source, successor_ordinal)` feasible edges.
}

impl Reachability {
    #[cfg(test)]
    pub(crate) fn extension_frontier(
        &self,
        previous: &Self,
        flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    ) -> Option<VecDeque<DescriptorPosition>> {
        if !previous.positions.iter().all(|p| self.contains(*p))
            || !previous
                .edges
                .iter()
                .all(|&(pos, ord)| self.includes_edge(pos, ord))
        {
            return None;
        }
        for &(position, ordinal) in &self.edges {
            let target = flow.get(&position)?.successor_target(ordinal)?;
            if previous.contains(target) && !previous.includes_edge(position, ordinal) {
                return None;
            }
        }
        let frontier: Vec<DescriptorPosition> = previous
            .positions
            .iter()
            .copied()
            .filter(|position| {
                flow.get(position)
                    .is_some_and(|step| match step.flow_successors() {
                        crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                            self.includes_edge(*position, 0) && !previous.contains(target)
                        }
                        crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                            edges.iter().enumerate().any(|(ordinal, edge)| {
                                self.includes_edge(*position, ordinal)
                                    && !previous.contains(edge.target)
                            })
                        }
                    })
            })
            .collect();
        Some(VecDeque::from(frontier))
    }

    pub(crate) fn compatible_frontier(
        &self,
        previous: &Self,
        flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    ) -> Option<VecDeque<DescriptorPosition>> {
        for &(position, ordinal) in &self.edges {
            let target = flow.get(&position)?.successor_target(ordinal)?;
            if previous.contains(target) && !previous.includes_edge(position, ordinal) {
                return None;
            }
        }
        for &(position, ordinal) in &previous.edges {
            let target = flow.get(&position)?.successor_target(ordinal)?;
            if self.contains(target) && !self.includes_edge(position, ordinal) {
                return None;
            }
        }
        let frontier: Vec<DescriptorPosition> = previous
            .positions
            .iter()
            .copied()
            .filter(|position| {
                self.contains(*position)
                    && flow
                        .get(position)
                        .is_some_and(|step| match step.flow_successors() {
                            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                                self.includes_edge(*position, 0) && !previous.contains(target)
                            }
                            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                                edges.iter().enumerate().any(|(ordinal, edge)| {
                                    self.includes_edge(*position, ordinal)
                                        && !previous.contains(edge.target)
                                })
                            }
                        })
            })
            .collect();
        Some(VecDeque::from(frontier))
    }

    pub(crate) fn merge(&mut self, previous: Self) {
        merge_sorted_unique(&mut self.positions, previous.positions);
        merge_sorted_unique(&mut self.edges, previous.edges);
    }

    pub(crate) fn from_entry(
        entry: DescriptorPosition,
        flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    ) -> Option<Self> {
        let mut positions = Vec::new();
        let mut edges = Vec::new();
        let mut seen = FlatIdSet::new();
        let mut pending = VecDeque::new();
        if !flow.contains_key(&entry) {
            return None;
        }
        seen.insert(entry);
        pending.push_back(entry);
        while let Some(current) = pending.pop_front() {
            positions.push(current);
            let step = flow.get(&current)?;
            let mut ordinal = 0usize;
            let mut missing_target = false;
            step.for_each_successor_target(|target| {
                if missing_target {
                    return;
                }
                if !flow.contains_key(&target) {
                    missing_target = true;
                    return;
                }
                edges.push((current, ordinal));
                if seen.insert(target) {
                    pending.push_back(target);
                }
                ordinal += 1;
            });
            if missing_target {
                return None;
            }
        }
        positions.sort_unstable();
        edges.sort_unstable();
        Some(Self { positions, edges })
    }

    pub(crate) fn contains(&self, position: DescriptorPosition) -> bool {
        self.positions.binary_search(&position).is_ok()
    }

    pub(crate) fn includes_edge(&self, position: DescriptorPosition, ordinal: usize) -> bool {
        self.edges.binary_search(&(position, ordinal)).is_ok()
    }
}

fn merge_sorted_unique<T: Ord>(destination: &mut Vec<T>, source: Vec<T>) {
    if source.is_empty() {
        return;
    }
    if destination.is_empty() {
        *destination = source;
        return;
    }
    if destination
        .last()
        .zip(source.first())
        .is_some_and(|(last, first)| last < first)
    {
        destination.extend(source);
        return;
    }
    let old = std::mem::take(destination);
    let mut merged = Vec::with_capacity(old.len() + source.len());
    let mut left = old.into_iter().peekable();
    let mut right = source.into_iter().peekable();
    loop {
        match (left.peek(), right.peek()) {
            (Some(a), Some(b)) => match a.cmp(b) {
                std::cmp::Ordering::Less => merged.push(left.next().unwrap()),
                std::cmp::Ordering::Greater => merged.push(right.next().unwrap()),
                std::cmp::Ordering::Equal => {
                    merged.push(left.next().unwrap());
                    let _ = right.next();
                }
            },
            (Some(_), None) => {
                merged.extend(left);
                break;
            }
            (None, Some(_)) => {
                merged.extend(right);
                break;
            }
            (None, None) => break,
        }
    }
    *destination = merged;
}

// Compressed-sparse-row (CSR) index over a `DescriptorMachine`'s flow graph
// so repeated backward reachability and version queries avoid map lookups.
pub(crate) struct IncomingFlow {
    positions: Vec<DescriptorPosition>, // Sorted node coordinates; indices here are the dense node IDs used below.
    node_offsets: Vec<(usize, usize)>, // CSR `(incoming_offset, forward_offset)` per node (len = node_count + 1).
    edges: Vec<(usize, usize, usize)>, // Incoming `(src_idx, successor_ordinal, forward_edge_id)` grouped by destination node.
    forward_targets: Vec<usize>,       // Destination node index for each forward edge ID.
    def_roots: Vec<semantic_vocabulary::PlaceId>, // Sorted unique roots appearing in any step's `definitions`.
    param_roots: Vec<semantic_vocabulary::PlaceId>, // Sorted unique roots appearing in any edge's `parameters`.
    derivation_nodes: Vec<usize>, // Dense indices of nodes whose step has at least one derivation.
    entry_reachable: std::sync::OnceLock<(DescriptorPosition, Vec<u64>)>, // Cached forward-reachability bitset for the first queried entry.
    rpo_order: std::sync::OnceLock<(DescriptorPosition, Box<[u32]>, Box<[u32]>)>, // Lazily cached `(entry, node_to_rank, rank_to_node)` where higher rank = earlier in RPO.
}

impl IncomingFlow {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.positions.len()
    }

    #[inline]
    pub(crate) fn index(&self, position: DescriptorPosition) -> Option<usize> {
        self.positions.binary_search(&position).ok()
    }

    #[inline]
    pub(crate) fn position(&self, node_idx: usize) -> DescriptorPosition {
        self.positions[node_idx]
    }

    #[inline]
    fn incoming_for(&self, destination_index: usize) -> &[(usize, usize, usize)] {
        &self.edges
            [self.node_offsets[destination_index].0..self.node_offsets[destination_index + 1].0]
    }

    #[inline]
    pub(crate) fn edge_count(&self) -> usize {
        self.forward_targets.len()
    }

    #[inline]
    pub(crate) fn forward_range(&self, source_index: usize) -> std::ops::Range<usize> {
        self.node_offsets[source_index].1..self.node_offsets[source_index + 1].1
    }

    #[inline]
    pub(crate) fn forward_target(&self, edge_id: usize) -> usize {
        self.forward_targets[edge_id]
    }

    #[inline]
    pub(crate) fn has_def_root(&self, root: semantic_vocabulary::PlaceId) -> bool {
        if self.def_roots.len() <= 8 {
            self.def_roots.contains(&root)
        } else {
            self.def_roots.binary_search(&root).is_ok()
        }
    }

    #[inline]
    pub(crate) fn has_param_root(&self, root: semantic_vocabulary::PlaceId) -> bool {
        if self.param_roots.len() <= 8 {
            self.param_roots.contains(&root)
        } else {
            self.param_roots.binary_search(&root).is_ok()
        }
    }

    #[inline]
    pub(crate) fn derivation_nodes(&self) -> &[usize] {
        &self.derivation_nodes
    }

    fn compute_entry_reachable(&self, entry: DescriptorPosition) -> Vec<u64> {
        let mut bits = vec![0u64; self.positions.len().div_ceil(64)];
        let Some(entry_idx) = self.index(entry) else {
            return bits;
        };
        bits[entry_idx / 64] |= 1u64 << (entry_idx % 64);
        let mut pending = VecDeque::from([entry_idx]);
        while let Some(src_idx) = pending.pop_front() {
            for edge_id in self.forward_range(src_idx) {
                let dst_idx = self.forward_targets[edge_id];
                let mask = 1u64 << (dst_idx % 64);
                let word = &mut bits[dst_idx / 64];
                if (*word & mask) == 0 {
                    *word |= mask;
                    pending.push_back(dst_idx);
                }
            }
        }
        bits
    }

    pub(crate) fn is_entry_reachable(&self, entry: DescriptorPosition, node_index: usize) -> bool {
        let (stored_entry, bits) = self
            .entry_reachable
            .get_or_init(|| (entry, self.compute_entry_reachable(entry)));
        if *stored_entry == entry {
            (bits[node_index / 64] & (1u64 << (node_index % 64))) != 0
        } else {
            let fresh = self.compute_entry_reachable(entry);
            (fresh[node_index / 64] & (1u64 << (node_index % 64))) != 0
        }
    }

    pub(crate) fn rpo_order(&self, entry: DescriptorPosition) -> Option<(&[u32], &[u32])> {
        let node_count = self.positions.len();
        if node_count == 0 || node_count >= u32::MAX as usize {
            return None;
        }
        let entry_idx = self.index(entry)?;
        let (stored_entry, node_to_rank, rank_to_node) = self.rpo_order.get_or_init(|| {
            let mut node_to_rank = vec![u32::MAX; node_count];
            let mut visited = vec![false; node_count];
            let mut rank_to_node = Vec::with_capacity(node_count);
            let mut stack = vec![(entry_idx, self.node_offsets[entry_idx].1)];
            visited[entry_idx] = true;
            while let Some((node, next_edge)) = stack.last_mut() {
                let node_idx = *node;
                let end_edge = self.node_offsets[node_idx + 1].1;
                if *next_edge < end_edge {
                    let target = self.forward_targets[*next_edge];
                    *next_edge += 1;
                    if !visited[target] {
                        visited[target] = true;
                        stack.push((target, self.node_offsets[target].1));
                    }
                } else {
                    let rank = rank_to_node.len() as u32;
                    node_to_rank[node_idx] = rank;
                    rank_to_node.push(node_idx as u32);
                    stack.pop();
                }
            }
            (
                entry,
                node_to_rank.into_boxed_slice(),
                rank_to_node.into_boxed_slice(),
            )
        });
        (*stored_entry == entry).then_some((node_to_rank.as_ref(), rank_to_node.as_ref()))
    }
}

pub(crate) fn incoming_flow(
    flow: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
) -> Option<IncomingFlow> {
    let node_count = flow.len();
    let positions: Vec<DescriptorPosition> = flow.keys().copied().collect();
    let mut node_offsets = vec![(0usize, 0usize); node_count + 1];
    let mut forward_targets = Vec::new();
    let mut resolved = Vec::new();
    let mut def_roots = Vec::new();
    let mut param_roots = Vec::new();
    let mut derivation_nodes = Vec::new();
    for (source_index, step) in flow.values().enumerate() {
        node_offsets[source_index].1 = forward_targets.len();
        if !step.derivations.is_empty() {
            derivation_nodes.push(source_index);
        }
        for def in &step.definitions {
            def_roots.push(def.root);
        }
        match step.flow_successors() {
            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                let destination_index = positions.binary_search(&target).ok()?;
                let edge_id = forward_targets.len();
                forward_targets.push(destination_index);
                node_offsets[destination_index + 1].0 += 1;
                resolved.push((destination_index, source_index, 0, edge_id));
            }
            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                for (ordinal, edge) in edges.iter().enumerate() {
                    let destination_index = positions.binary_search(&edge.target).ok()?;
                    let edge_id = forward_targets.len();
                    forward_targets.push(destination_index);
                    node_offsets[destination_index + 1].0 += 1;
                    resolved.push((destination_index, source_index, ordinal, edge_id));
                    for parameter in &edge.parameters {
                        param_roots.push(parameter.root);
                    }
                }
            }
        }
    }
    node_offsets[node_count].1 = forward_targets.len();
    if def_roots.len() > 1 {
        def_roots.sort_unstable();
        def_roots.dedup();
    }
    if param_roots.len() > 1 {
        param_roots.sort_unstable();
        param_roots.dedup();
    }
    let mut running = 0usize;
    for slot in &mut node_offsets {
        running += slot.0;
        slot.0 = running;
    }
    let mut cursors: Vec<usize> = node_offsets[..node_count]
        .iter()
        .map(|&(inc, _)| inc)
        .collect();
    let mut edges = vec![(0usize, 0usize, 0usize); running];
    for (destination_index, source_index, ordinal, edge_id) in resolved {
        let slot = cursors[destination_index];
        edges[slot] = (source_index, ordinal, edge_id);
        cursors[destination_index] = slot + 1;
    }
    Some(IncomingFlow {
        positions,
        node_offsets,
        edges,
        forward_targets,
        def_roots,
        param_roots,
        derivation_nodes,
        entry_reachable: std::sync::OnceLock::new(),
        rpo_order: std::sync::OnceLock::new(),
    })
}

pub(crate) fn predecessors(
    machine: &DescriptorMachine,
    query: DescriptorPosition,
) -> Option<Reachability> {
    let incoming = incoming_flow(&machine.flow)?;
    predecessors_with_incoming(machine, &incoming, query)
}

pub(crate) fn reaches_entry_with_incoming(
    machine: &DescriptorMachine,
    incoming: &IncomingFlow,
    query: DescriptorPosition,
    known_reaches_entry: &mut [bool],
) -> Option<bool> {
    QueryFlow {
        #[cfg(test)]
        flow: &machine.flow,
        predicates: &machine.payload_edge_predicates,
        bindings: &machine.payload_scalar_bindings,
        parameters: &machine.payload_scalar_parameters,
        definitions: &machine.payload_scalar_definitions,
    }
    .reaches_entry_with_incoming(machine.entry, incoming, query, known_reaches_entry)
}

pub(crate) fn edge_is_feasible(
    machine: &DescriptorMachine,
    position: DescriptorPosition,
    ordinal: usize,
    target: DescriptorPosition,
) -> Option<bool> {
    machine.flow.get(&target)?;
    Some(
        QueryFlow {
            #[cfg(test)]
            flow: &machine.flow,
            predicates: &machine.payload_edge_predicates,
            bindings: &machine.payload_scalar_bindings,
            parameters: &machine.payload_scalar_parameters,
            definitions: &machine.payload_scalar_definitions,
        }
        .before_edge(position, ordinal, target, &Conditions::new())
        .is_some(),
    )
}

pub(crate) fn predecessors_with_incoming(
    machine: &DescriptorMachine,
    incoming: &IncomingFlow,
    query: DescriptorPosition,
) -> Option<Reachability> {
    QueryFlow {
        #[cfg(test)]
        flow: &machine.flow,
        predicates: &machine.payload_edge_predicates,
        bindings: &machine.payload_scalar_bindings,
        parameters: &machine.payload_scalar_parameters,
        definitions: &machine.payload_scalar_definitions,
    }
    .predecessors_with_incoming(incoming, query)
}

pub(crate) fn predecessors_union_with_incoming(
    machine: &DescriptorMachine,
    incoming: &IncomingFlow,
    queries: &[DescriptorPosition],
) -> Option<Reachability> {
    QueryFlow {
        #[cfg(test)]
        flow: &machine.flow,
        predicates: &machine.payload_edge_predicates,
        bindings: &machine.payload_scalar_bindings,
        parameters: &machine.payload_scalar_parameters,
        definitions: &machine.payload_scalar_definitions,
    }
    .predecessors_union_with_incoming(incoming, queries)
}

/// Dense bitset equivalent of [`predecessors_with_incoming`] keyed by
/// `IncomingFlow` forward edge IDs, avoiding per-query edge sorting and
/// binary searches.
pub(crate) fn predecessor_edge_mask_with_incoming(
    machine: &DescriptorMachine,
    incoming: &IncomingFlow,
    query: DescriptorPosition,
) -> Option<Vec<u64>> {
    QueryFlow {
        #[cfg(test)]
        flow: &machine.flow,
        predicates: &machine.payload_edge_predicates,
        bindings: &machine.payload_scalar_bindings,
        parameters: &machine.payload_scalar_parameters,
        definitions: &machine.payload_scalar_definitions,
    }
    .predecessor_edge_mask_with_incoming(incoming, query)
}

struct QueryFlow<'flow> {
    #[cfg(test)]
    flow: &'flow FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    predicates: &'flow super::FlatIdSlices<DescriptorPosition, Option<Proposition>>,
    bindings: &'flow super::FlatIdSlices<(DescriptorPosition, usize), (ValueId, ScalarTerm)>,
    parameters: &'flow FlatIdMap<semantic_vocabulary::BlockId, ScalarIdList>,
    definitions: &'flow FlatIdMap<DescriptorPosition, ScalarIdList>,
}

// Both backward searches queue each position once without predicates. With
// predicates, only a strict loss of conditions can reopen a visited position.
// Each position's first arrival supplies a finite set, even on a cycle.
fn merge_arrival(stored: &mut Option<Conditions>, arrival: Conditions) -> bool {
    let Some(previous) = stored else {
        *stored = Some(arrival);
        return true;
    };
    let count = previous.len();
    previous.retain(|value, polarity| arrival.get(value) == Some(polarity));
    previous.len() < count
}

impl QueryFlow<'_> {
    #[cfg(test)]
    fn predecessors(&self, query: DescriptorPosition) -> Option<Reachability> {
        let incoming = incoming_flow(self.flow)?;
        self.predecessors_with_incoming(&incoming, query)
    }

    fn reaches_entry_with_incoming(
        &self,
        entry: DescriptorPosition,
        incoming: &IncomingFlow,
        query: DescriptorPosition,
        known_reaches_entry: &mut [bool],
    ) -> Option<bool> {
        let position_count = incoming.positions.len();
        if known_reaches_entry.len() != position_count {
            return None;
        }
        let query_index = incoming.index(query)?;
        if query == entry || known_reaches_entry[query_index] {
            return Some(true);
        }
        if !incoming.is_entry_reachable(entry, query_index) {
            return Some(false);
        }
        if self.predicates.is_empty() {
            known_reaches_entry[query_index] = true;
            return Some(true);
        }
        let mut conditions: Vec<Option<Conditions>> = vec![None; position_count];
        conditions[query_index] = Some(Conditions::new());
        let mut in_queue = vec![false; position_count];
        in_queue[query_index] = true;
        let mut pending = VecDeque::from([query_index]);
        while let Some(dst_idx) = pending.pop_front() {
            in_queue[dst_idx] = false;
            let destination = incoming.positions[dst_idx];
            let destination_cond = conditions[dst_idx].as_ref()?.clone();
            for &(src_idx, ordinal, _) in incoming.incoming_for(dst_idx) {
                let position = incoming.positions[src_idx];
                let Some(arrival) =
                    self.before_edge(position, ordinal, destination, &destination_cond)
                else {
                    continue;
                };
                if position == entry || (arrival.is_empty() && known_reaches_entry[src_idx]) {
                    known_reaches_entry[query_index] = true;
                    return Some(true);
                }
                if merge_arrival(&mut conditions[src_idx], arrival) && !in_queue[src_idx] {
                    in_queue[src_idx] = true;
                    pending.push_back(src_idx);
                }
            }
        }
        Some(false)
    }

    fn predecessors_with_incoming(
        &self,
        incoming: &IncomingFlow,
        query: DescriptorPosition,
    ) -> Option<Reachability> {
        self.predecessors_union_with_incoming(incoming, std::slice::from_ref(&query))
    }

    fn predecessors_union_with_incoming(
        &self,
        incoming: &IncomingFlow,
        queries: &[DescriptorPosition],
    ) -> Option<Reachability> {
        if queries.is_empty() {
            return None;
        }
        let position_count = incoming.positions.len();
        if self.predicates.is_empty() {
            let mut visited = vec![false; position_count];
            let mut edges = Vec::new();
            let mut pending = VecDeque::new();
            for &query in queries {
                let query_index = incoming.index(query)?;
                if !visited[query_index] {
                    visited[query_index] = true;
                    pending.push_back(query_index);
                }
            }
            while let Some(dst_idx) = pending.pop_front() {
                for &(src_idx, ordinal, _) in incoming.incoming_for(dst_idx) {
                    edges.push((incoming.positions[src_idx], ordinal));
                    if !visited[src_idx] {
                        visited[src_idx] = true;
                        pending.push_back(src_idx);
                    }
                }
            }
            let positions: Vec<DescriptorPosition> = incoming
                .positions
                .iter()
                .enumerate()
                .filter_map(|(idx, &pos)| visited[idx].then_some(pos))
                .collect();
            if edges.len() > 1 && !edges.windows(2).all(|pair| pair[0] < pair[1]) {
                if !edges.is_sorted() {
                    edges.sort_unstable();
                }
                edges.dedup();
            }
            return Some(Reachability { positions, edges });
        }
        let mut conditions: Vec<Option<Conditions>> = vec![None; position_count];
        let mut edges = Vec::new();
        let mut in_queue = vec![false; position_count];
        let mut pending = VecDeque::new();
        for &query in queries {
            let query_index = incoming.index(query)?;
            if conditions[query_index].is_none() {
                conditions[query_index] = Some(Conditions::new());
                in_queue[query_index] = true;
                pending.push_back(query_index);
            }
        }
        while let Some(dst_idx) = pending.pop_front() {
            in_queue[dst_idx] = false;
            let destination = incoming.positions[dst_idx];
            let destination_condition = conditions[dst_idx].as_ref()?.clone();
            for &(src_idx, ordinal, _) in incoming.incoming_for(dst_idx) {
                let position = incoming.positions[src_idx];
                let Some(arrival) =
                    self.before_edge(position, ordinal, destination, &destination_condition)
                else {
                    continue;
                };
                edges.push((position, ordinal));
                if merge_arrival(&mut conditions[src_idx], arrival) && !in_queue[src_idx] {
                    in_queue[src_idx] = true;
                    pending.push_back(src_idx);
                }
            }
        }
        let positions: Vec<DescriptorPosition> = incoming
            .positions
            .iter()
            .enumerate()
            .filter_map(|(idx, &pos)| conditions[idx].is_some().then_some(pos))
            .collect();
        if edges.len() > 1 && !edges.windows(2).all(|pair| pair[0] < pair[1]) {
            if !edges.is_sorted() {
                edges.sort_unstable();
            }
            edges.dedup();
        }
        Some(Reachability { positions, edges })
    }

    fn predecessor_edge_mask_with_incoming(
        &self,
        incoming: &IncomingFlow,
        query: DescriptorPosition,
    ) -> Option<Vec<u64>> {
        let query_index = incoming.index(query)?;
        let position_count = incoming.positions.len();
        let mut edge_mask = vec![0u64; incoming.edge_count().div_ceil(64)];
        if self.predicates.is_empty() {
            let mut visited = vec![false; position_count];
            visited[query_index] = true;
            let mut pending = VecDeque::from([query_index]);
            while let Some(dst_idx) = pending.pop_front() {
                for &(src_idx, _, edge_id) in incoming.incoming_for(dst_idx) {
                    edge_mask[edge_id / 64] |= 1u64 << (edge_id % 64);
                    if !visited[src_idx] {
                        visited[src_idx] = true;
                        pending.push_back(src_idx);
                    }
                }
            }
            return Some(edge_mask);
        }
        let mut conditions: Vec<Option<Conditions>> = vec![None; position_count];
        conditions[query_index] = Some(Conditions::new());
        let mut in_queue = vec![false; position_count];
        in_queue[query_index] = true;
        let mut pending = VecDeque::from([query_index]);
        while let Some(dst_idx) = pending.pop_front() {
            in_queue[dst_idx] = false;
            let destination = incoming.positions[dst_idx];
            let destination_cond = conditions[dst_idx].as_ref()?.clone();
            for &(src_idx, ordinal, edge_id) in incoming.incoming_for(dst_idx) {
                let position = incoming.positions[src_idx];
                let Some(arrival) =
                    self.before_edge(position, ordinal, destination, &destination_cond)
                else {
                    continue;
                };
                edge_mask[edge_id / 64] |= 1u64 << (edge_id % 64);
                if merge_arrival(&mut conditions[src_idx], arrival) && !in_queue[src_idx] {
                    in_queue[src_idx] = true;
                    pending.push_back(src_idx);
                }
            }
        }
        Some(edge_mask)
    }

    fn before_edge(
        &self,
        position: DescriptorPosition,
        ordinal: usize,
        destination: DescriptorPosition,
        after: &Conditions,
    ) -> Option<Conditions> {
        let mut before = if after.is_empty() {
            Conditions::new()
        } else {
            let mut cloned = after.clone();
            if destination.1 == 0 {
                if let Some(parameters) = self.parameters.get(&destination.0) {
                    cloned.retain(|value, _| !parameters.contains(value));
                }
                if let Some(bindings) = self.bindings.get(&(position, ordinal)) {
                    for (parameter, actual) in bindings {
                        if let Some(&polarity) = after.get(parameter) {
                            require(&mut cloned, actual, polarity)?;
                        }
                    }
                }
            }
            cloned
        };
        if let Some(Some(Proposition::Equal(left, right))) = self
            .predicates
            .get(&position)
            .and_then(|edges| edges.get(ordinal))
        {
            match (left, right) {
                (ScalarTerm::Boolean(polarity), term) | (term, ScalarTerm::Boolean(polarity)) => {
                    require(&mut before, term, *polarity)?
                }
                (
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. },
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. },
                ) => {}
            }
        }
        if !before.is_empty()
            && let Some(definitions) = self.definitions.get(&position)
        {
            before.retain(|value, _| !definitions.contains(value));
        }
        Some(before)
    }
}

// Records that `term` must evaluate to `polarity`, peeling up to 64 nested
// negations and returning `None` on contradiction; non-boolean terms are
// treated conservatively as satisfiable.
fn require(conditions: &mut Conditions, mut term: &ScalarTerm, mut polarity: bool) -> Option<()> {
    for _ in 0..64 {
        match term {
            ScalarTerm::Boolean(value) => return (*value == polarity).then_some(()),
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            } => {
                return match conditions.insert(*id, polarity) {
                    Some(previous) if previous != polarity => None,
                    _ => Some(()),
                };
            }
            ScalarTerm::BooleanNot { operand } => {
                term = operand;
                polarity = !polarity;
            }
            _ => return Some(()),
        }
    }
    Some(())
}

#[cfg(test)]
#[path = "tests/reachability.rs"]
mod tests;

#[cfg(test)]
mod flat_tests {
    use super::*;
    use crate::descriptors::descriptor_lifetimes::DescriptorFlowEdge;
    use semantic_vocabulary::BlockId;

    fn pos(block: u64, ord: u32) -> DescriptorPosition {
        (BlockId::new(block).expect("nonzero block id"), ord)
    }

    #[test]
    fn merge_sorted_unique_handles_fast_paths_and_interleaved_overlaps() {
        let mut dst: Vec<u32> = Vec::new();
        merge_sorted_unique(&mut dst, vec![2, 5]);
        assert_eq!(dst, vec![2, 5]);

        // Disjoint strictly-greater append fast path.
        merge_sorted_unique(&mut dst, vec![8, 12]);
        assert_eq!(dst, vec![2, 5, 8, 12]);

        // Interleaved merge with duplicates.
        merge_sorted_unique(&mut dst, vec![1, 5, 7, 12, 15]);
        assert_eq!(dst, vec![1, 2, 5, 7, 8, 12, 15]);

        // Empty right is a no-op.
        merge_sorted_unique(&mut dst, Vec::new());
        assert_eq!(dst, vec![1, 2, 5, 7, 8, 12, 15]);
    }

    #[test]
    fn incoming_flow_csr_indexes_all_predecessors_and_rejects_missing_target() {
        let p0 = pos(1, 0);
        let p1 = pos(2, 0);
        let p2 = pos(3, 0);
        let edge_to = |target| DescriptorFlowEdge {
            edge: None,
            target,
            parameters: Vec::new(),
            bindings: Vec::new(),
            definitions: Vec::new(),
            effects: Vec::new(),
            borrowed_header_ends: std::sync::Arc::from([]),
        };
        let mut flow = FlatIdMap::new();
        flow.insert(
            p0,
            DescriptorFlowStep {
                successors: vec![edge_to(p1), edge_to(p2)],
                ..DescriptorFlowStep::default()
            },
        );
        flow.insert(
            p1,
            DescriptorFlowStep {
                successors: vec![edge_to(p2)],
                ..DescriptorFlowStep::default()
            },
        );
        flow.insert(p2, DescriptorFlowStep::default());

        let incoming = incoming_flow(&flow).expect("complete incoming flow");
        assert_eq!(incoming.len(), 3);
        assert_eq!(incoming.incoming_for(0), &[]);
        assert_eq!(incoming.incoming_for(1), &[(0, 0, 0)]);
        assert_eq!(incoming.incoming_for(2), &[(0, 1, 1), (1, 0, 2)]);
        assert_eq!(incoming.edge_count(), 3);
        assert!(incoming.is_entry_reachable(p0, 0));
        assert!(incoming.is_entry_reachable(p0, 1));
        assert!(incoming.is_entry_reachable(p0, 2));
        assert!(!incoming.is_entry_reachable(p1, 0));
        assert!(incoming.is_entry_reachable(p1, 2));

        // Missing edge target returns None.
        let mut broken = FlatIdMap::new();
        broken.insert(
            p0,
            DescriptorFlowStep {
                successors: vec![edge_to(pos(9, 0))],
                ..DescriptorFlowStep::default()
            },
        );
        assert!(incoming_flow(&broken).is_none());
    }
}
