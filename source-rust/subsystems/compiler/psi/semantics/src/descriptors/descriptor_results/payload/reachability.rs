use super::*;
use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};
use std::collections::VecDeque;

type Conditions = FlatIdMap<ValueId, bool>;

pub(crate) struct Reachability {
    positions: Vec<DescriptorPosition>,
    edges: Vec<(DescriptorPosition, usize)>,
}

impl Reachability {
    #[cfg(test)]
    pub(crate) fn extension_frontier(
        &self,
        previous: &Self,
        flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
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
            let edge = flow.get(&position)?.successors.get(ordinal)?;
            if previous.contains(edge.target) && !previous.includes_edge(position, ordinal) {
                return None;
            }
        }
        let frontier: Vec<DescriptorPosition> = previous
            .positions
            .iter()
            .copied()
            .filter(|position| {
                flow.get(position).is_some_and(|step| {
                    step.successors.iter().enumerate().any(|(ordinal, edge)| {
                        self.includes_edge(*position, ordinal) && !previous.contains(edge.target)
                    })
                })
            })
            .collect();
        Some(VecDeque::from(frontier))
    }

    pub(crate) fn compatible_frontier(
        &self,
        previous: &Self,
        flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    ) -> Option<VecDeque<DescriptorPosition>> {
        for &(position, ordinal) in &self.edges {
            let edge = flow.get(&position)?.successors.get(ordinal)?;
            if previous.contains(edge.target) && !previous.includes_edge(position, ordinal) {
                return None;
            }
        }
        for &(position, ordinal) in &previous.edges {
            let edge = flow.get(&position)?.successors.get(ordinal)?;
            if self.contains(edge.target) && !self.includes_edge(position, ordinal) {
                return None;
            }
        }
        let frontier: Vec<DescriptorPosition> = previous
            .positions
            .iter()
            .copied()
            .filter(|position| {
                self.contains(*position)
                    && flow.get(position).is_some_and(|step| {
                        step.successors.iter().enumerate().any(|(ordinal, edge)| {
                            self.includes_edge(*position, ordinal)
                                && !previous.contains(edge.target)
                        })
                    })
            })
            .collect();
        Some(VecDeque::from(frontier))
    }

    pub(crate) fn merge(&mut self, previous: Self) {
        if !previous.positions.is_empty() {
            self.positions.extend(previous.positions);
            self.positions.sort_unstable();
            self.positions.dedup();
        }
        if !previous.edges.is_empty() {
            self.edges.extend(previous.edges);
            self.edges.sort_unstable();
            self.edges.dedup();
        }
    }

    pub(crate) fn contains(&self, position: DescriptorPosition) -> bool {
        self.positions.binary_search(&position).is_ok()
    }

    pub(crate) fn includes_edge(&self, position: DescriptorPosition, ordinal: usize) -> bool {
        self.edges.binary_search(&(position, ordinal)).is_ok()
    }
}

pub(crate) struct IncomingFlow {
    positions: Vec<DescriptorPosition>,
    incoming: Vec<Vec<(usize, usize)>>,
}

impl IncomingFlow {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.positions.len()
    }

    #[inline]
    fn index(&self, position: DescriptorPosition) -> Option<usize> {
        self.positions.binary_search(&position).ok()
    }
}

pub(crate) fn incoming_flow(
    flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
) -> Option<IncomingFlow> {
    let positions: Vec<DescriptorPosition> = flow.keys().copied().collect();
    let mut incoming: Vec<Vec<(usize, usize)>> = vec![Vec::new(); positions.len()];
    for (src_idx, step) in flow.values().enumerate() {
        for (ordinal, edge) in step.successors.iter().enumerate() {
            let dst_idx = positions.binary_search(&edge.target).ok()?;
            incoming[dst_idx].push((src_idx, ordinal));
        }
    }
    Some(IncomingFlow {
        positions,
        incoming,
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

struct QueryFlow<'flow> {
    #[cfg(test)]
    flow: &'flow BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predicates: &'flow BTreeMap<DescriptorPosition, Vec<Option<Proposition>>>,
    bindings: &'flow BTreeMap<DescriptorPosition, Vec<Vec<(ValueId, ScalarTerm)>>>,
    parameters: &'flow FlatIdMap<semantic_vocabulary::BlockId, Vec<ValueId>>,
    definitions: &'flow BTreeMap<DescriptorPosition, Vec<ValueId>>,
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
        let n = incoming.positions.len();
        if known_reaches_entry.len() != n {
            return None;
        }
        let query_idx = incoming.index(query)?;
        if query == entry || known_reaches_entry[query_idx] {
            return Some(true);
        }
        if self.predicates.is_empty() {
            let mut visited = vec![false; n];
            visited[query_idx] = true;
            let mut pending = VecDeque::from([query_idx]);
            let mut remaining = 65_536usize;
            while let Some(dst_idx) = pending.pop_front() {
                remaining = remaining.checked_sub(1)?;
                for &(src_idx, _) in &incoming.incoming[dst_idx] {
                    let position = incoming.positions[src_idx];
                    if position == entry || known_reaches_entry[src_idx] {
                        known_reaches_entry[query_idx] = true;
                        return Some(true);
                    }
                    if !visited[src_idx] {
                        visited[src_idx] = true;
                        pending.push_back(src_idx);
                    }
                }
            }
            return Some(false);
        }
        let mut conditions: Vec<Option<Conditions>> = vec![None; n];
        conditions[query_idx] = Some(Conditions::new());
        let mut in_queue = vec![false; n];
        in_queue[query_idx] = true;
        let mut pending = VecDeque::from([query_idx]);
        let mut remaining = 65_536usize;
        while let Some(dst_idx) = pending.pop_front() {
            in_queue[dst_idx] = false;
            remaining = remaining.checked_sub(1)?;
            let destination = incoming.positions[dst_idx];
            let dst_cond = conditions[dst_idx].as_ref()?.clone();
            for &(src_idx, ordinal) in &incoming.incoming[dst_idx] {
                let position = incoming.positions[src_idx];
                let Some(arrival) = self.before_edge(position, ordinal, destination, &dst_cond)
                else {
                    continue;
                };
                if position == entry || (arrival.is_empty() && known_reaches_entry[src_idx]) {
                    known_reaches_entry[query_idx] = true;
                    return Some(true);
                }
                let changed = if let Some(previous) = conditions[src_idx].as_mut() {
                    let count = previous.len();
                    previous.retain(|value, polarity| arrival.get(value) == Some(polarity));
                    previous.len() != count
                } else {
                    conditions[src_idx] = Some(arrival);
                    true
                };
                if changed && !in_queue[src_idx] {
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
        let query_idx = incoming.index(query)?;
        let n = incoming.positions.len();
        if self.predicates.is_empty() {
            let mut visited = vec![false; n];
            visited[query_idx] = true;
            let mut edges = Vec::new();
            let mut pending = VecDeque::from([query_idx]);
            let mut remaining = 65_536usize;
            while let Some(dst_idx) = pending.pop_front() {
                remaining = remaining.checked_sub(1)?;
                for &(src_idx, ordinal) in &incoming.incoming[dst_idx] {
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
            edges.sort_unstable();
            edges.dedup();
            return Some(Reachability { positions, edges });
        }
        let mut conditions: Vec<Option<Conditions>> = vec![None; n];
        conditions[query_idx] = Some(Conditions::new());
        let mut edges = Vec::new();
        let mut in_queue = vec![false; n];
        in_queue[query_idx] = true;
        let mut pending = VecDeque::from([query_idx]);
        let mut remaining = 65_536usize;
        while let Some(dst_idx) = pending.pop_front() {
            in_queue[dst_idx] = false;
            remaining = remaining.checked_sub(1)?;
            let destination = incoming.positions[dst_idx];
            let dst_cond = conditions[dst_idx].as_ref()?.clone();
            for &(src_idx, ordinal) in &incoming.incoming[dst_idx] {
                let position = incoming.positions[src_idx];
                let Some(arrival) = self.before_edge(position, ordinal, destination, &dst_cond)
                else {
                    continue;
                };
                edges.push((position, ordinal));
                let changed = if let Some(previous) = conditions[src_idx].as_mut() {
                    let count = previous.len();
                    previous.retain(|value, polarity| arrival.get(value) == Some(polarity));
                    previous.len() != count
                } else {
                    conditions[src_idx] = Some(arrival);
                    true
                };
                if changed && !in_queue[src_idx] {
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
        edges.sort_unstable();
        edges.dedup();
        Some(Reachability { positions, edges })
    }

    fn before_edge(
        &self,
        position: DescriptorPosition,
        ordinal: usize,
        destination: DescriptorPosition,
        after: &Conditions,
    ) -> Option<Conditions> {
        let mut before = after.clone();
        if destination.1 == 0 {
            if let Some(parameters) = self.parameters.get(&destination.0) {
                before.retain(|value, _| !parameters.contains(value));
            }
            if let Some(bindings) = self
                .bindings
                .get(&position)
                .and_then(|edges| edges.get(ordinal))
            {
                for (parameter, actual) in bindings {
                    if let Some(&polarity) = after.get(parameter) {
                        require(&mut before, actual, polarity)?;
                    }
                }
            }
        }
        if let Some(Some(Proposition::Equal(left, right))) = self
            .predicates
            .get(&position)
            .and_then(|edges| edges.get(ordinal))
        {
            match (left, right) {
                (ScalarTerm::Boolean(polarity), term) | (term, ScalarTerm::Boolean(polarity)) => {
                    require(&mut before, term, *polarity)?
                }
                _ => {}
            }
        }
        if let Some(definitions) = self.definitions.get(&position) {
            before.retain(|value, _| !definitions.contains(value));
        }
        Some(before)
    }
}

fn require(conditions: &mut Conditions, mut term: &ScalarTerm, mut polarity: bool) -> Option<()> {
    for _ in 0..64 {
        match term {
            ScalarTerm::Boolean(value) => return (*value == polarity).then_some(()),
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Boolean,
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
