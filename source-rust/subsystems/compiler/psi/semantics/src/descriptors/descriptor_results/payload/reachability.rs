use super::*;
use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};
use std::collections::{HashMap, HashSet, VecDeque};

type Conditions = FlatIdMap<ValueId, bool>;
type PositionSet = HashSet<DescriptorPosition, arena::BuildIndexHasher>;
type EdgeSet = HashSet<(DescriptorPosition, usize), arena::BuildIndexHasher>;
type PositionMap<T> = HashMap<DescriptorPosition, T, arena::BuildIndexHasher>;

pub(crate) struct Reachability {
    positions: PositionSet,
    edges: EdgeSet,
}

impl Reachability {
    #[cfg(test)]
    pub(crate) fn extension_frontier(
        &self,
        previous: &Self,
        flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    ) -> Option<VecDeque<DescriptorPosition>> {
        if !previous.positions.is_subset(&self.positions) || !previous.edges.is_subset(&self.edges)
        {
            return None;
        }
        for &(position, ordinal) in &self.edges {
            let edge = flow.get(&position)?.successors.get(ordinal)?;
            if previous.contains(edge.target) && !previous.includes_edge(position, ordinal) {
                return None;
            }
        }
        let mut frontier: Vec<DescriptorPosition> = previous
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
        frontier.sort_unstable();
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
        let mut frontier: Vec<DescriptorPosition> = previous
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
        frontier.sort_unstable();
        Some(VecDeque::from(frontier))
    }

    pub(crate) fn merge(&mut self, previous: Self) {
        self.positions.extend(previous.positions);
        self.edges.extend(previous.edges);
    }

    pub(crate) fn contains(&self, position: DescriptorPosition) -> bool {
        self.positions.contains(&position)
    }

    pub(crate) fn includes_edge(&self, position: DescriptorPosition, ordinal: usize) -> bool {
        self.edges.contains(&(position, ordinal))
    }
}

pub(crate) type IncomingFlow = PositionMap<Vec<(DescriptorPosition, usize)>>;

pub(crate) fn incoming_flow(
    flow: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
) -> Option<IncomingFlow> {
    let mut incoming: IncomingFlow =
        PositionMap::with_capacity_and_hasher(flow.len(), arena::BuildIndexHasher);
    for (&position, step) in flow {
        for (ordinal, edge) in step.successors.iter().enumerate() {
            flow.get(&edge.target)?;
            incoming
                .entry(edge.target)
                .or_default()
                .push((position, ordinal));
        }
    }
    Some(incoming)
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
    known_reaches_entry: &mut PositionSet,
) -> Option<bool> {
    QueryFlow {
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
        flow: &machine.flow,
        predicates: &machine.payload_edge_predicates,
        bindings: &machine.payload_scalar_bindings,
        parameters: &machine.payload_scalar_parameters,
        definitions: &machine.payload_scalar_definitions,
    }
    .predecessors_with_incoming(incoming, query)
}

struct QueryFlow<'flow> {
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
        known_reaches_entry: &mut PositionSet,
    ) -> Option<bool> {
        self.flow.get(&query)?;
        if query == entry || known_reaches_entry.contains(&query) {
            return Some(true);
        }
        if self.predicates.is_empty() {
            let mut visited = PositionSet::default();
            visited.insert(query);
            let mut pending = VecDeque::from([query]);
            let mut remaining = 65_536usize;
            while let Some(destination) = pending.pop_front() {
                remaining = remaining.checked_sub(1)?;
                for &(position, _) in incoming.get(&destination).into_iter().flatten() {
                    if position == entry || known_reaches_entry.contains(&position) {
                        known_reaches_entry.insert(query);
                        return Some(true);
                    }
                    if visited.insert(position) {
                        pending.push_back(position);
                    }
                }
            }
            return Some(false);
        }
        let mut conditions = PositionMap::default();
        conditions.insert(query, Conditions::new());
        let mut in_queue = PositionSet::default();
        in_queue.insert(query);
        let mut pending = VecDeque::from([query]);
        let mut remaining = 65_536usize;
        while let Some(destination) = pending.pop_front() {
            in_queue.remove(&destination);
            remaining = remaining.checked_sub(1)?;
            for &(position, ordinal) in incoming.get(&destination).into_iter().flatten() {
                let Some(arrival) = self.before_edge(
                    position,
                    ordinal,
                    destination,
                    conditions.get(&destination)?,
                ) else {
                    continue;
                };
                if position == entry
                    || (arrival.is_empty() && known_reaches_entry.contains(&position))
                {
                    known_reaches_entry.insert(query);
                    return Some(true);
                }
                let changed = if let Some(previous) = conditions.get_mut(&position) {
                    let count = previous.len();
                    previous.retain(|value, polarity| arrival.get(value) == Some(polarity));
                    previous.len() != count
                } else {
                    conditions.insert(position, arrival);
                    true
                };
                if changed && in_queue.insert(position) {
                    pending.push_back(position);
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
        self.flow.get(&query)?;
        if self.predicates.is_empty() {
            let mut positions = PositionSet::default();
            positions.insert(query);
            let mut edges = EdgeSet::default();
            let mut pending = VecDeque::from([query]);
            let mut remaining = 65_536usize;
            while let Some(destination) = pending.pop_front() {
                remaining = remaining.checked_sub(1)?;
                for &(position, ordinal) in incoming.get(&destination).into_iter().flatten() {
                    edges.insert((position, ordinal));
                    if positions.insert(position) {
                        pending.push_back(position);
                    }
                }
            }
            return Some(Reachability { positions, edges });
        }
        let mut conditions = PositionMap::default();
        conditions.insert(query, Conditions::new());
        let mut edges = EdgeSet::default();
        let mut in_queue = PositionSet::default();
        in_queue.insert(query);
        let mut pending = VecDeque::from([query]);
        let mut remaining = 65_536usize;
        while let Some(destination) = pending.pop_front() {
            in_queue.remove(&destination);
            remaining = remaining.checked_sub(1)?;
            for &(position, ordinal) in incoming.get(&destination).into_iter().flatten() {
                let Some(arrival) = self.before_edge(
                    position,
                    ordinal,
                    destination,
                    conditions.get(&destination)?,
                ) else {
                    continue;
                };
                edges.insert((position, ordinal));
                let changed = if let Some(previous) = conditions.get_mut(&position) {
                    let count = previous.len();
                    previous.retain(|value, polarity| arrival.get(value) == Some(polarity));
                    previous.len() != count
                } else {
                    conditions.insert(position, arrival);
                    true
                };
                if changed && in_queue.insert(position) {
                    pending.push_back(position);
                }
            }
        }
        Some(Reachability {
            positions: conditions.into_keys().collect(),
            edges,
        })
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
