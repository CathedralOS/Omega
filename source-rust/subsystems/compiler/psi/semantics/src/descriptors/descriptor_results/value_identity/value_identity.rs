// We prove whether an actual `StructuralArgument` at an invocation site still
// holds the exact unchanged value introduced by a `ValueIdentitySeed` (either a
// structural parameter at machine entry or an earlier operation's structural
// result). On construction we index every operation's `DescriptorPosition` into
// a dense `IdTable` (and terminal invocations into `HashIndexMap`), then lazily
// cache per-observation predecessor cuts (`cuts`), adapted acyclic identity
// flows (`flows`), normalized actual homes (`actuals`), propagated value
// locations (`values`), and final verdicts (`results`) so repeated queries at
// the same observation reuse the adapted flow.
//
// Value identity tracks only pure moves, leaf copies, and stores across acyclic
// predecessor cuts (`flow.rs`). Transformations, ordinary call returns, cyclic
// flows, and ordered cleanup actions (which share one terminator coordinate with
// no per-action prefix state) supply no identity and fail closed.

use super::*;
use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowSource, descriptor_location, descriptor_location_type, value_locations,
};
use arena::IdTable;
use semantic_vocabulary::{InvocationSite, OperationId};
use std::hash::{BuildHasher, Hash};

pub(crate) mod flow;
use flow::{location_type, require_acyclic_relevant};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValueIdentitySeed {
    Parameter(usize),    // Structural parameter at `machine.entry`, alive on entry.
    Result(OperationId), // Structural result of an earlier operation, alive only after that op completes.
}

type QueryResult<T> = Result<T, &'static str>;
type IdentityFlow = FlatIdMap<DescriptorPosition, DescriptorFlowStep>;

pub(crate) struct HashIndexMap<K, V> {
    slots: Vec<Option<(K, V)>>, // Power-of-two open-addressed table grown at >= 70% load (`(len + 1) * 10 >= slots.len() * 7`).
    len: usize,                 // Number of occupied entries in `slots`.
}

impl<K: Eq + Hash, V> HashIndexMap<K, V> {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn with_capacity(cap: usize) -> Self {
        if cap == 0 {
            return Self::new();
        }
        let slots_len = ((cap * 10) / 7 + 1).next_power_of_two().max(8);
        let mut slots = Vec::with_capacity(slots_len);
        slots.resize_with(slots_len, || None);
        Self { slots, len: 0 }
    }

    fn hash_key(key: &K) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(key) & mask;
        while let Some((existing, value)) = &self.slots[slot_index] {
            if existing == key {
                return Some(value);
            }
            slot_index = (slot_index + 1) & mask;
        }
        None
    }

    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(&key) & mask;
        while let Some((existing, existing_value)) = &mut self.slots[slot_index] {
            if existing == &key {
                return Some(std::mem::replace(existing_value, value));
            }
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((key, value));
        self.len += 1;
        None
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(8);
        let mut next: Vec<Option<(K, V)>> = Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = Self::hash_key(&entry.0) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
        }
        self.slots = next;
    }
}

pub struct ValueIdentityAnalysis<'a> {
    // Immutable machine inputs and upfront position indexes.
    module: &'a TerminalModule,
    body: &'a TerminalMachine,
    machine: &'a DescriptorMachine,
    operations: HashIndexMap<DescriptorPosition, &'a Operation>,
    positions: IdTable<OperationId, Option<DescriptorPosition>>, // Dense lookup over the `[first, last]` OperationId span.
    terminal_positions: HashIndexMap<InvocationSite, DescriptorPosition>, // `InvokeNoNormal` / `ExternalCompletion` terminator sites.
    incoming: QueryResult<payload_reachability::IncomingFlow>,
    // Lazy per-observation caches populated on demand by `query`.
    analysis: DescriptorAnalysis<'a>,
    cuts: HashIndexMap<DescriptorPosition, QueryResult<payload_reachability::Reachability>>,
    flows: HashIndexMap<DescriptorPosition, QueryResult<IdentityFlow>>,
    actuals:
        HashIndexMap<(DescriptorPosition, StructuralArgument), QueryResult<DescriptorLocation>>,
    values: HashIndexMap<(ValueIdentitySeed, DescriptorPosition), Vec<DescriptorLocation>>, // Sorted locations for binary search.
    results: HashIndexMap<(ValueIdentitySeed, InvocationSite, StructuralArgument), QueryResult<()>>,
}

impl<'a> ValueIdentityAnalysis<'a> {
    pub fn new(
        module: &'a TerminalModule,
        reference_graph: &'a [DescriptorMachine],
        identity: MachineId,
    ) -> QueryResult<Self> {
        let body = exactly_one(module.machines.iter(), |body| body.id == identity)
            .ok_or("value identity machine is absent or ambiguous")?;
        let machine = exactly_one(reference_graph.iter(), |body| body.id == identity)
            .ok_or("value identity reference graph is absent or ambiguous")?;
        let op_count: usize = body.blocks.iter().map(|block| block.operations.len()).sum();
        let mut operations = HashIndexMap::with_capacity(op_count);
        let mut position_rows = Vec::with_capacity(op_count);
        let mut terminal_positions = HashIndexMap::new();
        for block in &body.blocks {
            for (index, operation) in block.operations.iter().enumerate() {
                let position = (
                    block.id,
                    u32::try_from(index).map_err(|_| "operation index overflow")?,
                );
                if operations.insert(position, operation).is_some() {
                    return Err("value identity operation is ambiguous");
                }
                position_rows.push((operation.id, position));
            }
            let site = match block.terminator {
                Terminator::InvokeNoNormal { edge, .. } => {
                    Some(InvocationSite::InvokeNoNormal(edge))
                }
                Terminator::ExternalCompletion { edge, .. } => {
                    Some(InvocationSite::ExternalCompletion(edge))
                }
                _ => None,
            };
            if let Some(site) = site {
                let position = (
                    block.id,
                    u32::try_from(block.operations.len())
                        .map_err(|_| "operation index overflow")?,
                );
                if terminal_positions.insert(site, position).is_some() {
                    return Err("value identity terminal invocation is ambiguous");
                }
            }
        }
        position_rows.sort_unstable_by_key(|(identity, _)| *identity);
        if position_rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("value identity operation is ambiguous");
        }
        let positions = if let Some((first, last)) = position_rows.first().zip(position_rows.last())
        {
            let first = first.0.get();
            let length = last
                .0
                .get()
                .checked_sub(first)
                .and_then(|distance| distance.checked_add(1))
                .and_then(|length| usize::try_from(length).ok())
                .ok_or("value identity operation span cannot be indexed")?;
            let mut slots = Vec::new();
            slots
                .try_reserve_exact(length)
                .map_err(|_| "value identity operation span cannot be allocated")?;
            slots.resize(length, None);
            for (operation, position) in position_rows {
                let offset = usize::try_from(operation.get() - first)
                    .map_err(|_| "value identity operation cannot be indexed")?;
                slots[offset] = Some(position);
            }
            IdTable::from_rows(slots.into_iter().enumerate().map(|(offset, position)| {
                let identity = OperationId::new(first + offset as u64)
                    .expect("validated nonzero operation interval");
                (identity, position)
            }))
            .map_err(|_| "value identity operation interval is inconsistent")?
        } else {
            IdTable::default()
        };
        Ok(Self {
            module,
            body,
            machine,
            operations,
            positions,
            terminal_positions,
            incoming: payload_reachability::incoming_flow(&machine.flow)
                .ok_or("value identity has incomplete incoming control flow"),
            analysis: DescriptorAnalysis::with_reference_slots(
                &module.types.structural_types,
                reference_graph,
            ),
            cuts: HashIndexMap::new(),
            flows: HashIndexMap::new(),
            actuals: HashIndexMap::new(),
            values: HashIndexMap::new(),
            results: HashIndexMap::new(),
        })
    }

    pub fn require(
        &mut self,
        seed: ValueIdentitySeed,
        observation: OperationId,
        actual: &StructuralArgument,
    ) -> QueryResult<()> {
        self.require_at_invocation(seed, InvocationSite::Operation(observation), actual)
    }

    pub fn require_at_invocation(
        &mut self,
        seed: ValueIdentitySeed,
        observation: InvocationSite,
        actual: &StructuralArgument,
    ) -> QueryResult<()> {
        let key = (seed, observation, actual.clone());
        if let Some(result) = self.results.get(&key) {
            return *result;
        }
        let result = self.query(seed, observation, actual);
        self.results.insert(key, result);
        result
    }

    fn operation_position(&self, operation: OperationId) -> Option<DescriptorPosition> {
        self.positions.get(operation).copied().flatten()
    }

    fn observation_position(&self, site: InvocationSite) -> Option<DescriptorPosition> {
        match site {
            InvocationSite::Operation(operation) => self.operation_position(operation),
            InvocationSite::ExternalCompletion(_) | InvocationSite::InvokeNoNormal(_) => {
                self.terminal_positions.get(&site).copied()
            }
            InvocationSite::Cleanup { .. } => None,
        }
    }

    fn query(
        &mut self,
        seed: ValueIdentitySeed,
        invocation: InvocationSite,
        actual: &StructuralArgument,
    ) -> QueryResult<()> {
        // Several cleanup actions share one terminator coordinate.
        // This identity walk has no action-prefix state, so the
        // pre-terminator value cannot prove an unchanged-value claim.
        if matches!(invocation, InvocationSite::Cleanup { .. }) {
            return Err("unchanged-value proof at an ordered cleanup action is not served");
        }
        let observation = self
            .observation_position(invocation)
            .ok_or("value identity observation is absent")?;
        let (establishment, value, at_entry) = match seed {
            ValueIdentitySeed::Parameter(index) => {
                let formal = self
                    .body
                    .structural_parameters
                    .get(index)
                    .ok_or("value identity structural formal is absent")?;
                (
                    self.machine.entry,
                    DescriptorLocation::whole(formal.place),
                    true,
                )
            }
            ValueIdentitySeed::Result(operation) => {
                let position = self
                    .operation_position(operation)
                    .ok_or("value identity result producer is absent")?;
                let result = self
                    .operations
                    .get(&position)
                    .expect("indexed operation")
                    .result
                    .as_structural()
                    .ok_or("value identity seed has no structural result")?;
                if position == observation {
                    return Err("value identity result has not completed before its observation");
                }
                (position, DescriptorLocation::whole(result.place), false)
            }
        };
        self.prepare_cut(observation);
        let relevant = self
            .cuts
            .get(&observation)
            .expect("prepared cut")
            .as_ref()
            .map_err(|reason| *reason)?;
        if !relevant.contains(establishment) || !relevant.contains(self.machine.entry) {
            return Err("value identity seed does not precede this observation");
        }
        let actual_key = (observation, actual.clone());
        if !self.actuals.contains_key(&actual_key) {
            let observed = self.normalize_actual(observation, actual);
            self.actuals.insert(actual_key.clone(), observed);
        }
        let observed = self
            .actuals
            .get(&actual_key)
            .expect("cached actual")
            .as_ref()
            .map_err(|reason| *reason)?;
        if location_type(self.module, self.machine, &value)?
            != location_type(self.module, self.machine, observed)?
        {
            return Err("value identity seed and actual have different retained types");
        }
        if !self.flows.contains_key(&observation) {
            let adapted = flow::adapt(
                self.module,
                self.machine,
                &self.operations,
                &mut self.analysis,
                self.cuts
                    .get(&observation)
                    .expect("prepared cut")
                    .as_ref()
                    .map_err(|reason| *reason)?,
                observation,
            );
            self.flows.insert(observation, adapted);
        }
        let flow = self
            .flows
            .get(&observation)
            .expect("cached adapted flow")
            .as_ref()
            .map_err(|reason| *reason)?;
        let value_key = (seed, observation);
        if !self.values.contains_key(&value_key) {
            let locs = value_locations(flow, establishment, &value, at_entry)
                .remove(&observation)
                .map(|locations| locations.into_iter().collect())
                .unwrap_or_default();
            self.values.insert(value_key, locs);
        }
        let known = self.values.get(&value_key).expect("cached value locations");
        if known.binary_search(observed).is_err() {
            return Err(
                "actual value is not the specified unchanged value; transformations and ordinary call returns supply no identity",
            );
        }
        Ok(())
    }

    fn normalize_actual(
        &mut self,
        observation: DescriptorPosition,
        actual: &StructuralArgument,
    ) -> QueryResult<DescriptorLocation> {
        let observed = descriptor_location(
            &self.module.types.structural_types,
            actual.place,
            *self
                .machine
                .place_types
                .get(&actual.place)
                .ok_or("value identity actual type is absent")?,
            &actual.path,
            None,
        )
        .ok_or("value identity actual has an unresolved projection")?;
        self.analysis
            .location(self.machine.id, observation, &observed)
            .ok_or("value identity actual has ambiguous or unavailable backing")
    }

    fn prepare_cut(&mut self, observation: DescriptorPosition) {
        if self.cuts.contains_key(&observation) {
            return;
        }
        let cut = (|| {
            let incoming = self.incoming.as_ref().map_err(|reason| *reason)?;
            let relevant = payload_reachability::predecessors_with_incoming(
                self.machine,
                incoming,
                observation,
            )
            .ok_or("value identity has incomplete incoming control flow")?;
            require_acyclic_relevant(&self.machine.flow, &relevant, self.machine.entry)?;
            Ok(relevant)
        })();
        self.cuts.insert(observation, cut);
    }
}
