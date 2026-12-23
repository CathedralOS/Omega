// Reachable-invocation fixed-point solver that binds formal callable inputs
// across actual call sites reached from authoritative entry roots
// (`callable_values` submodule).

use std::collections::VecDeque;
use std::hash::{BuildHasher, Hash};

use arena::BuildIndexHasher;

use super::*;

struct FlatQueryMap<K, V> {
    slots: Vec<Option<(K, V)>>, // Power-of-two open-addressed table; rehashed at 70% load.
    occupied_slots: Vec<u32>, // Tracks filled slot indices so `clear()` is O(len) instead of O(capacity).
    len: usize,
}

impl<K: Eq + Hash, V> FlatQueryMap<K, V> {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            occupied_slots: Vec::new(),
            len: 0,
        }
    }

    fn clear(&mut self) {
        for slot_index in self.occupied_slots.drain(..) {
            self.slots[slot_index as usize] = None;
        }
        self.len = 0;
    }

    fn hash_key(key: &K) -> usize {
        BuildIndexHasher.hash_one(key) as usize
    }

    fn get(&self, key: &K) -> Option<&V> {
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

    fn insert(&mut self, key: K, value: V) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(&key) & mask;
        while let Some((existing, existing_value)) = &mut self.slots[slot_index] {
            if existing == &key {
                *existing_value = value;
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((key, value));
        self.occupied_slots
            .push(u32::try_from(slot_index).expect("FlatQueryMap slot index fits in u32"));
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut next: Vec<Option<(K, V)>> = Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        self.occupied_slots.clear();
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = Self::hash_key(&entry.0) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
            self.occupied_slots
                .push(u32::try_from(slot_index).expect("FlatQueryMap slot index fits in u32"));
        }
        self.slots = next;
    }
}

/// Admitted callback/interrupt entries bound to their exact registrar occurrence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableInvocationRoot {
    pub caller: MachineId,
    pub operation: OperationId,
    pub entries: Vec<MachineId>,
}

pub type CallableInvocationRoots = Vec<CallableInvocationRoot>;

impl CallableValueProgram<'_> {
    /// A missing summary row is allowed only for an authenticated source
    /// occurrence whose control-flow position cannot be reached from entry.
    pub fn checked_operation<'summary>(
        &self,
        summary: &'summary ReachableCallableInvocations,
        caller: MachineId,
        operation: OperationId,
    ) -> CallableValueResult<Option<&'summary ReachableCallableInvocation>> {
        self.view().checked_operation(summary, caller, operation)
    }
}

impl CallableValueView<'_> {
    /// `CallableValueProgram::checked_operation` with this view's bindings.
    pub fn checked_operation<'summary>(
        &self,
        summary: &'summary ReachableCallableInvocations,
        caller: MachineId,
        operation: OperationId,
    ) -> CallableValueResult<Option<&'summary ReachableCallableInvocation>> {
        let site = CallableInvocationSite::Invocation(InvocationSite::Operation(operation));
        let source = self.bound(self.body(caller)?.invocation(site)?)?;
        self.validate_occurrence(caller, &source)?;
        if summary.reached_machines.binary_search(&caller).is_err() {
            return Err("callable summary has no established caller entry");
        }
        if let Some(reached) = summary.site(caller, site) {
            if reached.invocation != *source {
                return Err("callable summary changed its exact source occurrence");
            }
            return Ok(Some(reached));
        }
        let flow = self.flow(caller)?;
        let reach = crate::descriptors::descriptor_results::payload_reachability::predecessors(
            flow,
            source.position,
        )
        .ok_or("callable source occurrence has unresolved control flow")?;
        if reach.contains(flow.entry) {
            return Err("callable summary lost a reached source occurrence");
        }
        Ok(None)
    }
}

const NO_INCOMING_EDGE: u32 = u32::MAX;
const FORMAL_INPUT_INLINE_LIMIT: usize = 16;

fn hash_formal_input(input: &CallableFormalInput) -> u64 {
    use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
    let mut hasher = arena::BuildIndexHasher.build_hasher();
    input.machine.hash(&mut hasher);
    input.contract.hash(&mut hasher);
    match &input.parameter {
        CallableParameter::Scalar(position) => {
            0u8.hash(&mut hasher);
            position.hash(&mut hasher);
        }
        CallableParameter::Structural { position, path } => {
            1u8.hash(&mut hasher);
            position.hash(&mut hasher);
            path.hash(&mut hasher);
        }
    }
    hasher.finish()
}

struct FormalInputEntry {
    input: CallableFormalInput,
    hash: u64,
    value: CallableValuePossibilities,
    dependent_site_head: u32, // Head in `ReachedSolver::dependent_site_nodes`, or `NO_INCOMING_EDGE`.
    dependent_input_head: u32, // Head in `ReachedSolver::dependent_input_nodes`, or `NO_INCOMING_EDGE`.
    in_dirty_queue: bool,      // Prevents duplicate pushes onto `ReachedSolver::dirty_inputs`.
}

const EMPTY_FORMAL_INPUT_SLOT: u32 = u32::MAX;

/// Inline-16 -> open-addressed formal-input table storing each
/// `CallableFormalInput` once with stable dense IDs and O(1) lookup/insertion.
#[derive(Default)]
pub(super) struct FormalInputTable {
    entries: Vec<FormalInputEntry>,
    slots: Option<Box<[u32]>>,
}

impl FormalInputTable {
    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let slot_value = u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_FORMAL_INPUT_SLOT)
            .expect("FormalInputTable entry index fits in u32 slot");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        while slots[slot_position] != EMPTY_FORMAL_INPUT_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = slot_value;
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_FORMAL_INPUT_SLOT; capacity].into_boxed_slice();
        for (entry_index, entry) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, entry.hash, entry_index);
        }
        self.slots = Some(slots);
    }

    pub(super) fn lookup(
        &self,
        input: &CallableFormalInput,
    ) -> Option<(usize, &CallableValuePossibilities)> {
        let hash = hash_formal_input(input);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .enumerate()
                .find(|(_, entry)| entry.hash == hash && entry.input == *input)
                .map(|(entry_index, entry)| (entry_index, &entry.value));
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_FORMAL_INPUT_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            let entry = &self.entries[entry_index];
            if entry.hash == hash && entry.input == *input {
                return Some((entry_index, &entry.value));
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, input: CallableFormalInput, value: CallableValuePossibilities) -> usize {
        let hash = hash_formal_input(&input);
        let entry_index = self.entries.len();
        self.entries.push(FormalInputEntry {
            input,
            hash,
            value,
            dependent_site_head: NO_INCOMING_EDGE,
            dependent_input_head: NO_INCOMING_EDGE,
            in_dirty_queue: false,
        });
        let Some(slots) = &mut self.slots else {
            if self.entries.len() > FORMAL_INPUT_INLINE_LIMIT {
                self.rebuild_slots((FORMAL_INPUT_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return entry_index;
        };
        if self.entries.len().saturating_mul(4) >= slots.len().saturating_mul(3) {
            let new_capacity = slots.len().saturating_mul(2);
            self.rebuild_slots(new_capacity);
        } else {
            Self::place_slot(slots, hash, entry_index);
        }
        entry_index
    }

    fn into_sorted_inputs(self) -> Vec<(CallableFormalInput, CallableValuePossibilities)> {
        let mut rows: Vec<_> = self
            .entries
            .into_iter()
            .map(|entry| (entry.input, entry.value))
            .collect();
        if rows.len() > 1 && !rows.is_sorted_by(|(left, _), (right, _)| left <= right) {
            rows.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
        }
        rows
    }
}

fn caller_site_key(site: CallableInvocationSite) -> (u8, u64, u32) {
    match site {
        CallableInvocationSite::Invocation(InvocationSite::Operation(operation)) => {
            (0, operation.get(), 0)
        }
        CallableInvocationSite::Invocation(InvocationSite::ExternalCompletion(edge)) => {
            (1, edge.get(), 0)
        }
        CallableInvocationSite::Invocation(InvocationSite::InvokeNoNormal(edge)) => {
            (2, edge.get(), 0)
        }
        CallableInvocationSite::Invocation(InvocationSite::Cleanup {
            edge,
            action_ordinal,
        }) => (3, edge.get(), action_ordinal),
        CallableInvocationSite::CleanupAction {
            edge,
            action_ordinal,
        } => (4, edge.get(), action_ordinal),
    }
}

struct ReachedSolver<'a, 'program> {
    program: CallableValueView<'program>,
    dense_bodies: bool,
    invocations: Vec<ReachableCallableInvocation>,
    /// Reusable open-addressed `(site_key -> invocation_index)` map for the
    /// single newly reached machine currently being scanned out of `machine_queue`.
    current_caller_sites: FlatQueryMap<(u8, u64, u32), u32>,
    /// Dirty dynamic-site worklist and O(1) membership mask indexed by invocation index.
    dirty_dynamic_sites: VecDeque<u32>,
    site_in_dirty_queue: Vec<bool>,
    /// Flat intrusive singly-linked incoming-edge lists per callee machine,
    /// replacing `Vec<Vec<usize>>` across all program bodies.
    incoming_edge_head: Vec<u32>,
    incoming_edge_tail: Vec<u32>,
    incoming_edge_nodes: Vec<(u32, u32)>,
    /// Flat intrusive singly-linked list of formal-input IDs owned by each callee machine.
    machine_input_head: Vec<u32>,
    machine_input_nodes: Vec<(u32, u32)>,
    /// Flat intrusive singly-linked dependent-site and dependent-input arenas per formal input,
    /// replacing two per-entry heap `Vec<usize>` fields on `FormalInputEntry`.
    dependent_site_nodes: Vec<(u32, u32)>,
    dependent_input_nodes: Vec<(u32, u32)>,
    reached_mask: Vec<bool>,
    roots_mask: Vec<bool>,
    machine_queue: VecDeque<MachineId>,
    inputs: FormalInputTable,
    dirty_inputs: VecDeque<u32>,
    queries: FlatQueryMap<CallableValueQuery, (CallableValuePossibilities, Vec<u32>)>,
    bound_roots: &'a CallableInvocationRoots,
}

impl ReachedSolver<'_, '_> {
    fn machine_index(&self, machine: MachineId) -> CallableValueResult<usize> {
        if self.dense_bodies {
            if let Some(machine_slot) = machine
                .get()
                .checked_sub(1)
                .and_then(|raw| usize::try_from(raw).ok())
                && machine_slot < self.program.bodies.len()
            {
                return Ok(machine_slot);
            }
            return Err("callable provenance has no exact machine body");
        }
        self.program
            .bodies
            .binary_search_by_key(&machine, |(id, _)| *id)
            .map_err(|_| "callable provenance has no exact machine body")
    }

    fn enqueue_dirty_site(&mut self, invocation_index: usize) {
        if !self.site_in_dirty_queue[invocation_index] {
            self.site_in_dirty_queue[invocation_index] = true;
            let site_u32 = u32::try_from(invocation_index)
                .expect("callable reachable invocation index fits in u32");
            self.dirty_dynamic_sites.push_back(site_u32);
        }
    }

    fn enqueue_dirty_input(&mut self, formal_input_id: usize) {
        let entry = &mut self.inputs.entries[formal_input_id];
        if !entry.in_dirty_queue {
            entry.in_dirty_queue = true;
            let input_u32 = u32::try_from(formal_input_id)
                .expect("callable reachable formal input id fits in u32");
            self.dirty_inputs.push_back(input_u32);
        }
    }

    fn enqueue_machine_inputs(&mut self, callee_index: usize) {
        let mut cursor = self.machine_input_head[callee_index];
        while cursor != NO_INCOMING_EDGE {
            let (formal_input_id, next_node) = self.machine_input_nodes[cursor as usize];
            cursor = next_node;
            self.enqueue_dirty_input(formal_input_id as usize);
        }
    }

    fn push_unique_dependent(head: &mut u32, nodes: &mut Vec<(u32, u32)>, dependent_u32: u32) {
        let mut cursor = *head;
        while cursor != NO_INCOMING_EDGE {
            let (existing, next_node) = nodes[cursor as usize];
            if existing == dependent_u32 {
                return;
            }
            cursor = next_node;
        }
        let node_index = u32::try_from(nodes.len())
            .ok()
            .filter(|&raw| raw != NO_INCOMING_EDGE)
            .expect("callable reachable dependent node index fits in u32");
        nodes.push((dependent_u32, *head));
        *head = node_index;
    }

    fn register_site_dependencies(&mut self, invocation_index: usize, dependency_ids: &[u32]) {
        let site_u32 = u32::try_from(invocation_index)
            .expect("callable reachable invocation index fits in u32");
        for &dependency_input_id in dependency_ids {
            Self::push_unique_dependent(
                &mut self.inputs.entries[dependency_input_id as usize].dependent_site_head,
                &mut self.dependent_site_nodes,
                site_u32,
            );
        }
    }

    fn register_input_dependencies(&mut self, target_input_id: usize, dependency_ids: &[u32]) {
        let target_u32 =
            u32::try_from(target_input_id).expect("callable reachable formal input id fits in u32");
        for &dependency_input_id in dependency_ids {
            Self::push_unique_dependent(
                &mut self.inputs.entries[dependency_input_id as usize].dependent_input_head,
                &mut self.dependent_input_nodes,
                target_u32,
            );
        }
    }

    fn notify_input_changed(&mut self, formal_input_id: usize) {
        let mut site_cursor = self.inputs.entries[formal_input_id].dependent_site_head;
        while site_cursor != NO_INCOMING_EDGE {
            let (invocation_u32, next_node) = self.dependent_site_nodes[site_cursor as usize];
            site_cursor = next_node;
            self.enqueue_dirty_site(invocation_u32 as usize);
        }
        let mut dep_cursor = self.inputs.entries[formal_input_id].dependent_input_head;
        while dep_cursor != NO_INCOMING_EDGE {
            let (dependent_input_u32, next_node) = self.dependent_input_nodes[dep_cursor as usize];
            dep_cursor = next_node;
            self.enqueue_dirty_input(dependent_input_u32 as usize);
        }
    }

    fn mark_reached(&mut self, machine: MachineId) -> CallableValueResult<bool> {
        let machine_slot = self.machine_index(machine)?;
        if self.reached_mask[machine_slot] {
            return Ok(false);
        }
        self.reached_mask[machine_slot] = true;
        self.machine_queue.push_back(machine);
        Ok(true)
    }

    fn mark_root(&mut self, machine: MachineId) -> CallableValueResult<bool> {
        let machine_slot = self.machine_index(machine)?;
        if self.roots_mask[machine_slot] {
            return Ok(false);
        }
        self.roots_mask[machine_slot] = true;
        self.enqueue_machine_inputs(machine_slot);
        Ok(true)
    }

    fn raw(
        &mut self,
        query: CallableValueQuery,
        dependency_ids: &mut Vec<u32>,
    ) -> CallableValueResult<(CallableValuePossibilities, bool)> {
        if let Some((existing, recorded_dependencies)) = self.queries.get(&query) {
            dependency_ids.extend_from_slice(recorded_dependencies);
            return Ok((existing.clone(), false));
        }
        let (mut value, requested_inputs) =
            resolve_reached_value(self.program, query.clone(), &self.inputs)?;
        let mut query_dependencies = Vec::with_capacity(requested_inputs.len());
        let mut saw_fresh_non_bottom = false;
        for requested_input in requested_inputs {
            let (input_value, maybe_input_id, inserted_non_bottom) =
                self.ensure_input(requested_input.clone())?;
            if let Some(formal_input_id) = maybe_input_id {
                let formal_input_u32 = u32::try_from(formal_input_id)
                    .expect("callable reachable formal input id fits in u32");
                query_dependencies.push(formal_input_u32);
                saw_fresh_non_bottom |= inserted_non_bottom;
            } else if !input_value.unresolved_ceilings.is_empty() {
                value.join(CallableValuePossibilities::ceiling(query.contract()));
            }
        }
        dependency_ids.extend_from_slice(&query_dependencies);
        if !saw_fresh_non_bottom {
            self.queries
                .insert(query, (value.clone(), query_dependencies));
        }
        Ok((value, saw_fresh_non_bottom))
    }

    fn ensure_input(
        &mut self,
        input: CallableFormalInput,
    ) -> CallableValueResult<(CallableValuePossibilities, Option<usize>, bool)> {
        if let Some((formal_input_id, existing_value)) = self.inputs.lookup(&input) {
            return Ok((existing_value.clone(), Some(formal_input_id), false));
        }
        let machine_slot = self.machine_index(input.machine)?;
        if let CallableParameter::Structural { position, path } = &input.parameter {
            let mut cursor = self.machine_input_head[machine_slot];
            while cursor != NO_INCOMING_EDGE {
                let (existing_id, next_node) = self.machine_input_nodes[cursor as usize];
                cursor = next_node;
                let previous = &self.inputs.entries[existing_id as usize].input;
                if matches!(
                    &previous.parameter,
                    CallableParameter::Structural {
                        position: existing_position,
                        path: previous_path,
                    }
                    if previous.contract == input.contract
                        && existing_position == position
                        && previous_path.len() < path.len()
                        && path.ends_with(previous_path)
                ) {
                    // An unbounded recursive projection does not create an eligible
                    // target roster. Its authored callable contract remains the ceiling.
                    return Ok((
                        CallableValuePossibilities::ceiling(input.contract),
                        None,
                        false,
                    ));
                }
            }
        }
        let mut value = CallableValuePossibilities::default();
        let inserted_non_bottom = self.roots_mask[machine_slot];
        if inserted_non_bottom {
            insert_ordered(&mut value.inputs, input.clone());
        }
        let formal_input_id = self.inputs.insert(input, value.clone());
        let formal_input_u32 =
            u32::try_from(formal_input_id).expect("callable reachable formal input id fits in u32");
        let node_index = u32::try_from(self.machine_input_nodes.len())
            .ok()
            .filter(|&raw| raw != NO_INCOMING_EDGE)
            .expect("callable reachable machine input node fits in u32");
        self.machine_input_nodes
            .push((formal_input_u32, self.machine_input_head[machine_slot]));
        self.machine_input_head[machine_slot] = node_index;
        self.enqueue_dirty_input(formal_input_id);
        Ok((value, Some(formal_input_id), inserted_non_bottom))
    }

    fn expand(
        &mut self,
        mut values: CallableValuePossibilities,
        dependency_ids: &mut Vec<u32>,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let inputs = std::mem::take(&mut values.inputs);
        for input in inputs {
            let (input_value, maybe_input_id, _) = self.ensure_input(input)?;
            if let Some(formal_input_id) = maybe_input_id {
                let formal_input_u32 = u32::try_from(formal_input_id)
                    .expect("callable reachable formal input id fits in u32");
                dependency_ids.push(formal_input_u32);
            }
            values.join(input_value);
        }
        Ok(values)
    }

    fn call_sites(&self, machine: MachineId) -> CallableValueResult<Vec<CallableInvocation>> {
        machine_call_sites(self.program, self.dense_bodies, machine)
    }

    fn evaluate_site(
        &mut self,
        caller: MachineId,
        invocation: &CallableInvocation,
        dependency_ids: &mut Vec<u32>,
    ) -> CallableValueResult<(ReachedCallableTarget, bool)> {
        match invocation.target {
            CallableInvocationTarget::Machine(machine) => {
                self.program.validate_actuals(caller, machine, invocation)?;
                Ok((ReachedCallableTarget::Declaration(machine), false))
            }
            CallableInvocationTarget::Value(value, contract) => {
                let query = self.program.scalar_query(caller, value, contract)?;
                let (values, saw_fresh_non_bottom) = self.raw(query, dependency_ids)?;
                let expanded = self.expand(values, dependency_ids)?;
                Ok((
                    ReachedCallableTarget::Callable(expanded),
                    saw_fresh_non_bottom,
                ))
            }
            CallableInvocationTarget::Opaque => Ok((ReachedCallableTarget::Opaque, false)),
        }
    }

    fn collect_selected_machines(
        &self,
        caller: MachineId,
        invocation: &CallableInvocation,
        target: &ReachedCallableTarget,
        out: &mut Vec<MachineId>,
    ) -> CallableValueResult<()> {
        out.clear();
        match target {
            ReachedCallableTarget::Declaration(machine) => {
                out.push(*machine);
                Ok(())
            }
            ReachedCallableTarget::Callable(values) => {
                let CallableInvocationTarget::Value(_, contract) = invocation.target else {
                    return Err("reached callable selection lost its evaluated callee contract");
                };
                out.reserve(values.descriptors.len());
                for id in &values.descriptors {
                    let descriptor = self
                        .program
                        .catalog
                        .descriptor(*id)
                        .ok_or("reached callable descriptor is absent or stale")?;
                    if descriptor.contract != contract
                        && !self
                            .program
                            .body(caller)?
                            .package_sites
                            .admits_descriptor(invocation, descriptor.contract)
                        && !self
                            .program
                            .catalog
                            .structural_widens_from(contract, descriptor.contract)
                    {
                        return Err("reached callable descriptor changes its evaluated contract");
                    }
                    self.program
                        .validate_actuals(caller, descriptor.machine, invocation)?;
                    insert_ordered(out, descriptor.machine);
                }
                Ok(())
            }
            ReachedCallableTarget::Opaque => Ok(()),
        }
    }

    #[inline]
    fn push_incoming_edge(&mut self, callee_index: usize, invocation_index: usize) {
        let invocation_u32 = u32::try_from(invocation_index)
            .expect("callable reachable invocation index fits in u32");
        let node_index = u32::try_from(self.incoming_edge_nodes.len())
            .ok()
            .filter(|&raw| raw != NO_INCOMING_EDGE)
            .expect("callable reachable incoming edge node fits in u32");
        self.incoming_edge_nodes
            .push((invocation_u32, NO_INCOMING_EDGE));
        let prev_tail = self.incoming_edge_tail[callee_index];
        if prev_tail == NO_INCOMING_EDGE {
            self.incoming_edge_head[callee_index] = node_index;
        } else {
            self.incoming_edge_nodes[prev_tail as usize].1 = node_index;
        }
        self.incoming_edge_tail[callee_index] = node_index;
        self.enqueue_machine_inputs(callee_index);
    }

    fn retain_site(
        &mut self,
        caller: MachineId,
        known_position: Option<usize>,
        invocation: CallableInvocation,
        target: ReachedCallableTarget,
        selected_scratch: &mut Vec<MachineId>,
    ) -> CallableValueResult<(usize, bool)> {
        let existing_position = match known_position {
            Some(position) => Some(position),
            None => self
                .current_caller_sites
                .get(&caller_site_key(invocation.site))
                .map(|&position| position as usize),
        };
        let (position, is_new, mut changed) = if let Some(position) = existing_position {
            let row = &mut self.invocations[position];
            if row.invocation != invocation {
                return Err("reached callable occurrence changed during its fixed point");
            }
            let changed = match (&mut row.target, target) {
                (
                    ReachedCallableTarget::Callable(previous),
                    ReachedCallableTarget::Callable(values),
                ) => previous.join(values),
                (previous, current) if *previous == current => false,
                _ => return Err("reached callable occurrence changed its target kind"),
            };
            (position, false, changed)
        } else {
            let position = self.invocations.len();
            let position_u32 =
                u32::try_from(position).expect("callable reachable invocation index fits in u32");
            let site = invocation.site;
            self.invocations.push(ReachableCallableInvocation {
                caller,
                invocation,
                target,
                selected_machines: Vec::new(),
            });
            self.site_in_dirty_queue.push(false);
            self.current_caller_sites
                .insert(caller_site_key(site), position_u32);
            (position, true, true)
        };
        if !is_new && !changed {
            return Ok((position, false));
        }
        self.collect_selected_machines(
            caller,
            &self.invocations[position].invocation,
            &self.invocations[position].target,
            selected_scratch,
        )?;
        for &callee in &*selected_scratch {
            if insert_ordered(&mut self.invocations[position].selected_machines, callee) {
                let callee_idx = self.machine_index(callee)?;
                self.push_incoming_edge(callee_idx, position);
                changed = true;
            }
            changed |= self.mark_reached(callee)?;
        }
        if !self.bound_roots.is_empty()
            && let Some(operation) = self.invocations[position].invocation.operation
            && let Ok(index) = self
                .bound_roots
                .binary_search_by_key(&(caller, operation), |row| (row.caller, row.operation))
        {
            for root in &self.bound_roots[index].entries {
                changed |= self.mark_root(*root)?;
                changed |= self.mark_reached(*root)?;
            }
        }
        Ok((position, changed))
    }

    fn update_input(
        &mut self,
        formal_input_id: usize,
        dependency_ids: &mut Vec<u32>,
    ) -> CallableValueResult<bool> {
        let input = self.inputs.entries[formal_input_id].input.clone();
        let mut result = CallableValuePossibilities::default();
        let callee_index = self.machine_index(input.machine)?;
        if self.roots_mask[callee_index] {
            insert_ordered(&mut result.inputs, input.clone());
        }
        dependency_ids.clear();
        let mut saw_fresh_non_bottom = false;
        let mut edge_cursor = self.incoming_edge_head[callee_index];
        while edge_cursor != NO_INCOMING_EDGE {
            let (invocation_u32, next_edge) = self.incoming_edge_nodes[edge_cursor as usize];
            edge_cursor = next_edge;
            let invocation_index = invocation_u32 as usize;
            let caller = self.invocations[invocation_index].caller;
            let invocation = self.invocations[invocation_index].invocation.clone();
            self.program
                .validate_actuals(caller, input.machine, &invocation)?;
            let actual = self.program.input_actual(&input, caller, &invocation)?;
            let values = match actual {
                CallableActualValue::Value(query) => {
                    let (resolved, fresh_non_bottom) = self.raw(query, dependency_ids)?;
                    saw_fresh_non_bottom |= fresh_non_bottom;
                    resolved
                }
                CallableActualValue::Ceiling(contract) => {
                    CallableValuePossibilities::ceiling(contract)
                }
            };
            result.join(self.expand(values, dependency_ids)?);
        }
        self.register_input_dependencies(formal_input_id, dependency_ids);
        if saw_fresh_non_bottom {
            self.enqueue_dirty_input(formal_input_id);
        }
        let changed = self.inputs.entries[formal_input_id].value.join(result);
        if changed {
            self.queries.clear();
            self.notify_input_changed(formal_input_id);
        }
        Ok(changed)
    }
}

fn machine_body_index(
    program: CallableValueView<'_>,
    dense_bodies: bool,
    machine: MachineId,
) -> CallableValueResult<usize> {
    if dense_bodies {
        let index = usize::try_from(machine.get().wrapping_sub(1))
            .map_err(|_| "callable provenance has no exact machine body")?;
        if program
            .bodies
            .get(index)
            .is_some_and(|(id, _)| *id == machine)
        {
            return Ok(index);
        }
        return Err("callable provenance has no exact machine body");
    }
    program
        .bodies
        .binary_search_by_key(&machine, |(id, _)| *id)
        .map_err(|_| "callable provenance has no exact machine body")
}

fn machine_call_sites(
    program: CallableValueView<'_>,
    dense_bodies: bool,
    machine: MachineId,
) -> CallableValueResult<Vec<CallableInvocation>> {
    let body_idx = machine_body_index(program, dense_bodies, machine)?;
    let body = &program.bodies[body_idx].1;
    let flow = program.flow(machine)?;
    let has_equal_predicate =
        |position: crate::descriptors::descriptor_results::DescriptorPosition,
         ordinal: usize|
         -> bool {
            matches!(
                flow.payload_edge_predicates
                    .get(&position)
                    .and_then(|edges| edges.get(ordinal)),
                Some(Some(semantic_vocabulary::Proposition::Equal(_, _)))
            )
        };
    let compute_indices = || -> CallableValueResult<Vec<usize>> {
        if body.invocations.is_empty() {
            return Ok(Vec::new());
        }
        let positions: Vec<_> = flow.flow.keys().copied().collect();
        let steps: Vec<_> = flow.flow.values().collect();
        let node_count = positions.len();
        let mut unpredicated_reachable = vec![false; node_count];
        if let Ok(entry_index) = positions.binary_search(&flow.entry) {
            let mut pending = VecDeque::new();
            unpredicated_reachable[entry_index] = true;
            pending.push_back(entry_index);
            while let Some(source_index) = pending.pop_front() {
                let source_position = positions[source_index];
                let step = steps[source_index];
                for (ordinal, edge) in step.successors.iter().enumerate() {
                    if !flow.payload_edge_predicates.is_empty()
                        && has_equal_predicate(source_position, ordinal)
                    {
                        continue;
                    }
                    let target_index = if positions.get(source_index + 1) == Some(&edge.target) {
                        Ok(source_index + 1)
                    } else {
                        positions.binary_search(&edge.target)
                    };
                    if let Ok(target_index) = target_index
                        && !unpredicated_reachable[target_index]
                    {
                        unpredicated_reachable[target_index] = true;
                        pending.push_back(target_index);
                    }
                }
            }
        }
        let mut indices = Vec::with_capacity(body.invocations.len());
        let mut incoming = None;
        for (occ_idx, occurrence) in body.invocations.iter().enumerate() {
            let position = occurrence.position;
            let Ok(query_index) = positions.binary_search(&position) else {
                return Err("reached callable invocation has a stale control-flow position");
            };
            let reaches = if unpredicated_reachable[query_index] {
                true
            } else {
                let incoming_flow = match &mut incoming {
                    Some(built) => built,
                    None => {
                        let built =
                            crate::descriptors::descriptor_results::payload_reachability::incoming_flow(
                                &flow.flow,
                            )
                            .ok_or("reached callable invocation has unresolved incoming control flow")?;
                        incoming.insert(built)
                    }
                };
                crate::descriptors::descriptor_results::payload_reachability::reaches_entry_with_incoming(
                    flow,
                    incoming_flow,
                    position,
                    &mut unpredicated_reachable,
                )
                .ok_or("reached callable invocation has unresolved incoming control flow")?
            };
            if !reaches {
                continue;
            }
            if let Ok(invocation) = &occurrence.value
                && let Some(ordinal) = invocation.successor
            {
                let successor = flow
                    .flow
                    .get(&position)
                    .and_then(|step| step.successors.get(ordinal))
                    .ok_or("callable cleanup lost its exact successor edge")?;
                let feasible = if !flow.payload_edge_predicates.is_empty()
                    && has_equal_predicate(position, ordinal)
                {
                    crate::descriptors::descriptor_results::payload_reachability::edge_is_feasible(
                        flow,
                        position,
                        ordinal,
                        successor.target,
                    )
                    .ok_or("callable cleanup edge has unresolved control flow")?
                } else {
                    if positions.binary_search(&successor.target).is_err() {
                        return Err("callable cleanup edge has unresolved control flow");
                    }
                    true
                };
                if !feasible {
                    continue;
                }
            }
            indices.push(occ_idx);
        }
        Ok(indices)
    };
    let owned_indices;
    let indices: &[usize] = match program.reachable_sites {
        Some(cache) => cache[body_idx]
            .get_or_init(compute_indices)
            .as_ref()
            .map_err(|e| *e)?,
        None => {
            owned_indices = compute_indices()?;
            &owned_indices
        }
    };
    let mut sites = Vec::with_capacity(indices.len());
    let mut operations = Vec::new();
    let mut operations_sorted = true;
    for &occurrence_index in indices {
        let stored = body.invocations[occurrence_index]
            .value
            .as_ref()
            .map_err(|reason| *reason)?;
        let invocation = program.bound(stored)?.into_owned();
        if let Some(operation) = invocation.operation {
            if let Some(&last) = operations.last()
                && operation <= last
            {
                operations_sorted = false;
            }
            operations.push(operation);
        }
        program.validate_occurrence_fields(machine, body, &invocation)?;
        sites.push(invocation);
    }
    if !operations_sorted {
        operations.sort_unstable();
        if operations.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("reached callable invocations have ambiguous operation identities");
        }
    }
    Ok(sites)
}

/// Summarize calls executable from the supplied authoritative entry roots.
/// Constructed descriptors retain code but never add invocation roots.
pub fn reachable_callable_invocations<'p>(
    program: impl Into<CallableValueView<'p>>,
    roots: impl IntoIterator<Item = MachineId>,
) -> CallableValueResult<ReachableCallableInvocations> {
    reachable_callable_invocations_with_roots(program, roots, &CallableInvocationRoots::new())
}

pub fn reachable_callable_invocations_with_roots<'p>(
    program: impl Into<CallableValueView<'p>>,
    roots: impl IntoIterator<Item = MachineId>,
    bound_roots: &CallableInvocationRoots,
) -> CallableValueResult<ReachableCallableInvocations> {
    let raw_program = program.into();
    let dense_bodies = bodies_are_dense(raw_program.bodies);
    let graph_order = match raw_program.graph_order {
        GraphOrder::Unchecked => classify_graph_order(raw_program.graph),
        existing => existing,
    };
    let program = raw_program.with_index_orders(dense_bodies, graph_order);
    let mut roots = roots.into_iter().collect::<Vec<_>>();
    if roots.windows(2).any(|pair| pair[0] >= pair[1]) {
        roots.sort_unstable();
        roots.dedup();
    }
    if roots.is_empty() {
        return Err("reachable callable analysis requires an authoritative entry root");
    }
    for root in &roots {
        program.body(*root)?;
        program.flow(*root)?;
    }
    if bound_roots
        .windows(2)
        .any(|pair| (pair[0].caller, pair[0].operation) >= (pair[1].caller, pair[1].operation))
    {
        return Err("callable entry roots have repeated or unordered registrar occurrences");
    }
    for root in bound_roots {
        let (owner, operation, entries) = (root.caller, root.operation, &root.entries);
        if entries.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("callable entry roots repeat or reorder selected entries");
        }
        let body = program.body(owner)?;
        let mut occurrences = body
            .invocations
            .iter()
            .filter_map(|row| row.value.as_ref().ok())
            .filter(|call| call.operation == Some(operation));
        let occurrence = occurrences
            .next()
            .ok_or("callable entry root has no exact registrar invocation")?;
        if occurrences.next().is_some() || occurrence.boundary.is_none() {
            return Err("callable entry root has an ambiguous or non-boundary registrar");
        }
        let occurrence = program.bound(occurrence)?;
        program.validate_occurrence(owner, &occurrence)?;
        for entry in entries {
            program.body(*entry)?;
            program.flow(*entry)?;
        }
    }
    let body_count = program.bodies.len();
    let mut solver = ReachedSolver {
        program,
        dense_bodies,
        invocations: Vec::new(),
        current_caller_sites: FlatQueryMap::new(),
        dirty_dynamic_sites: VecDeque::new(),
        site_in_dirty_queue: Vec::new(),
        incoming_edge_head: vec![NO_INCOMING_EDGE; body_count],
        incoming_edge_tail: vec![NO_INCOMING_EDGE; body_count],
        incoming_edge_nodes: Vec::new(),
        machine_input_head: vec![NO_INCOMING_EDGE; body_count],
        machine_input_nodes: Vec::new(),
        dependent_site_nodes: Vec::new(),
        dependent_input_nodes: Vec::new(),
        reached_mask: vec![false; body_count],
        roots_mask: vec![false; body_count],
        machine_queue: VecDeque::new(),
        inputs: FormalInputTable::default(),
        dirty_inputs: VecDeque::new(),
        queries: FlatQueryMap::new(),
        bound_roots,
    };
    for root in roots {
        solver.mark_root(root)?;
        solver.mark_reached(root)?;
    }
    let mut dependency_scratch = Vec::new();
    let mut selected_scratch = Vec::new();
    loop {
        while !solver.machine_queue.is_empty() {
            let wave: Vec<MachineId> = solver.machine_queue.drain(..).collect();
            let program_view = solver.program;
            let dense_bodies = solver.dense_bodies;
            let wave_sites: Vec<Vec<CallableInvocation>> =
                if worker_budget::current_workers() > 1 && wave.len() >= 2 {
                    use worker_budget::prelude::*;
                    wave.par_iter()
                        .map(|&machine| machine_call_sites(program_view, dense_bodies, machine))
                        .collect::<CallableValueResult<Vec<_>>>()?
                } else {
                    wave.iter()
                        .map(|&machine| solver.call_sites(machine))
                        .collect::<CallableValueResult<Vec<_>>>()?
                };
            for (machine, sites) in wave.into_iter().zip(wave_sites) {
                solver.current_caller_sites.clear();
                for invocation in sites {
                    let is_dynamic =
                        matches!(invocation.target, CallableInvocationTarget::Value(_, _));
                    dependency_scratch.clear();
                    let (target, saw_fresh_non_bottom) =
                        solver.evaluate_site(machine, &invocation, &mut dependency_scratch)?;
                    let (invocation_index, _) = solver.retain_site(
                        machine,
                        None,
                        invocation,
                        target,
                        &mut selected_scratch,
                    )?;
                    if is_dynamic {
                        solver.register_site_dependencies(invocation_index, &dependency_scratch);
                        if saw_fresh_non_bottom {
                            solver.enqueue_dirty_site(invocation_index);
                        }
                    }
                }
            }
        }
        while let Some(invocation_u32) = solver.dirty_dynamic_sites.pop_front() {
            let invocation_index = invocation_u32 as usize;
            solver.site_in_dirty_queue[invocation_index] = false;
            let caller = solver.invocations[invocation_index].caller;
            let invocation = solver.invocations[invocation_index].invocation.clone();
            dependency_scratch.clear();
            let (target, saw_fresh_non_bottom) =
                solver.evaluate_site(caller, &invocation, &mut dependency_scratch)?;
            solver.retain_site(
                caller,
                Some(invocation_index),
                invocation,
                target,
                &mut selected_scratch,
            )?;
            solver.register_site_dependencies(invocation_index, &dependency_scratch);
            if saw_fresh_non_bottom {
                solver.enqueue_dirty_site(invocation_index);
            }
        }
        while let Some(formal_input_u32) = solver.dirty_inputs.pop_front() {
            let formal_input_id = formal_input_u32 as usize;
            solver.inputs.entries[formal_input_id].in_dirty_queue = false;
            solver.update_input(formal_input_id, &mut dependency_scratch)?;
        }
        if !solver.machine_queue.is_empty()
            || !solver.dirty_dynamic_sites.is_empty()
            || !solver.dirty_inputs.is_empty()
        {
            continue;
        }
        // Once all worklists quiesce, any formal input still at bottom has no
        // grounded descriptor (e.g., an ungrounded recursive cycle). Promote it
        // to its contract ceiling and re-drain so dependent sites see it.
        let mut promoted_bottom = false;
        for formal_input_id in 0..solver.inputs.entries.len() {
            if solver.inputs.entries[formal_input_id].value.is_bottom() {
                let contract = solver.inputs.entries[formal_input_id].input.contract;
                solver.inputs.entries[formal_input_id]
                    .value
                    .join(CallableValuePossibilities::ceiling(contract));
                solver.notify_input_changed(formal_input_id);
                promoted_bottom = true;
            }
        }
        if promoted_bottom {
            solver.queries.clear();
            continue;
        }
        break;
    }
    let mut invocations = solver.invocations;
    if invocations.windows(2).any(|pair| {
        (pair[0].caller, pair[0].invocation.site) > (pair[1].caller, pair[1].invocation.site)
    }) {
        invocations.sort_unstable_by_key(|row| (row.caller, row.invocation.site));
    }
    for row in invocations.iter_mut() {
        if let ReachedCallableTarget::Callable(values) = &mut row.target {
            let CallableInvocationTarget::Value(_, contract) = row.invocation.target else {
                return Err("reached callable result lost its exact contract");
            };
            if values.is_bottom() || !values.inputs.is_empty() {
                insert_ordered(&mut values.unresolved_ceilings, contract);
            }
        }
    }
    let reached_machines = program
        .bodies
        .iter()
        .enumerate()
        .filter_map(|(idx, (id, _))| solver.reached_mask[idx].then_some(*id))
        .collect();
    let roots = program
        .bodies
        .iter()
        .enumerate()
        .filter_map(|(idx, (id, _))| solver.roots_mask[idx].then_some(*id))
        .collect();
    Ok(ReachableCallableInvocations {
        roots,
        reached_machines,
        invocations,
        inputs: solver.inputs.into_sorted_inputs(),
    })
}

#[cfg(test)]
mod worklist_tests {
    use super::{
        CallableContractId, CallableFormalInput, CallableParameter, CallableValuePossibilities,
        FlatQueryMap, FormalInputTable, MachineId,
    };

    #[test]
    fn flat_query_map_clears_only_occupied_slots_across_growth() {
        let mut map: FlatQueryMap<u64, u64> = FlatQueryMap::new();
        for key in 0u64..40u64 {
            map.insert(key, key * 3);
        }
        assert_eq!(map.len, 40);
        assert_eq!(map.occupied_slots.len(), 40);
        for key in 0u64..40u64 {
            assert_eq!(map.get(&key), Some(&(key * 3)));
        }
        map.clear();
        assert_eq!(map.len, 0);
        assert!(map.occupied_slots.is_empty());
        assert!(map.slots.iter().all(Option::is_none));
        map.insert(7, 77);
        assert_eq!(map.get(&7), Some(&77));
        assert_eq!(map.get(&8), None);
    }

    #[test]
    fn formal_input_table_promotes_past_inline_threshold_and_sorts_on_finalize() {
        let mut table = FormalInputTable::default();
        let make_input = |ordinal: u64| CallableFormalInput {
            machine: MachineId::new(ordinal).unwrap(),
            parameter: CallableParameter::Scalar((ordinal % 5) as usize),
            contract: CallableContractId::new(ordinal + 10).unwrap(),
        };
        for ordinal in (1u64..=16u64).rev() {
            let input = make_input(ordinal);
            assert!(table.lookup(&input).is_none());
            let id = table.insert(input.clone(), CallableValuePossibilities::default());
            assert_eq!(table.lookup(&input).map(|(found, _)| found), Some(id));
        }
        assert!(table.slots.is_none());
        for ordinal in (17u64..=36u64).rev() {
            let input = make_input(ordinal);
            let id = table.insert(input.clone(), CallableValuePossibilities::default());
            assert_eq!(table.lookup(&input).map(|(found, _)| found), Some(id));
        }
        assert!(table.slots.is_some());
        for ordinal in 1u64..=36u64 {
            assert!(table.lookup(&make_input(ordinal)).is_some());
        }
        let sorted = table.into_sorted_inputs();
        assert_eq!(sorted.len(), 36);
        assert!(sorted.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }
}
