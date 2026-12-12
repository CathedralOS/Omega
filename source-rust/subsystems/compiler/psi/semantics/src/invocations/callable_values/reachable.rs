//! Bind symbolic code inputs through actual invocations reached from entry.

use std::collections::VecDeque;
use std::hash::{BuildHasher, Hash};

use arena::BuildIndexHasher;

use super::*;

struct FlatQueryMap<K, V> {
    slots: Vec<Option<(K, V)>>,
    len: usize,
}

impl<K: Eq + Hash, V> FlatQueryMap<K, V> {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn clear(&mut self) {
        for slot in &mut self.slots {
            *slot = None;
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
        let mut idx = Self::hash_key(key) & mask;
        while let Some((existing, value)) = &self.slots[idx] {
            if existing == key {
                return Some(value);
            }
            idx = (idx + 1) & mask;
        }
        None
    }

    fn insert(&mut self, key: K, value: V) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = Self::hash_key(&key) & mask;
        while let Some((existing, existing_value)) = &mut self.slots[idx] {
            if existing == &key {
                *existing_value = value;
                return;
            }
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = Some((key, value));
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut next: Vec<Option<(K, V)>> = Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut idx = Self::hash_key(&entry.0) & mask;
            while next[idx].is_some() {
                idx = (idx + 1) & mask;
            }
            next[idx] = Some(entry);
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

struct ReachedSolver<'a, 'program> {
    program: CallableValueView<'program>,
    dense_bodies: bool,
    invocations: Vec<ReachableCallableInvocation>,
    /// Reusable sorted `(site, invocation_index)` map for the single newly
    /// reached machine currently being scanned out of `machine_queue`.
    current_caller_sites: Vec<(CallableInvocationSite, usize)>,
    dynamic_sites: Vec<usize>,
    /// Flat intrusive singly-linked incoming-edge lists per callee machine,
    /// replacing `Vec<Vec<usize>>` across all program bodies.
    incoming_edge_head: Vec<u32>,
    incoming_edge_tail: Vec<u32>,
    incoming_edge_nodes: Vec<(usize, u32)>,
    reached_mask: Vec<bool>,
    roots_mask: Vec<bool>,
    machine_queue: VecDeque<MachineId>,
    inputs: Vec<(CallableFormalInput, CallableValuePossibilities)>,
    queries: FlatQueryMap<CallableValueQuery, CallableValuePossibilities>,
    bound_roots: &'a CallableInvocationRoots,
}

impl ReachedSolver<'_, '_> {
    fn machine_index(&self, machine: MachineId) -> CallableValueResult<usize> {
        if self.dense_bodies {
            if let Some(index) = machine
                .get()
                .checked_sub(1)
                .and_then(|raw| usize::try_from(raw).ok())
                && index < self.program.bodies.len()
            {
                return Ok(index);
            }
            return Err("callable provenance has no exact machine body");
        }
        self.program
            .bodies
            .binary_search_by_key(&machine, |(id, _)| *id)
            .map_err(|_| "callable provenance has no exact machine body")
    }

    fn mark_reached(&mut self, machine: MachineId) -> CallableValueResult<bool> {
        let index = self.machine_index(machine)?;
        if self.reached_mask[index] {
            return Ok(false);
        }
        self.reached_mask[index] = true;
        self.machine_queue.push_back(machine);
        Ok(true)
    }

    fn mark_root(&mut self, machine: MachineId) -> CallableValueResult<bool> {
        let index = self.machine_index(machine)?;
        if self.roots_mask[index] {
            return Ok(false);
        }
        self.roots_mask[index] = true;
        Ok(true)
    }

    fn raw(
        &mut self,
        query: CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        if let Some(existing) = self.queries.get(&query) {
            return Ok(existing.clone());
        }
        let (mut value, inputs) = resolve_reached_value(self.program, query.clone(), &self.inputs)?;
        for input in inputs {
            let values = self.input(input.clone())?;
            if input_position(&self.inputs, &input).is_err()
                && !values.unresolved_ceilings.is_empty()
            {
                value.join(CallableValuePossibilities::ceiling(query.contract()));
            }
        }
        self.queries.insert(query, value.clone());
        Ok(value)
    }

    fn input(
        &mut self,
        input: CallableFormalInput,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let position = match input_position(&self.inputs, &input) {
            Ok(position) => return Ok(self.inputs[position].1.clone()),
            Err(position) => position,
        };
        if let CallableParameter::Structural { position, path } = &input.parameter
            && self.inputs.iter().any(|(previous, _)| {
                matches!(&previous.parameter,
                    CallableParameter::Structural { position: p, path: previous_path }
                    if previous.machine == input.machine && previous.contract == input.contract
                        && p == position && previous_path.len() < path.len()
                        && path.ends_with(previous_path))
            })
        {
            // An unbounded recursive projection does not create an eligible
            // target roster. Its authored callable contract remains the ceiling.
            return Ok(CallableValuePossibilities::ceiling(input.contract));
        }
        let mut value = CallableValuePossibilities::default();
        let machine_idx = self.machine_index(input.machine)?;
        if self.roots_mask[machine_idx] {
            insert_ordered(&mut value.inputs, input.clone());
        }
        self.inputs.insert(position, (input, value.clone()));
        Ok(value)
    }

    fn expand(
        &mut self,
        mut values: CallableValuePossibilities,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let inputs = std::mem::take(&mut values.inputs);
        for input in inputs {
            values.join(self.input(input)?);
        }
        Ok(values)
    }

    fn call_sites(&self, machine: MachineId) -> CallableValueResult<Vec<CallableInvocation>> {
        let body_idx = self.machine_index(machine)?;
        let body = &self.program.bodies[body_idx].1;
        let flow = self.program.flow(machine)?;
        let compute_indices = || -> CallableValueResult<Vec<usize>> {
            let mut indices = Vec::new();
            let mut incoming = None;
            for (occ_idx, occurrence) in body.invocations.iter().enumerate() {
                let position = occurrence.position;
                if !flow.flow.contains_key(&position) {
                    return Err("reached callable invocation has a stale control-flow position");
                }
                let (incoming_flow, known_reaches_entry) = match &mut incoming {
                    Some(built) => built,
                    None => {
                        let built =
                            crate::descriptors::descriptor_results::payload_reachability::incoming_flow(
                                &flow.flow,
                            )
                            .ok_or("reached callable invocation has unresolved incoming control flow")?;
                        let known = vec![false; built.len()];
                        incoming.insert((built, known))
                    }
                };
                let reaches = crate::descriptors::descriptor_results::payload_reachability::reaches_entry_with_incoming(
                    flow,
                    incoming_flow,
                    position,
                    known_reaches_entry,
                )
                .ok_or("reached callable invocation has unresolved incoming control flow")?;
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
                    let feasible =
                        crate::descriptors::descriptor_results::payload_reachability::edge_is_feasible(
                            flow,
                            position,
                            ordinal,
                            successor.target,
                        )
                        .ok_or("callable cleanup edge has unresolved control flow")?;
                    if !feasible {
                        continue;
                    }
                }
                indices.push(occ_idx);
            }
            Ok(indices)
        };
        let owned_indices;
        let indices: &[usize] = match self.program.reachable_sites {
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
        for &occurrence_index in indices {
            let stored = body.invocations[occurrence_index]
                .value
                .as_ref()
                .map_err(|reason| *reason)?;
            let invocation = self.program.bound(stored)?.into_owned();
            if let Some(operation) = invocation.operation
                && !insert_ordered(&mut operations, operation)
            {
                return Err("reached callable invocations have ambiguous operation identities");
            }
            self.program.validate_occurrence(machine, &invocation)?;
            sites.push(invocation);
        }
        Ok(sites)
    }

    fn evaluate_site(
        &mut self,
        caller: MachineId,
        invocation: &CallableInvocation,
    ) -> CallableValueResult<ReachedCallableTarget> {
        match invocation.target {
            CallableInvocationTarget::Machine(machine) => {
                self.program.validate_actuals(caller, machine, invocation)?;
                Ok(ReachedCallableTarget::Declaration(machine))
            }
            CallableInvocationTarget::Value(value, contract) => {
                let query = self.program.scalar_query(caller, value, contract)?;
                let values = self.raw(query)?;
                Ok(ReachedCallableTarget::Callable(self.expand(values)?))
            }
            CallableInvocationTarget::Opaque => Ok(ReachedCallableTarget::Opaque),
        }
    }

    fn selected_machines(
        &self,
        caller: MachineId,
        invocation: &CallableInvocation,
        target: &ReachedCallableTarget,
    ) -> CallableValueResult<Vec<MachineId>> {
        match target {
            ReachedCallableTarget::Declaration(machine) => Ok(vec![*machine]),
            ReachedCallableTarget::Callable(values) => {
                let CallableInvocationTarget::Value(_, contract) = invocation.target else {
                    return Err("reached callable selection lost its evaluated callee contract");
                };
                let mut machines = Vec::with_capacity(values.descriptors.len());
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
                    insert_ordered(&mut machines, descriptor.machine);
                }
                Ok(machines)
            }
            ReachedCallableTarget::Opaque => Ok(Vec::new()),
        }
    }

    #[inline]
    fn push_incoming_edge(&mut self, callee_index: usize, invocation_index: usize) {
        let node_index = self.incoming_edge_nodes.len() as u32;
        self.incoming_edge_nodes
            .push((invocation_index, NO_INCOMING_EDGE));
        let prev_tail = self.incoming_edge_tail[callee_index];
        if prev_tail == NO_INCOMING_EDGE {
            self.incoming_edge_head[callee_index] = node_index;
        } else {
            self.incoming_edge_nodes[prev_tail as usize].1 = node_index;
        }
        self.incoming_edge_tail[callee_index] = node_index;
    }

    fn retain_site(
        &mut self,
        caller: MachineId,
        known_position: Option<usize>,
        invocation: CallableInvocation,
        target: ReachedCallableTarget,
    ) -> CallableValueResult<(usize, bool)> {
        let existing_position = match known_position {
            Some(position) => Some(position),
            None => {
                let sites = &self.current_caller_sites;
                if sites
                    .last()
                    .is_some_and(|(site, _)| *site < invocation.site)
                {
                    None
                } else {
                    sites
                        .binary_search_by_key(&invocation.site, |(site, _)| *site)
                        .ok()
                        .map(|idx| sites[idx].1)
                }
            }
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
            let site = invocation.site;
            self.invocations.push(ReachableCallableInvocation {
                caller,
                invocation: invocation.clone(),
                target,
                selected_machines: Vec::new(),
            });
            let sites = &mut self.current_caller_sites;
            if sites.last().is_none_or(|(last, _)| *last < site) {
                sites.push((site, position));
            } else if let Err(insert_at) = sites.binary_search_by_key(&site, |(s, _)| *s) {
                sites.insert(insert_at, (site, position));
            }
            (position, true, true)
        };
        if !is_new && !changed {
            return Ok((position, false));
        }
        let machines =
            self.selected_machines(caller, &invocation, &self.invocations[position].target)?;
        for callee in machines {
            if insert_ordered(&mut self.invocations[position].selected_machines, callee) {
                let callee_idx = self.machine_index(callee)?;
                self.push_incoming_edge(callee_idx, position);
                changed = true;
            }
            changed |= self.mark_reached(callee)?;
        }
        if let Some(operation) = invocation.operation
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

    fn update_input(&mut self, input: &CallableFormalInput) -> CallableValueResult<bool> {
        let mut result = CallableValuePossibilities::default();
        let callee_idx = self.machine_index(input.machine)?;
        if self.roots_mask[callee_idx] {
            insert_ordered(&mut result.inputs, input.clone());
        }
        let mut edge_cursor = self.incoming_edge_head[callee_idx];
        while edge_cursor != NO_INCOMING_EDGE {
            let (inv_idx, next_edge) = self.incoming_edge_nodes[edge_cursor as usize];
            edge_cursor = next_edge;
            let caller = self.invocations[inv_idx].caller;
            let invocation = self.invocations[inv_idx].invocation.clone();
            self.program
                .validate_actuals(caller, input.machine, &invocation)?;
            let actual = self.program.input_actual(input, caller, &invocation)?;
            let values = match actual {
                CallableActualValue::Value(query) => self.raw(query)?,
                CallableActualValue::Ceiling(contract) => {
                    CallableValuePossibilities::ceiling(contract)
                }
            };
            result.join(self.expand(values)?);
        }
        let position = input_position(&self.inputs, input)
            .map_err(|_| "reached callable input lost its fixed-point row")?;
        Ok(self.inputs[position].1.join(result))
    }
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
    let program = program.into();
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
    let dense_bodies = program
        .bodies
        .iter()
        .enumerate()
        .all(|(index, (id, _))| id.get() == (index as u64) + 1);
    let mut solver = ReachedSolver {
        program,
        dense_bodies,
        invocations: Vec::new(),
        current_caller_sites: Vec::new(),
        dynamic_sites: Vec::new(),
        incoming_edge_head: vec![NO_INCOMING_EDGE; body_count],
        incoming_edge_tail: vec![NO_INCOMING_EDGE; body_count],
        incoming_edge_nodes: Vec::new(),
        reached_mask: vec![false; body_count],
        roots_mask: vec![false; body_count],
        machine_queue: VecDeque::new(),
        inputs: Vec::new(),
        queries: FlatQueryMap::new(),
        bound_roots,
    };
    for root in roots {
        solver.mark_root(root)?;
        solver.mark_reached(root)?;
    }
    let mut pending_inputs = Vec::new();
    loop {
        solver.queries.clear();
        let input_count = solver.inputs.len();
        let mut changed = false;
        while let Some(machine) = solver.machine_queue.pop_front() {
            solver.current_caller_sites.clear();
            for invocation in solver.call_sites(machine)? {
                let is_dynamic = matches!(invocation.target, CallableInvocationTarget::Value(_, _));
                let target = solver.evaluate_site(machine, &invocation)?;
                let (inv_idx, site_changed) =
                    solver.retain_site(machine, None, invocation, target)?;
                changed |= site_changed;
                if is_dynamic {
                    solver.dynamic_sites.push(inv_idx);
                }
            }
        }
        if !solver.dynamic_sites.is_empty() && !solver.inputs.is_empty() {
            for idx in 0..solver.dynamic_sites.len() {
                let inv_idx = solver.dynamic_sites[idx];
                let caller = solver.invocations[inv_idx].caller;
                let invocation = solver.invocations[inv_idx].invocation.clone();
                let target = solver.evaluate_site(caller, &invocation)?;
                let (_, site_changed) =
                    solver.retain_site(caller, Some(inv_idx), invocation, target)?;
                changed |= site_changed;
            }
        }
        if !solver.inputs.is_empty() {
            pending_inputs.clear();
            pending_inputs.extend(solver.inputs.iter().map(|(input, _)| input.clone()));
            for input in pending_inputs.drain(..) {
                changed |= solver.update_input(&input)?;
            }
        }
        if changed || input_count != solver.inputs.len() || !solver.machine_queue.is_empty() {
            continue;
        }
        let mut promoted_bottom = false;
        for (input, value) in &mut solver.inputs {
            if value.is_bottom() {
                value.join(CallableValuePossibilities::ceiling(input.contract));
                promoted_bottom = true;
            }
        }
        if promoted_bottom {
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
        inputs: solver.inputs,
    })
}
