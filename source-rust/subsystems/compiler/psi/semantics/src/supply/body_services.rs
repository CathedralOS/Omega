//! Derive conservative body reach independently of a named machine's authored
//! ceiling. Known bodies compose through their actual invocation edges; an
//! unresolved code value contributes its complete retained callable contract.

use crate::callable_values::{CallableInvocationTarget, CallableValueProgram, CallableValueView};
use semantic_vocabulary::{MachineId, ServiceId};
use terminal_psi::{ExternalReach, ServiceDeclaration, TerminalModule};

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodyServiceReaches {
    machines: Vec<MachineId>,
    row_offsets: Vec<usize>,
    row_services: Vec<ServiceId>,
}

fn machine_position(machines: &[MachineId], machine: MachineId) -> Option<usize> {
    if let Some(slot) = machine
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && machines.get(slot) == Some(&machine)
    {
        return Some(slot);
    }
    machines.binary_search(&machine).ok()
}

impl BodyServiceReaches {
    pub fn get(&self, machine: MachineId) -> Result<&[ServiceId]> {
        let position = machine_position(&self.machines, machine)
            .ok_or("body service summary has no such machine")?;
        if self.row_services.is_empty() {
            return Ok(&[]);
        }
        Ok(&self.row_services[self.row_offsets[position]..self.row_offsets[position + 1]])
    }
}

#[cfg(test)]
pub(crate) fn body_service_reaches(
    module: &TerminalModule,
    implementations: &[crate::callable_values::CallableBoundaryImplementation],
) -> std::result::Result<BodyServiceReaches, String> {
    body_service_reaches_with(module, implementations, || {
        crate::callable_values::terminal_callable_values(module)
    })
}

/// The service reach of each body over the shared analyses' callable
/// values, so a caller that already asked for them does not build them
/// again.
pub fn body_service_reaches_in(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
    implementations: &[crate::callable_values::CallableBoundaryImplementation],
) -> std::result::Result<BodyServiceReaches, String> {
    let module = analyses.module();
    body_service_reaches_with(module, implementations, || {
        analyses
            .callable_values()
            .map_err(|error| error.clone().in_module(module))
    })
}

/// A program the summary reads, whether the caller owns it or shares it.
trait ServiceProgram {
    fn values(&self) -> CallableValueView<'_>;
}

impl ServiceProgram for CallableValueProgram<'_> {
    fn values(&self) -> CallableValueView<'_> {
        self.view()
    }
}

impl ServiceProgram for CallableValueView<'_> {
    fn values(&self) -> CallableValueView<'_> {
        *self
    }
}

/// Each service owns a range in one pool of resolved parent slots.
struct ServiceParents<'module> {
    services: &'module [ServiceDeclaration],
    offsets: Vec<usize>,
    slots: Vec<usize>,
}

impl<'module> ServiceParents<'module> {
    fn new(services: &'module [ServiceDeclaration]) -> Result<Self> {
        let edge_count = services.iter().map(|service| service.parents.len()).sum();
        let mut graph = Self {
            services,
            offsets: Vec::new(),
            slots: Vec::with_capacity(edge_count),
        };
        if edge_count == 0 {
            return Ok(graph);
        }
        graph.offsets.reserve_exact(services.len() + 1);
        graph.offsets.push(0);
        let mut parents_first = true;
        for (slot, service) in services.iter().enumerate() {
            if service.parents.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Err("body service inheritance repeats or reorders a parent");
            }
            for &parent in &service.parents {
                let parent_slot = graph.position(parent)?;
                parents_first &= parent_slot < slot;
                graph.slots.push(parent_slot);
            }
            graph.offsets.push(graph.slots.len());
        }
        // Strictly decreasing slots already prove that every path ends.
        if !parents_first {
            graph.check_cycles()?;
        }
        Ok(graph)
    }

    fn position(&self, service: ServiceId) -> Result<usize> {
        if let Some(slot) = service
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && self.services.get(slot).is_some_and(|row| row.id == service)
        {
            return Ok(slot);
        }
        self.services
            .binary_search_by_key(&service, |row| row.id)
            .map_err(|_| "body service row names an absent service")
    }

    fn parents(&self, slot: usize) -> &[usize] {
        if self.slots.is_empty() {
            return &[];
        }
        &self.slots[self.offsets[slot]..self.offsets[slot + 1]]
    }

    fn validate_row(&self, row: &[ServiceId]) -> Result<()> {
        // Every parent search relies on the entire row being canonical.
        if row.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("body service contract row is not canonical");
        }
        for &service in row {
            let slot = self.position(service)?;
            for &parent in self.parents(slot) {
                let parent_id = self.services[parent].id;
                if row.get(parent) != Some(&parent_id) && row.binary_search(&parent_id).is_err() {
                    return Err("body service contract row omits an inherited parent");
                }
            }
        }
        Ok(())
    }

    // Retain a cursor per active service. Pending siblings stay in the pool.
    fn check_cycles(&self) -> Result<()> {
        #[derive(Clone, Copy, PartialEq)]
        enum Visit {
            Unseen,
            Active,
            Done,
        }

        let mut visits = vec![Visit::Unseen; self.services.len()];
        let mut stack = Vec::new();
        for root in 0..self.services.len() {
            if visits[root] != Visit::Unseen {
                continue;
            }
            visits[root] = Visit::Active;
            stack.push((root, self.parents(root).iter()));
            while let Some((slot, parents)) = stack.last_mut() {
                let Some(&parent) = parents.next() else {
                    visits[*slot] = Visit::Done;
                    stack.pop();
                    continue;
                };
                match visits[parent] {
                    Visit::Active => return Err("body service inheritance has a cycle"),
                    Visit::Done => {}
                    Visit::Unseen => {
                        visits[parent] = Visit::Active;
                        stack.push((parent, self.parents(parent).iter()));
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct ServiceClosure {
    generation: u32,
    marks: Vec<u32>,
    pending: Vec<usize>,
    #[cfg(test)]
    reached: Vec<ServiceId>,
}

impl ServiceClosure {
    fn expand_into_bits(
        &mut self,
        graph: &ServiceParents<'_>,
        start: usize,
        target_bits: &mut [u64],
    ) {
        target_bits[start / 64] |= 1u64 << (start % 64);
        if graph.parents(start).is_empty() {
            return;
        }
        self.marks.resize(graph.services.len(), 0);
        if self.generation == u32::MAX {
            self.marks.fill(0);
            self.generation = 1;
        } else {
            self.generation += 1;
        }
        self.marks[start] = self.generation;
        self.pending.push(start);
        while let Some(slot) = self.pending.pop() {
            target_bits[slot / 64] |= 1u64 << (slot % 64);
            for &parent in graph.parents(slot) {
                // Mark on discovery so a shared parent occupies one slot.
                if self.marks[parent] != self.generation {
                    self.marks[parent] = self.generation;
                    self.pending.push(parent);
                }
            }
        }
    }

    #[cfg(test)]
    fn expand<'a>(&'a mut self, graph: &'a ServiceParents<'_>, start: usize) -> &'a [ServiceId] {
        if graph.parents(start).is_empty() {
            return std::slice::from_ref(&graph.services[start].id);
        }
        self.marks.resize(graph.services.len(), 0);
        if self.generation == u32::MAX {
            self.marks.fill(0);
            self.generation = 1;
        } else {
            self.generation += 1;
        }
        self.reached.clear();
        self.marks[start] = self.generation;
        self.pending.push(start);
        while let Some(slot) = self.pending.pop() {
            self.reached.push(graph.services[slot].id);
            for &parent in graph.parents(slot) {
                // Mark on discovery so a shared parent occupies one slot.
                if self.marks[parent] != self.generation {
                    self.marks[parent] = self.generation;
                    self.pending.push(parent);
                }
            }
        }
        if !self.reached.is_sorted() {
            self.reached.sort_unstable();
        }
        &self.reached
    }
}

fn set_service_bits(
    service_parents: &ServiceParents<'_>,
    target_bits: &mut [u64],
    services: &[ServiceId],
) -> Result<()> {
    for &service in services {
        let slot = service_parents.position(service)?;
        target_bits[slot / 64] |= 1u64 << (slot % 64);
    }
    Ok(())
}

fn materialize_service_reaches_csr(
    machines: Vec<MachineId>,
    services: &[ServiceDeclaration],
    bitsets: &[u64],
    word_count: usize,
) -> BodyServiceReaches {
    let total_services: usize = bitsets.iter().map(|word| word.count_ones() as usize).sum();
    if total_services == 0 {
        return BodyServiceReaches {
            machines,
            row_offsets: Vec::new(),
            row_services: Vec::new(),
        };
    }
    let mut row_offsets = Vec::with_capacity(machines.len() + 1);
    let mut row_services = Vec::with_capacity(total_services);
    row_offsets.push(0);
    for machine_slot in 0..machines.len() {
        let row_start = machine_slot * word_count;
        for word_offset in 0..word_count {
            let mut word = bitsets[row_start + word_offset];
            let base_slot = word_offset * 64;
            while word != 0 {
                let bit_index = word.trailing_zeros() as usize;
                word &= word - 1;
                row_services.push(services[base_slot + bit_index].id);
            }
        }
        row_offsets.push(row_services.len());
    }
    BodyServiceReaches {
        machines,
        row_offsets,
        row_services,
    }
}

/// The program is requested only after the module's service rows pass their
/// checks, so a refusal names the same first defect on either path.
fn body_service_reaches_with<Program: ServiceProgram>(
    module: &TerminalModule,
    implementations: &[crate::callable_values::CallableBoundaryImplementation],
    program: impl FnOnce() -> std::result::Result<Program, String>,
) -> std::result::Result<BodyServiceReaches, String> {
    let mut installed = Vec::with_capacity(implementations.len());
    for implementation in implementations {
        if module.boundary_machine(implementation.boundary).is_none()
            || module.machine(implementation.machine).is_none()
        {
            return Err("body service reach has ambiguous or absent provider bindings".into());
        }
        installed.push((implementation.boundary, implementation.machine));
    }
    if installed.len() > 1 {
        if !installed.is_sorted_by_key(|(boundary, _)| *boundary) {
            installed.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        if installed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("body service reach has ambiguous or absent provider bindings".into());
        }
    }

    if module
        .machines
        .windows(2)
        .any(|rows| rows[0].id >= rows[1].id)
        || module
            .interfaces
            .services
            .windows(2)
            .any(|rows| rows[0].id >= rows[1].id)
    {
        return Err(
            "body service summary requires canonical machine and service coordinates".into(),
        );
    }
    let machines = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    let callee_position = |machine| {
        machine_position(&machines, machine).ok_or("body service edge names an absent machine")
    };
    let service_parents = ServiceParents::new(&module.interfaces.services)?;
    for boundary in &module.interfaces.boundary_machines {
        service_parents.validate_row(&boundary.published_service_ceiling)?;
    }
    for contract in &module.execution.callables.contracts {
        service_parents.validate_row(&contract.envelope.service_reach)?;
    }
    let program = program()?;
    let program = program.values();
    let word_count = module.interfaces.services.len().div_ceil(64);
    let mut bitsets = vec![0u64; machines.len() * word_count];
    let mut callers = ServiceCallers::new(machines.len());
    let mut closure = ServiceClosure::default();
    for (position, machine) in module.machines.iter().enumerate() {
        let row_start = position * word_count;
        let row_end = row_start + word_count;
        for operation in machine.operations() {
            let required = crate::storage::native_borrows::required_services(module, operation)?;
            set_service_bits(
                &service_parents,
                &mut bitsets[row_start..row_end],
                &required,
            )?;
        }
        let body = program.body(machine.id)?;
        if let Some(reason) = body
            .invocations
            .iter()
            .find_map(|row| row.value.as_ref().err())
        {
            return Err((*reason).to_owned());
        }
        for row in &body.invocations {
            let invocation = row.value.as_ref().map_err(|reason| *reason)?;
            program.validate_occurrence(machine.id, invocation)?;
            match invocation.target {
                CallableInvocationTarget::Machine(callee) => {
                    program.validate_actuals(machine.id, callee, invocation)?;
                    callers.record(position, callee_position(callee)?);
                }
                CallableInvocationTarget::Value(_, contract) => {
                    let contract = module
                        .execution
                        .callables
                        .contract(contract)
                        .ok_or("body service invocation names a missing callable contract")?;
                    set_service_bits(
                        &service_parents,
                        &mut bitsets[row_start..row_end],
                        &contract.envelope.service_reach,
                    )?;
                }
                CallableInvocationTarget::Opaque => {
                    let boundary = invocation
                        .boundary
                        .and_then(|id| module.boundary_machine(id))
                        .ok_or("body service invocation has opaque code without a retained boundary contract")?;
                    if boundary.scalar_parameters.len() != invocation.scalar_arguments.len()
                        || boundary.structural_parameters.len()
                            != invocation.structural_arguments.len()
                        || !boundary
                            .scalar_parameters
                            .iter()
                            .zip(&invocation.scalar_arguments)
                            .all(|(expected, actual)| body.scalar_type(*actual) == Some(*expected))
                        || !boundary
                            .structural_parameters
                            .iter()
                            .zip(&invocation.structural_actual_types)
                            .all(|(expected, actual)| {
                                program.structural_actual_matches(
                                    *actual,
                                    (expected.structural_type, expected.access),
                                )
                            })
                    {
                        return Err(
                            "body service boundary actuals disagree with its complete formal telescope".into(),
                        );
                    }
                    if boundary.service_reach_is_installation_bound
                        && let Ok(index) =
                            installed.binary_search_by_key(&boundary.id, |(id, _)| *id)
                    {
                        callers.record(position, callee_position(installed[index].1)?);
                    } else {
                        set_service_bits(
                            &service_parents,
                            &mut bitsets[row_start..row_end],
                            &boundary.published_service_ceiling,
                        )?;
                    }
                }
            }
        }
        // Operation external reach also surfaces instruction services that are
        // not expressed as calls in the scalar graph.
        for operation in machine.operations() {
            if let Some(ExternalReach::InstructionService(Some(service))) =
                operation.kind.external_reach()
            {
                let start = service_parents.position(service)?;
                closure.expand_into_bits(&service_parents, start, &mut bitsets[row_start..row_end]);
            }
        }
    }
    callers.propagate_bitsets(&mut bitsets, word_count);
    Ok(materialize_service_reaches_csr(
        machines,
        &module.interfaces.services,
        &bitsets,
        word_count,
    ))
}

// The reverse edges share a single pool. Both the edge chain and the
// pending queue use one-based handles, so zeroed slots start empty.
#[derive(Clone, Copy, Default)]
struct CallerSlot {
    first_caller: usize,
    next_pending: usize,
}

struct CallerLink {
    caller: usize,
    previous: usize,
}

/// Reverse calls over dense machine positions. Record the edges that carry
/// service requirements, then propagate the initial rows to their callers.
#[derive(Default)]
pub struct ServiceCallers {
    machine_count: usize,
    slots: Box<[CallerSlot]>,
    links: Vec<CallerLink>,
    first_pending: usize,
    last_pending: usize,
}

impl ServiceCallers {
    pub fn new(machine_count: usize) -> Self {
        Self {
            machine_count,
            ..Self::default()
        }
    }

    /// Both positions must be below the machine count. Grouping edges by
    /// caller coalesces repeated calls to the same callee.
    pub fn record(&mut self, caller: usize, callee: usize) {
        if caller == callee {
            return;
        }
        if self.slots.is_empty() {
            self.slots = vec![CallerSlot::default(); self.machine_count].into_boxed_slice();
        }
        let previous = self.slots[callee].first_caller;
        if previous == 0 {
            // Discover the initial work here, without scanning every machine.
            self.enqueue(callee);
        } else if self.links[previous - 1].caller == caller {
            // Each caller's invocations are recorded together.
            return;
        }
        self.links.push(CallerLink { caller, previous });
        self.slots[callee].first_caller = self.links.len();
    }

    fn enqueue(&mut self, slot: usize) {
        let handle = slot + 1;
        // Only the tail is queued without a successor.
        if self.last_pending == handle || self.slots[slot].next_pending != 0 {
            return;
        }
        if self.last_pending == 0 {
            self.first_pending = handle;
        } else {
            self.slots[self.last_pending - 1].next_pending = handle;
        }
        self.last_pending = handle;
    }

    fn pop(&mut self) -> Option<usize> {
        let slot = self.first_pending.checked_sub(1)?;
        self.first_pending = std::mem::take(&mut self.slots[slot].next_pending);
        if self.first_pending == 0 {
            self.last_pending = 0;
        }
        Some(slot)
    }

    /// Propagate dense fixed-width service bitsets from callees to callers.
    /// Matches Omega `propagate_body_service_reaches` on the single-word fast path.
    pub fn propagate_bitsets(mut self, bitsets: &mut [u64], word_count: usize) {
        if word_count == 0 {
            return;
        }
        if word_count == 1 {
            while let Some(callee) = self.pop() {
                let callee_mask = bitsets[callee];
                if callee_mask == 0 {
                    continue;
                }
                let mut link = self.slots[callee].first_caller;
                while let Some(link_index) = link.checked_sub(1) {
                    let CallerLink { caller, previous } = self.links[link_index];
                    link = previous;
                    let merged = bitsets[caller] | callee_mask;
                    if merged != bitsets[caller] {
                        bitsets[caller] = merged;
                        if self.slots[caller].first_caller != 0 {
                            self.enqueue(caller);
                        }
                    }
                }
            }
            return;
        }
        while let Some(callee) = self.pop() {
            let callee_start = callee * word_count;
            if bitsets[callee_start..callee_start + word_count]
                .iter()
                .all(|&word| word == 0)
            {
                continue;
            }
            let mut link = self.slots[callee].first_caller;
            while let Some(link_index) = link.checked_sub(1) {
                let CallerLink { caller, previous } = self.links[link_index];
                link = previous;
                let caller_start = caller * word_count;
                let mut changed = false;
                for word_offset in 0..word_count {
                    let callee_word = bitsets[callee_start + word_offset];
                    let merged = bitsets[caller_start + word_offset] | callee_word;
                    if merged != bitsets[caller_start + word_offset] {
                        bitsets[caller_start + word_offset] = merged;
                        changed = true;
                    }
                }
                if changed && self.slots[caller].first_caller != 0 {
                    self.enqueue(caller);
                }
            }
        }
    }

    /// Rows must be sorted, duplicate-free and indexed by the same positions.
    pub fn propagate(mut self, rows: &mut [Vec<ServiceId>]) {
        while let Some(callee) = self.pop() {
            if rows[callee].is_empty() {
                continue;
            }
            let mut link = self.slots[callee].first_caller;
            while let Some(index) = link.checked_sub(1) {
                let CallerLink { caller, previous } = self.links[index];
                link = previous;
                let changed = if caller < callee {
                    let (left, right) = rows.split_at_mut(callee);
                    union_sorted_services(&mut left[caller], &right[0])
                } else {
                    let (left, right) = rows.split_at_mut(caller);
                    union_sorted_services(&mut right[0], &left[callee])
                };
                if changed && self.slots[caller].first_caller != 0 {
                    self.enqueue(caller);
                }
            }
        }
    }
}

// Both rows are canonical. Count only absent IDs before growing the
// destination, then merge from the back until the unread prefix is in place.
pub(crate) fn union_sorted_services(target: &mut Vec<ServiceId>, source: &[ServiceId]) -> bool {
    let Some(&first) = source.first() else {
        return false;
    };
    if target.last().is_none_or(|&last| last < first) {
        target.extend_from_slice(source);
        return true;
    }

    let mut target_index = 0;
    let mut missing = 0;
    for (source_index, &service) in source.iter().enumerate() {
        while target_index < target.len() && target[target_index] < service {
            target_index += 1;
        }
        if target_index == target.len() {
            if missing == 0 {
                target.extend_from_slice(&source[source_index..]);
                return true;
            }
            missing += source.len() - source_index;
            break;
        }
        if target[target_index] == service {
            target_index += 1;
        } else {
            missing += 1;
        }
    }
    if missing == 0 {
        return false;
    }

    let mut target_end = target.len();
    let mut source_end = source.len();
    let mut output_end = target_end + missing;
    target.resize(output_end, first);
    while output_end > target_end {
        let service = source[source_end - 1];
        output_end -= 1;
        if target_end > 0 && target[target_end - 1] > service {
            target_end -= 1;
            target[output_end] = target[target_end];
        } else {
            if target_end > 0 && target[target_end - 1] == service {
                target_end -= 1;
            }
            source_end -= 1;
            target[output_end] = service;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn service(id: u64, parents: &[u64]) -> ServiceDeclaration {
        ServiceDeclaration {
            id: ServiceId::new(id).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(id as u32),
            parents: parents
                .iter()
                .map(|&parent| ServiceId::new(parent).unwrap())
                .collect(),
        }
    }

    #[test]
    fn service_union_reuses_capacity_for_every_pair_of_small_sets() {
        let rows: [Vec<_>; 16] = std::array::from_fn(|mask| {
            (0..4u64)
                .filter(|bit| mask & (1usize << bit) != 0)
                .map(|bit| ServiceId::new(10 * (bit + 1)).unwrap())
                .collect()
        });
        let mut services = Vec::with_capacity(4);
        let allocation = services.as_ptr();
        for (destination, initial) in rows.iter().enumerate() {
            for (source, additions) in rows.iter().enumerate() {
                services.clear();
                services.extend_from_slice(initial);
                let changed = union_sorted_services(&mut services, additions);
                assert_eq!(changed, source & !destination != 0);
                assert_eq!(services, rows[destination | source]);
                assert_eq!(services.as_ptr(), allocation);
            }
        }
    }

    #[test]
    fn machine_lookup_checks_identity_at_the_dense_slot() {
        let [first, second, third] = [1, 2, 3].map(|id| MachineId::new(id).unwrap());
        assert_eq!(machine_position(&[first, second, third], second), Some(1));
        assert_eq!(machine_position(&[second, third], second), Some(0));
        assert_eq!(machine_position(&[second, third], first), None);
        assert_eq!(machine_position(&[], first), None);
    }

    #[test]
    fn contract_row_checks_order_before_parent_membership() {
        let services = [
            service(10, &[]),
            service(20, &[10]),
            service(30, &[]),
            service(40, &[30]),
        ];
        let graph = ServiceParents::new(&services).unwrap();
        let [first, second, third, fourth] = services.each_ref().map(|service| service.id);
        let absent = ServiceId::new(99).unwrap();
        let unordered = Err("body service contract row is not canonical");
        assert_eq!(graph.validate_row(&[second, third, first]), unordered);
        assert_eq!(graph.validate_row(&[absent, absent]), unordered);
        assert_eq!(
            graph.validate_row(&[absent]),
            Err("body service row names an absent service")
        );
        assert_eq!(graph.validate_row(&[first, second]), Ok(()));
        assert_eq!(graph.validate_row(&[third, fourth]), Ok(()));
        assert_eq!(
            graph.validate_row(&[first, second, fourth]),
            Err("body service contract row omits an inherited parent")
        );
    }

    #[test]
    fn shared_parents_preserve_sparse_service_ids_across_generations() {
        let services = [
            service(10, &[]),
            service(20, &[]),
            service(30, &[]),
            service(40, &[]),
            service(50, &[]),
            service(60, &[10, 20, 30, 40, 50]),
            service(70, &[10, 20, 30, 60]),
        ];
        let graph = ServiceParents::new(&services).unwrap();
        let mut closure = ServiceClosure::default();
        let ids = services.each_ref().map(|service| service.id);
        assert_eq!(closure.expand(&graph, 0), &ids[..1]);
        assert!(closure.marks.is_empty());
        assert_eq!(closure.expand(&graph, 6), &ids);
        closure.generation = u32::MAX;
        assert_eq!(closure.expand(&graph, 5), &ids[..6]);
        assert_eq!(closure.expand(&graph, 6), &ids);
    }

    #[test]
    fn dense_inheritance_distinguishes_shared_parents_from_a_cycle() {
        let ids: [u64; 20] = std::array::from_fn(|slot| slot as u64 + 1);
        let mut services: [_; 20] = std::array::from_fn(|slot| {
            let parents = if slot == 0 { &ids[1..] } else { &ids[1..slot] };
            service(ids[slot], parents)
        });
        let graph = ServiceParents::new(&services).unwrap();
        assert_eq!(graph.slots.len(), 190);
        let root = services[0].id;
        services[1].parents.push(root);
        assert_eq!(
            ServiceParents::new(&services).err(),
            Some("body service inheritance has a cycle")
        );
    }

    #[test]
    fn ordered_inheritance_still_checks_every_parent() {
        let mut services: [_; 65] = std::array::from_fn(|slot| {
            if slot == 0 {
                service(1, &[])
            } else {
                service(slot as u64 + 1, &[slot as u64])
            }
        });
        let graph = ServiceParents::new(&services).unwrap();
        let ids = services.each_ref().map(|service| service.id);
        assert_eq!(graph.validate_row(&ids), Ok(()));
        assert_eq!(
            ServiceParents::new(&services[1..]).err(),
            Some("body service row names an absent service")
        );
        services[64].parents.push(ids[64]);
        assert_eq!(
            ServiceParents::new(&services).err(),
            Some("body service inheritance has a cycle")
        );
    }

    #[test]
    fn cycle_through_a_parent_with_a_pending_sibling_is_rejected() {
        let services = [service(1, &[2, 3]), service(2, &[1]), service(3, &[])];
        assert_eq!(
            ServiceParents::new(&services).err(),
            Some("body service inheritance has a cycle")
        );
    }

    #[test]
    fn service_reach_crosses_sixty_five_calls() {
        let mut rows = vec![Vec::new(); 66];
        let mut callers = ServiceCallers::new(rows.len());
        for caller in 0..65 {
            callers.record(caller, caller + 1);
        }
        let service = ServiceId::new(37).unwrap();
        rows[65].push(service);
        callers.propagate(&mut rows);
        assert!(rows.iter().all(|row| row.as_slice() == [service]));
    }

    #[test]
    fn sparse_calls_share_links_and_revisit_initially_empty_rows() {
        let mut callers = ServiceCallers::new(1025);
        callers.record(0, 0);
        assert!(callers.slots.is_empty());
        callers.record(0, 512);
        callers.record(0, 512);
        callers.record(512, 1024);
        assert_eq!(callers.links.len(), 2);

        let service = ServiceId::new(8).unwrap();
        let mut rows = vec![Vec::new(); 1025];
        rows[1024].push(service);
        callers.propagate(&mut rows);
        for (slot, row) in rows.iter().enumerate() {
            if matches!(slot, 0 | 512 | 1024) {
                assert_eq!(row.as_slice(), &[service]);
            } else {
                assert!(row.is_empty());
            }
        }
    }

    #[test]
    fn revisiting_callers_reaches_all_services_on_three_machine_graphs() {
        let edges = [(0, 1), (1, 2), (2, 0), (1, 0), (2, 1), (0, 2)];
        let services = [1, 2, 3].map(|id| ServiceId::new(id).unwrap());
        for graph in 0u8..64 {
            for seeds in 0u8..8 {
                let mut callers = ServiceCallers::new(3);
                for (bit, (caller, callee)) in edges.iter().copied().enumerate() {
                    if graph & (1 << bit) != 0 {
                        callers.record(caller, callee);
                    }
                }
                let mut expected = [0u8; 3];
                let mut rows = [Vec::new(), Vec::new(), Vec::new()];
                for (slot, service) in services.iter().copied().enumerate() {
                    if seeds & (1 << slot) != 0 {
                        rows[slot].push(service);
                        expected[slot] = 1 << slot;
                    }
                }
                // Two hops suffice for every simple path on three machines.
                for _ in 0..2 {
                    let previous = expected;
                    for (bit, (caller, callee)) in edges.iter().copied().enumerate() {
                        if graph & (1 << bit) != 0 {
                            expected[caller] |= previous[callee];
                        }
                    }
                }
                callers.propagate(&mut rows);
                for (slot, row) in rows.iter().enumerate() {
                    let expected_row = services.iter().enumerate().filter_map(|(bit, service)| {
                        (expected[slot] & (1 << bit) != 0).then_some(service)
                    });
                    assert!(
                        row.iter().eq(expected_row),
                        "graph {graph}, seeds {seeds}, slot {slot}"
                    );
                }
            }
        }
    }

    #[test]
    fn bitset_propagation_and_csr_materialization_cover_multi_word_service_rosters() {
        let services: Vec<ServiceDeclaration> =
            (1..=70u64).map(|id| service(id * 10, &[])).collect();
        let machines: Vec<MachineId> = (1..=4u64).map(|id| MachineId::new(id).unwrap()).collect();
        let word_count = services.len().div_ceil(64);
        assert_eq!(word_count, 2);
        let mut bitsets = vec![0u64; machines.len() * word_count];
        // Machine 2 requires service slot 3 (id 40) and slot 68 (id 690).
        bitsets[2 * word_count] |= 1u64 << 3;
        bitsets[2 * word_count + 1] |= 1u64 << 4;
        // Machine 1 requires service slot 0 (id 10); cycle 0 -> 1 -> 2 -> 0; machine 3 isolated.
        bitsets[word_count] |= 1u64;
        let mut callers = ServiceCallers::new(machines.len());
        callers.record(0, 1);
        callers.record(1, 2);
        callers.record(2, 0);
        callers.propagate_bitsets(&mut bitsets, word_count);

        let reaches =
            materialize_service_reaches_csr(machines.clone(), &services, &bitsets, word_count);
        let expected = [services[0].id, services[3].id, services[68].id];
        assert_eq!(reaches.get(machines[0]), Ok(expected.as_slice()));
        assert_eq!(reaches.get(machines[1]), Ok(expected.as_slice()));
        assert_eq!(reaches.get(machines[2]), Ok(expected.as_slice()));
        assert_eq!(reaches.get(machines[3]), Ok([].as_slice()));
    }
}
