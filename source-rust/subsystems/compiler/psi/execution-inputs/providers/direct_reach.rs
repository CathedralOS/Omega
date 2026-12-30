// Shared target-independent CSR summary for direct-edge provider closure,
// dependency reachability, body-service bitset propagation, and local or
// parameter-forwarded `CallMachine` resolution.
//
// `ProviderReach` owns one `DirectModuleCache` and populates each reached
// machine lazily at most once, so `logical_reach::try_direct_close_roots`,
// `dependency_reach::try_direct_collect_reach_and_services`, and
// `CallableServiceTable` all read the same scanned CFG, direct call edges,
// native-borrow authorities, and service bitsets without rescanning
// `TerminalMachine` bodies. On any opaque/dynamic construct (struct-stored
// callables, `OwnedActivation::Step*`, package-opened descriptor widening,
// malformed contracts, or missing targets), every entry point returns `None`
// so callers fail closed to the exact `DescriptorMachine` / `BoundaryCallReach`
// solver.

use semantic_vocabulary::dependency_reach::UnsafeAtom;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CallableContractId, InvocationSite, MachineDescriptorId, MachineId,
    OperationId, ScalarType, ServiceId, TargetMachineCallable as Callable, ValueId,
};
use terminal_psi::{
    BoundaryMachineDeclaration, CheckedBoundaryExecution, ExternalReach, OperationKind,
    ServiceDeclaration, TerminalMachine, TerminalModule,
};
use terminal_semantics::callable_values::CallableInvocationSite;
use terminal_semantics::descriptor_results::FlatIdMap;

/// CSR parent graph for service declarations: `csr[..services.len() + 1]` holds
/// offsets relative to the slots section and `csr[services.len() + 1..]` holds
/// parent slot indices. Empty when zero services declare parents.
pub(crate) struct DirectServiceParents<'module> {
    services: &'module [ServiceDeclaration],
    csr: Box<[usize]>,
}

impl<'module> DirectServiceParents<'module> {
    pub(crate) fn new(services: &'module [ServiceDeclaration]) -> Option<Self> {
        let edge_count: usize = services.iter().map(|service| service.parents.len()).sum();
        if edge_count == 0 {
            return Some(Self {
                services,
                csr: Box::new([]),
            });
        }
        let header_len = services.len() + 1;
        let mut csr = Vec::with_capacity(header_len + edge_count);
        csr.resize(header_len, 0);
        let mut parents_first = true;
        for (slot, service) in services.iter().enumerate() {
            if service.parents.windows(2).any(|pair| pair[0] >= pair[1]) {
                return None;
            }
            for &parent in &service.parents {
                let parent_slot = service_position(services, parent)?;
                parents_first &= parent_slot < slot;
                csr.push(parent_slot);
            }
            csr[slot + 1] = csr.len() - header_len;
        }
        let graph = Self {
            services,
            csr: csr.into_boxed_slice(),
        };
        if !parents_first && !graph.check_acyclic() {
            return None;
        }
        Some(graph)
    }

    #[inline]
    pub(crate) fn position(&self, service: ServiceId) -> Option<usize> {
        service_position(self.services, service)
    }

    #[inline]
    pub(crate) fn parents(&self, slot: usize) -> &[usize] {
        if self.csr.is_empty() {
            return &[];
        }
        let base = self.services.len() + 1;
        &self.csr[base + self.csr[slot]..base + self.csr[slot + 1]]
    }

    pub(crate) fn validate_row(&self, row: &[ServiceId]) -> bool {
        if row.windows(2).any(|pair| pair[0] >= pair[1]) {
            return false;
        }
        for &service in row {
            let Some(slot) = self.position(service) else {
                return false;
            };
            for &parent in self.parents(slot) {
                let parent_id = self.services[parent].id;
                if row.get(parent) != Some(&parent_id) && row.binary_search(&parent_id).is_err() {
                    return false;
                }
            }
        }
        true
    }

    fn check_acyclic(&self) -> bool {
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
            stack.push((root, 0usize));
            while let Some((slot, next_parent)) = stack.last_mut() {
                let parents = self.parents(*slot);
                if *next_parent >= parents.len() {
                    visits[*slot] = Visit::Done;
                    stack.pop();
                    continue;
                }
                let parent = parents[*next_parent];
                *next_parent += 1;
                match visits[parent] {
                    Visit::Active => return false,
                    Visit::Done => {}
                    Visit::Unseen => {
                        visits[parent] = Visit::Active;
                        stack.push((parent, 0));
                    }
                }
            }
        }
        true
    }
}

#[inline]
fn service_position(services: &[ServiceDeclaration], service: ServiceId) -> Option<usize> {
    if let Some(slot) = service
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && services.get(slot).is_some_and(|row| row.id == service)
    {
        return Some(slot);
    }
    services.binary_search_by_key(&service, |row| row.id).ok()
}

#[inline]
pub(crate) fn machine_position_in(machines: &[TerminalMachine], id: MachineId) -> Option<usize> {
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && machines.get(slot).is_some_and(|row| row.id == id)
    {
        return Some(slot);
    }
    machines.binary_search_by_key(&id, |row| row.id).ok()
}

#[inline]
pub(crate) fn boundary_position_in(
    boundaries: &[BoundaryMachineDeclaration],
    id: BoundaryMachineId,
) -> Option<usize> {
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && boundaries.get(slot).is_some_and(|row| row.id == id)
    {
        return Some(slot);
    }
    boundaries.binary_search_by_key(&id, |row| row.id).ok()
}

#[inline]
fn is_step_owned_activation(boundary: &BoundaryMachineDeclaration) -> bool {
    matches!(
        boundary
            .declaration
            .as_ref()
            .map(|declaration| declaration.execution),
        Some(CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::StepFixed
                | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
        ))
    )
}

#[inline]
const fn unsafe_atom_slot_index(atom: UnsafeAtom) -> usize {
    match atom {
        UnsafeAtom::RawMemoryRead => 0,
        UnsafeAtom::RawMemoryWrite => 1,
        UnsafeAtom::BorrowMutabilityUpgrade => 2,
        UnsafeAtom::ForeignCodeExecution => 3,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum SimpleCallableSource {
    Descriptor(MachineDescriptorId),
    FormalParam(u16),
}

#[derive(Clone)]
pub(crate) struct CallableArgBinding {
    pub(crate) param_index: u16,
    pub(crate) sources: Box<[SimpleCallableSource]>,
}

pub(crate) struct DirectMachineCall {
    pub(crate) site: CallableInvocationSite,
    pub(crate) callee_pos: usize,
    pub(crate) reachable: bool,
    pub(crate) callable_args: Box<[CallableArgBinding]>,
}

pub(crate) struct DirectBoundaryCall {
    pub(crate) site: CallableInvocationSite,
    pub(crate) boundary_id: BoundaryMachineId,
    pub(crate) boundary_slot: usize,
    pub(crate) operation_id: Option<OperationId>,
    pub(crate) reachable: bool,
    pub(crate) callable_args: Box<[CallableArgBinding]>,
}

pub(crate) struct DirectCallMachineSite {
    pub(crate) operation_id: OperationId,
    pub(crate) contract: CallableContractId,
    pub(crate) scalar_arg_count: u32,
    pub(crate) structural_arg_count: u32,
    pub(crate) callee_sources: Box<[SimpleCallableSource]>,
    pub(crate) callable_args: Box<[CallableArgBinding]>,
}

pub(crate) struct MachineDirectRow {
    pub(crate) machine_calls: Box<[DirectMachineCall]>,
    pub(crate) boundary_calls: Box<[DirectBoundaryCall]>,
    pub(crate) call_machines: Box<[DirectCallMachineSite]>,
    pub(crate) local_service_bits: Box<[u64]>,
    pub(crate) native_authorities: Box<[(&'static str, &'static [UnsafeAtom])]>,
}

enum ScannedRow {
    Pending,
    Ready(MachineDirectRow),
    Unsupported,
}

struct DirectScanScratch {
    block_queue: Vec<usize>,
    block_epoch: Vec<u32>,
    epoch: u32,
    block_index_pairs: Vec<(BlockId, usize)>,
    service_marks: Vec<u32>,
    service_gen: u32,
    service_stack: Vec<usize>,
}

impl DirectScanScratch {
    fn new(service_count: usize) -> Self {
        Self {
            block_queue: Vec::new(),
            block_epoch: Vec::new(),
            epoch: 0,
            block_index_pairs: Vec::new(),
            service_marks: vec![0u32; service_count],
            service_gen: 0,
            service_stack: Vec::new(),
        }
    }
}

struct DirectModuleMeta<'module> {
    service_parents: DirectServiceParents<'module>,
    service_word_count: usize,
    machine_has_callable_param: Box<[bool]>,
    boundary_has_callable_param: Box<[bool]>,
    boundary_step_activation: Box<[bool]>,
    atom_service_slots: [Option<usize>; 4],
}

/// Immutable, pre-scanned, target-independent CSR summary of direct machine
/// calls, boundary calls, simple `CallMachine` sites, native-borrow
/// authorities, and local service bitsets for one `TerminalModule`.
///
/// Built once in parallel across `worker_budget` and shared read-only across
/// all concurrent target admissions without locks or redundant body scans.
pub struct SharedDirectModuleCache<'module> {
    meta: DirectModuleMeta<'module>,
    rows: Box<[ScannedRow]>,
}

impl<'module> SharedDirectModuleCache<'module> {
    pub fn new(module: &'module TerminalModule) -> Option<Self> {
        let meta = DirectModuleMeta::new(module)?;
        let machine_count = module.machines.len();
        let service_count = module.interfaces.services.len();
        let workers = worker_budget::current_workers().max(1);
        let rows: Vec<ScannedRow> = if machine_count < 64 || workers <= 1 {
            let mut scratch = DirectScanScratch::new(service_count);
            (0..machine_count)
                .map(
                    |machine_pos| match meta.scan_machine(module, machine_pos, &mut scratch) {
                        Some(row) => ScannedRow::Ready(row),
                        None => ScannedRow::Unsupported,
                    },
                )
                .collect()
        } else {
            use worker_budget::prelude::*;
            let chunk_size = machine_count.div_ceil(workers * 4).max(16);
            let chunk_count = machine_count.div_ceil(chunk_size);
            let scanned_chunks: Vec<Vec<ScannedRow>> = (0..chunk_count)
                .into_par_iter()
                .map(|chunk_index| {
                    let start = chunk_index * chunk_size;
                    let end = (start + chunk_size).min(machine_count);
                    let mut scratch = DirectScanScratch::new(service_count);
                    let mut local = Vec::with_capacity(end - start);
                    for machine_pos in start..end {
                        local.push(match meta.scan_machine(module, machine_pos, &mut scratch) {
                            Some(row) => ScannedRow::Ready(row),
                            None => ScannedRow::Unsupported,
                        });
                    }
                    local
                })
                .collect();
            let mut flat = Vec::with_capacity(machine_count);
            for chunk in scanned_chunks {
                flat.extend(chunk);
            }
            flat
        };
        Some(Self {
            meta,
            rows: rows.into_boxed_slice(),
        })
    }
}

pub(crate) enum DirectCacheAccess<'a, 'module> {
    Lazy(&'a mut DirectModuleCache<'module>),
    Shared(&'a SharedDirectModuleCache<'module>),
}

impl<'module> DirectCacheAccess<'_, 'module> {
    #[inline]
    pub(crate) fn service_word_count(&self) -> usize {
        match self {
            Self::Lazy(cache) => cache.meta.service_word_count,
            Self::Shared(cache) => cache.meta.service_word_count,
        }
    }

    #[inline]
    pub(crate) fn service_position(&self, service: ServiceId) -> Option<usize> {
        match self {
            Self::Lazy(cache) => cache.meta.service_parents.position(service),
            Self::Shared(cache) => cache.meta.service_parents.position(service),
        }
    }

    #[inline]
    pub(crate) fn is_step_activation(&self, boundary_slot: usize) -> bool {
        match self {
            Self::Lazy(cache) => cache.meta.boundary_step_activation[boundary_slot],
            Self::Shared(cache) => cache.meta.boundary_step_activation[boundary_slot],
        }
    }

    #[inline]
    pub(crate) fn machine_has_callable_param(&self, machine_pos: usize) -> bool {
        match self {
            Self::Lazy(cache) => cache.meta.machine_has_callable_param[machine_pos],
            Self::Shared(cache) => cache.meta.machine_has_callable_param[machine_pos],
        }
    }

    #[inline]
    pub(crate) fn row_if_ready(&self, machine_pos: usize) -> Option<&MachineDirectRow> {
        let rows = match self {
            Self::Lazy(cache) => &cache.rows,
            Self::Shared(cache) => &cache.rows,
        };
        match &rows[machine_pos] {
            ScannedRow::Ready(row) => Some(row),
            ScannedRow::Pending | ScannedRow::Unsupported => None,
        }
    }

    #[inline]
    pub(crate) fn ensure_machine(
        &mut self,
        module: &'module TerminalModule,
        machine_pos: usize,
    ) -> Option<()> {
        match self {
            Self::Lazy(cache) => cache.ensure_machine(module, machine_pos),
            Self::Shared(cache) => match cache.rows[machine_pos] {
                ScannedRow::Ready(_) => Some(()),
                ScannedRow::Pending | ScannedRow::Unsupported => None,
            },
        }
    }
}

/// Lazily populated, target-independent CSR summary of direct machine calls,
/// boundary calls, simple `CallMachine` sites, native-borrow authorities, and
/// local service bitsets for one immutable `TerminalModule`.
pub(crate) struct DirectModuleCache<'module> {
    meta: DirectModuleMeta<'module>,
    rows: Box<[ScannedRow]>,
    scratch: DirectScanScratch,
}

impl<'module> DirectModuleMeta<'module> {
    fn new(module: &'module TerminalModule) -> Option<Self> {
        if module
            .machines
            .windows(2)
            .any(|rows| rows[0].id >= rows[1].id)
            || module
                .interfaces
                .services
                .windows(2)
                .any(|rows| rows[0].id >= rows[1].id)
            || module
                .interfaces
                .boundary_machines
                .windows(2)
                .any(|rows| rows[0].id >= rows[1].id)
        {
            return None;
        }
        let service_parents = DirectServiceParents::new(&module.interfaces.services)?;
        for boundary in &module.interfaces.boundary_machines {
            if !service_parents.validate_row(&boundary.published_service_ceiling) {
                return None;
            }
        }
        for contract in &module.execution.callables.contracts {
            if !service_parents.validate_row(&contract.envelope.service_reach) {
                return None;
            }
        }
        let machine_has_callable_param: Box<[bool]> = module
            .machines
            .iter()
            .map(|machine| {
                machine
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)))
            })
            .collect();
        let boundary_has_callable_param: Box<[bool]> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|boundary| {
                boundary
                    .scalar_parameters
                    .iter()
                    .any(|ty| matches!(ty, ScalarType::Callable(_)))
            })
            .collect();
        let boundary_step_activation: Box<[bool]> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(is_step_owned_activation)
            .collect();
        let mut atom_service_slots = [None; 4];
        for atom in UnsafeAtom::ALL {
            atom_service_slots[unsafe_atom_slot_index(atom)] = module
                .core_unsafe_service(atom)
                .ok()
                .and_then(|service| service_parents.position(service.id));
        }
        let service_count = module.interfaces.services.len();
        Some(Self {
            service_parents,
            service_word_count: service_count.div_ceil(64),
            machine_has_callable_param,
            boundary_has_callable_param,
            boundary_step_activation,
            atom_service_slots,
        })
    }

    fn expand_service_slot(
        &self,
        start: usize,
        row_bits: &mut [u64],
        scratch: &mut DirectScanScratch,
    ) {
        row_bits[start / 64] |= 1u64 << (start % 64);
        if self.service_parents.parents(start).is_empty() {
            return;
        }
        scratch.service_gen = scratch.service_gen.wrapping_add(1);
        if scratch.service_gen == 0 {
            scratch.service_marks.fill(0);
            scratch.service_gen = 1;
        }
        scratch.service_marks[start] = scratch.service_gen;
        scratch.service_stack.push(start);
        while let Some(slot) = scratch.service_stack.pop() {
            row_bits[slot / 64] |= 1u64 << (slot % 64);
            for &parent in self.service_parents.parents(slot) {
                if scratch.service_marks[parent] != scratch.service_gen {
                    scratch.service_marks[parent] = scratch.service_gen;
                    scratch.service_stack.push(parent);
                }
            }
        }
    }

    fn scan_machine(
        &self,
        module: &'module TerminalModule,
        machine_pos: usize,
        scratch: &mut DirectScanScratch,
    ) -> Option<MachineDirectRow> {
        let machine = &module.machines[machine_pos];
        let blocks = &machine.blocks;
        let block_count = blocks.len();
        if block_count == 0 {
            return None;
        }
        let dense_blocks = blocks
            .iter()
            .enumerate()
            .all(|(block_position, block)| block.id.get() as usize == block_position + 1);
        if scratch.block_epoch.len() < block_count {
            scratch.block_epoch.resize(block_count, 0);
        }
        scratch.epoch = scratch.epoch.wrapping_add(1);
        if scratch.epoch == 0 {
            scratch.block_epoch.fill(0);
            scratch.epoch = 1;
        }
        let epoch = scratch.epoch;
        let entry_pos = if dense_blocks {
            let raw = machine.entry.get() as usize;
            (raw >= 1 && raw <= block_count).then_some(raw - 1)
        } else {
            scratch.block_index_pairs.clear();
            scratch.block_index_pairs.extend(
                blocks
                    .iter()
                    .enumerate()
                    .map(|(block_position, block)| (block.id, block_position)),
            );
            if scratch.block_index_pairs.len() > 1
                && !scratch.block_index_pairs.is_sorted_by_key(|&(id, _)| id)
            {
                scratch
                    .block_index_pairs
                    .sort_unstable_by_key(|&(id, _)| id);
            }
            if scratch
                .block_index_pairs
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0)
            {
                return None;
            }
            scratch
                .block_index_pairs
                .binary_search_by_key(&machine.entry, |&(id, _)| id)
                .ok()
                .map(|entry_index| scratch.block_index_pairs[entry_index].1)
        }?;
        scratch.block_queue.clear();
        scratch.block_epoch[entry_pos] = epoch;
        scratch.block_queue.push(entry_pos);
        let mut block_cursor = 0usize;
        while block_cursor < scratch.block_queue.len() {
            let block_position = scratch.block_queue[block_cursor];
            block_cursor += 1;
            for (_, successor) in blocks[block_position].terminator.successor_edge_iter() {
                let succ_pos = if dense_blocks {
                    let raw = successor.get() as usize;
                    (raw >= 1 && raw <= block_count).then_some(raw - 1)
                } else {
                    scratch
                        .block_index_pairs
                        .binary_search_by_key(&successor, |&(id, _)| id)
                        .ok()
                        .map(|entry_index| scratch.block_index_pairs[entry_index].1)
                };
                let successor_position = succ_pos?;
                if scratch.block_epoch[successor_position] != epoch {
                    scratch.block_epoch[successor_position] = epoch;
                    scratch.block_queue.push(successor_position);
                }
            }
        }

        let word_count = self.service_word_count;
        let mut local_service_bits = vec![0u64; word_count];
        let mut native_authorities: Vec<(&'static str, &'static [UnsafeAtom])> = Vec::new();
        let mut machine_calls: Vec<DirectMachineCall> = Vec::new();
        let mut boundary_calls: Vec<DirectBoundaryCall> = Vec::new();
        let mut call_machines: Vec<DirectCallMachineSite> = Vec::new();

        for (block_pos, block) in blocks.iter().enumerate() {
            let is_reachable = scratch.block_epoch[block_pos] == epoch;
            for operation in &block.operations {
                if let Some((name, atoms)) =
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation,
                    )
                    .ok()?
                {
                    if !native_authorities.contains(&(name, atoms)) {
                        native_authorities.push((name, atoms));
                    }
                    for &atom in atoms {
                        let slot = self.atom_service_slots[unsafe_atom_slot_index(atom)]?;
                        self.expand_service_slot(slot, &mut local_service_bits, scratch);
                    }
                }
                if let Some(ExternalReach::InstructionService(Some(service))) =
                    operation.kind.external_reach()
                {
                    let slot = self.service_parents.position(service)?;
                    self.expand_service_slot(slot, &mut local_service_bits, scratch);
                }

                if let OperationKind::CallMachine {
                    callee,
                    contract,
                    arguments,
                    structural_arguments,
                    ..
                } = &operation.kind
                {
                    let contract_row = module.execution.callables.contract(*contract)?;
                    if contract_row.scalar_parameters.len() != arguments.len()
                        || contract_row.structural_parameters.len() != structural_arguments.len()
                    {
                        return None;
                    }
                    if word_count > 0 {
                        for &service in &contract_row.envelope.service_reach {
                            let slot = self.service_parents.position(service)?;
                            local_service_bits[slot / 64] |= 1u64 << (slot % 64);
                        }
                    }
                    if is_reachable {
                        let resolver =
                            &MachineCallableResolver::new(machine, &scratch.block_epoch, epoch);
                        let callee_sources = resolver.resolve(*callee)?;
                        let mut callable_args = Vec::new();
                        for (param_index, (formal, &actual)) in contract_row
                            .scalar_parameters
                            .iter()
                            .zip(arguments.iter())
                            .enumerate()
                        {
                            if matches!(formal.scalar_type, ScalarType::Callable(_)) {
                                let sources = resolver.resolve(actual)?;
                                callable_args.push(CallableArgBinding {
                                    param_index: u16::try_from(param_index).ok()?,
                                    sources,
                                });
                            }
                        }
                        call_machines.push(DirectCallMachineSite {
                            operation_id: operation.id,
                            contract: *contract,
                            scalar_arg_count: u32::try_from(arguments.len()).ok()?,
                            structural_arg_count: u32::try_from(structural_arguments.len()).ok()?,
                            callee_sources,
                            callable_args: callable_args.into_boxed_slice(),
                        });
                    }
                    continue;
                }

                if let Some(invocation) = operation.declared_invocation() {
                    match invocation.callee {
                        Callable::Machine(callee) => {
                            let callee_pos = machine_position_in(&module.machines, callee)?;
                            let callee_machine = &module.machines[callee_pos];
                            if callee_machine.parameters.len() != invocation.arguments.len()
                                || callee_machine.structural_parameters.len()
                                    != invocation.structural_arguments.len()
                            {
                                return None;
                            }
                            let callable_args =
                                if is_reachable && self.machine_has_callable_param[callee_pos] {
                                    let resolver = &MachineCallableResolver::new(
                                        machine,
                                        &scratch.block_epoch,
                                        epoch,
                                    );
                                    collect_machine_callable_args(
                                        resolver,
                                        callee_machine,
                                        invocation.arguments,
                                    )?
                                } else {
                                    Box::new([])
                                };
                            machine_calls.push(DirectMachineCall {
                                site: CallableInvocationSite::Invocation(
                                    InvocationSite::Operation(operation.id),
                                ),
                                callee_pos,
                                reachable: is_reachable,
                                callable_args,
                            });
                        }
                        Callable::Boundary(boundary_id) => {
                            let boundary_slot = boundary_position_in(
                                &module.interfaces.boundary_machines,
                                boundary_id,
                            )?;
                            if self.boundary_step_activation[boundary_slot] {
                                return None;
                            }
                            let boundary = &module.interfaces.boundary_machines[boundary_slot];
                            if boundary.scalar_parameters.len() != invocation.arguments.len()
                                || boundary.structural_parameters.len()
                                    != invocation.structural_arguments.len()
                            {
                                return None;
                            }
                            let callable_args = if is_reachable
                                && self.boundary_has_callable_param[boundary_slot]
                            {
                                let resolver = &MachineCallableResolver::new(
                                    machine,
                                    &scratch.block_epoch,
                                    epoch,
                                );
                                collect_boundary_callable_args(
                                    resolver,
                                    boundary,
                                    invocation.arguments,
                                )?
                            } else {
                                Box::new([])
                            };
                            boundary_calls.push(DirectBoundaryCall {
                                site: CallableInvocationSite::Invocation(
                                    InvocationSite::Operation(operation.id),
                                ),
                                boundary_id,
                                boundary_slot,
                                operation_id: Some(operation.id),
                                reachable: is_reachable,
                                callable_args,
                            });
                        }
                    }
                }
            }

            if let Some((site, invocation)) = block.terminator.declared_invocation() {
                match invocation.callee {
                    Callable::Boundary(boundary_id) => {
                        let boundary_slot = boundary_position_in(
                            &module.interfaces.boundary_machines,
                            boundary_id,
                        )?;
                        if self.boundary_step_activation[boundary_slot] {
                            return None;
                        }
                        let boundary = &module.interfaces.boundary_machines[boundary_slot];
                        if boundary.scalar_parameters.len() != invocation.arguments.len()
                            || boundary.structural_parameters.len()
                                != invocation.structural_arguments.len()
                        {
                            return None;
                        }
                        let callable_args = if is_reachable
                            && self.boundary_has_callable_param[boundary_slot]
                        {
                            let resolver =
                                &MachineCallableResolver::new(machine, &scratch.block_epoch, epoch);
                            collect_boundary_callable_args(
                                resolver,
                                boundary,
                                invocation.arguments,
                            )?
                        } else {
                            Box::new([])
                        };
                        boundary_calls.push(DirectBoundaryCall {
                            site: CallableInvocationSite::Invocation(site),
                            boundary_id,
                            boundary_slot,
                            operation_id: None,
                            reachable: is_reachable,
                            callable_args,
                        });
                    }
                    Callable::Machine(callee) => {
                        let callee_pos = machine_position_in(&module.machines, callee)?;
                        let callee_machine = &module.machines[callee_pos];
                        if callee_machine.parameters.len() != invocation.arguments.len()
                            || callee_machine.structural_parameters.len()
                                != invocation.structural_arguments.len()
                        {
                            return None;
                        }
                        let callable_args = if is_reachable
                            && self.machine_has_callable_param[callee_pos]
                        {
                            let resolver =
                                &MachineCallableResolver::new(machine, &scratch.block_epoch, epoch);
                            collect_machine_callable_args(
                                resolver,
                                callee_machine,
                                invocation.arguments,
                            )?
                        } else {
                            Box::new([])
                        };
                        machine_calls.push(DirectMachineCall {
                            site: CallableInvocationSite::Invocation(site),
                            callee_pos,
                            reachable: is_reachable,
                            callable_args,
                        });
                    }
                }
            }

            for (edge, actions) in block.terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        let callee_pos =
                            machine_position_in(&module.machines, cleanup.cleanup_machine)?;
                        if self.machine_has_callable_param[callee_pos] {
                            return None;
                        }
                        let ordinal = u32::try_from(ordinal).ok()?;
                        machine_calls.push(DirectMachineCall {
                            site: CallableInvocationSite::CleanupAction {
                                edge,
                                action_ordinal: ordinal,
                            },
                            callee_pos,
                            reachable: is_reachable,
                            callable_args: Box::new([]),
                        });
                    }
                }
            }
        }

        Some(MachineDirectRow {
            machine_calls: machine_calls.into_boxed_slice(),
            boundary_calls: boundary_calls.into_boxed_slice(),
            call_machines: call_machines.into_boxed_slice(),
            local_service_bits: local_service_bits.into_boxed_slice(),
            native_authorities: native_authorities.into_boxed_slice(),
        })
    }
}

impl<'module> DirectModuleCache<'module> {
    pub(crate) fn new(module: &'module TerminalModule) -> Option<Self> {
        let meta = DirectModuleMeta::new(module)?;
        let rows: Box<[ScannedRow]> = (0..module.machines.len())
            .map(|_| ScannedRow::Pending)
            .collect();
        let service_count = module.interfaces.services.len();
        Some(Self {
            meta,
            rows,
            scratch: DirectScanScratch::new(service_count),
        })
    }

    /// Scans `module.machines[machine_pos]` at most once across all queries on
    /// this `ProviderReach`, returning `None` (fail closed) if the machine uses
    /// an unsupported dynamic callable pattern or fails structural checks.
    pub(crate) fn ensure_machine(
        &mut self,
        module: &'module TerminalModule,
        machine_pos: usize,
    ) -> Option<()> {
        match self.rows[machine_pos] {
            ScannedRow::Ready(_) => return Some(()),
            ScannedRow::Unsupported => return None,
            ScannedRow::Pending => {}
        }
        let Some(row) = self
            .meta
            .scan_machine(module, machine_pos, &mut self.scratch)
        else {
            self.rows[machine_pos] = ScannedRow::Unsupported;
            return None;
        };
        self.rows[machine_pos] = ScannedRow::Ready(row);
        Some(())
    }
}

fn collect_machine_callable_args(
    resolver: &MachineCallableResolver<'_>,
    callee: &TerminalMachine,
    arguments: &[ValueId],
) -> Option<Box<[CallableArgBinding]>> {
    let mut bindings = Vec::new();
    for (param_index, (formal, &actual)) in
        callee.parameters.iter().zip(arguments.iter()).enumerate()
    {
        if matches!(formal.scalar_type, ScalarType::Callable(_)) {
            let sources = resolver.resolve(actual)?;
            bindings.push(CallableArgBinding {
                param_index: u16::try_from(param_index).ok()?,
                sources,
            });
        }
    }
    Some(bindings.into_boxed_slice())
}

fn collect_boundary_callable_args(
    resolver: &MachineCallableResolver<'_>,
    boundary: &BoundaryMachineDeclaration,
    arguments: &[ValueId],
) -> Option<Box<[CallableArgBinding]>> {
    let mut bindings = Vec::new();
    for (param_index, (formal_ty, &actual)) in boundary
        .scalar_parameters
        .iter()
        .zip(arguments.iter())
        .enumerate()
    {
        if matches!(formal_ty, ScalarType::Callable(_)) {
            let sources = resolver.resolve(actual)?;
            bindings.push(CallableArgBinding {
                param_index: u16::try_from(param_index).ok()?,
                sources,
            });
        }
    }
    Some(bindings.into_boxed_slice())
}

/// Fail-closed intraprocedural SSA resolver for scalar `Callable` values.
///
/// Recognizes only local `SelectMachine { descriptor }` definitions, machine
/// scalar `Callable` formal parameters, and block-parameter merges whose
/// reachable incoming edges all resolve to those two sources. Any value read
/// from storage, returned from a call, or carrying ambiguous/duplicate SSA
/// definitions returns `None`.
struct MachineCallableResolver<'a> {
    machine: &'a TerminalMachine,
    block_epoch: &'a [u32],
    epoch: u32,
}

impl<'a> MachineCallableResolver<'a> {
    fn new(machine: &'a TerminalMachine, block_epoch: &'a [u32], epoch: u32) -> Self {
        Self {
            machine,
            block_epoch,
            epoch,
        }
    }

    fn resolve(&self, start: ValueId) -> Option<Box<[SimpleCallableSource]>> {
        let mut worklist = vec![start];
        let mut visited = vec![start];
        let mut sources: Vec<SimpleCallableSource> = Vec::new();
        while let Some(value) = worklist.pop() {
            let mut found = false;
            // 1. Machine scalar formal parameters.
            for (param_index, param) in self.machine.parameters.iter().enumerate() {
                if param.id == value {
                    if found || !matches!(param.scalar_type, ScalarType::Callable(_)) {
                        return None;
                    }
                    found = true;
                    sources.push(SimpleCallableSource::FormalParam(
                        u16::try_from(param_index).ok()?,
                    ));
                }
            }
            // 2. Reachable block parameters and operation results.
            for (block_pos, block) in self.machine.blocks.iter().enumerate() {
                let reachable = self.block_epoch[block_pos] == self.epoch;
                for (param_index, param) in block.parameters.iter().enumerate() {
                    if param.id == value {
                        if found
                            || !reachable
                            || block.id == self.machine.entry
                            || !matches!(param.scalar_type, ScalarType::Callable(_))
                        {
                            return None;
                        }
                        found = true;
                        let mut incoming_count = 0usize;
                        for (pred_pos, pred_block) in self.machine.blocks.iter().enumerate() {
                            if self.block_epoch[pred_pos] != self.epoch {
                                continue;
                            }
                            for edge_args in pred_block.terminator.scalar_arguments_to(block.id) {
                                if edge_args.len() != block.parameters.len() {
                                    return None;
                                }
                                let incoming = edge_args[param_index];
                                incoming_count += 1;
                                if !visited.contains(&incoming) {
                                    visited.push(incoming);
                                    worklist.push(incoming);
                                }
                            }
                        }
                        if incoming_count == 0 {
                            return None;
                        }
                    }
                }
                for operation in &block.operations {
                    if operation
                        .result
                        .as_scalar()
                        .is_some_and(|result| result.id == value)
                    {
                        if found || !reachable {
                            return None;
                        }
                        found = true;
                        let OperationKind::SelectMachine { descriptor } = operation.kind else {
                            return None;
                        };
                        sources.push(SimpleCallableSource::Descriptor(descriptor));
                    }
                }
            }
            if !found {
                return None;
            }
        }
        if sources.is_empty() {
            return None;
        }
        if sources.len() > 1 {
            sources.sort_unstable();
            sources.dedup();
        }
        Some(sources.into_boxed_slice())
    }
}

/// Sparse interprocedural propagation state for simple parameter-forwarded
/// callable descriptors (`(machine_pos, param_index) -> sorted descriptors`).
#[derive(Default)]
pub(crate) struct DirectCallablePropagation {
    param_descriptors: FlatIdMap<(usize, u16), Vec<MachineDescriptorId>>,
    dirty_machines: Vec<usize>,
    dirty_marks: Vec<u32>,
    dirty_epoch: u32,
}

impl DirectCallablePropagation {
    pub(crate) fn clear(&mut self, machine_count: usize) {
        self.param_descriptors = FlatIdMap::new();
        self.dirty_machines.clear();
        if self.dirty_marks.len() < machine_count {
            self.dirty_marks.resize(machine_count, 0);
        }
        self.dirty_epoch = self.dirty_epoch.wrapping_add(1);
        if self.dirty_epoch == 0 {
            self.dirty_marks.fill(0);
            self.dirty_epoch = 1;
        }
    }

    pub(crate) fn descriptors_for(
        &self,
        machine_pos: usize,
        param_index: u16,
    ) -> &[MachineDescriptorId] {
        self.param_descriptors
            .get(&(machine_pos, param_index))
            .map_or(&[], Vec::as_slice)
    }

    pub(crate) fn mark_dirty(&mut self, machine_pos: usize) {
        if machine_pos >= self.dirty_marks.len() {
            self.dirty_marks.resize(machine_pos + 1, 0);
        }
        if self.dirty_marks[machine_pos] != self.dirty_epoch {
            self.dirty_marks[machine_pos] = self.dirty_epoch;
            self.dirty_machines.push(machine_pos);
        }
    }

    pub(crate) fn pop_dirty(&mut self) -> Option<usize> {
        let machine_pos = self.dirty_machines.pop()?;
        if let Some(mark) = self.dirty_marks.get_mut(machine_pos) {
            *mark = 0;
        }
        Some(machine_pos)
    }

    /// Propagates callable argument bindings from `caller_pos` into `callee_pos`.
    /// Returns `true` if `callee_pos` received any new concrete descriptor.
    pub(crate) fn propagate_bindings(
        &mut self,
        caller_pos: usize,
        callee_pos: usize,
        bindings: &[CallableArgBinding],
    ) -> bool {
        if bindings.is_empty() {
            return false;
        }
        let mut added_any = false;
        let mut scratch: Vec<MachineDescriptorId> = Vec::new();
        for binding in bindings {
            scratch.clear();
            for &source in &binding.sources {
                match source {
                    SimpleCallableSource::Descriptor(descriptor) => {
                        scratch.push(descriptor);
                    }
                    SimpleCallableSource::FormalParam(caller_param) => {
                        scratch.extend_from_slice(self.descriptors_for(caller_pos, caller_param));
                    }
                }
            }
            if scratch.is_empty() {
                continue;
            }
            let target = self
                .param_descriptors
                .entry_or_default((callee_pos, binding.param_index));
            for &descriptor in &scratch {
                if !target.contains(&descriptor) {
                    target.push(descriptor);
                    added_any = true;
                }
            }
            if target.len() > 1 && !target.is_sorted() {
                target.sort_unstable();
            }
        }
        added_any
    }

    /// Resolves all currently known concrete descriptors for a `DirectCallMachineSite`
    /// inside `caller_pos`, validating contract compatibility and parameter counts.
    pub(crate) fn resolve_call_machine_targets(
        &self,
        module: &TerminalModule,
        caller_pos: usize,
        site: &DirectCallMachineSite,
        out_targets: &mut Vec<(MachineId, usize)>,
    ) -> Option<()> {
        out_targets.clear();
        for &source in &site.callee_sources {
            match source {
                SimpleCallableSource::Descriptor(descriptor_id) => {
                    let target = validate_descriptor_target(module, site, descriptor_id)?;
                    if !out_targets.contains(&target) {
                        out_targets.push(target);
                    }
                }
                SimpleCallableSource::FormalParam(param_index) => {
                    // An unbound formal may stand for an externally supplied
                    // callable. Leave it to the complete reachability analysis.
                    let descriptors = self.descriptors_for(caller_pos, param_index);
                    if descriptors.is_empty() {
                        return None;
                    }
                    for &descriptor_id in descriptors {
                        let target = validate_descriptor_target(module, site, descriptor_id)?;
                        if !out_targets.contains(&target) {
                            out_targets.push(target);
                        }
                    }
                }
            }
        }
        if out_targets.len() > 1 {
            out_targets.sort_unstable();
        }
        Some(())
    }
}

fn validate_descriptor_target(
    module: &TerminalModule,
    site: &DirectCallMachineSite,
    descriptor_id: MachineDescriptorId,
) -> Option<(MachineId, usize)> {
    let descriptor = module.execution.callables.descriptor(descriptor_id)?;
    if descriptor.contract != site.contract
        && !module
            .execution
            .callables
            .structural_widens_from(site.contract, descriptor.contract)
    {
        return None;
    }
    let target_pos = machine_position_in(&module.machines, descriptor.machine)?;
    let target_machine = &module.machines[target_pos];
    if target_machine.parameters.len() != site.scalar_arg_count as usize
        || target_machine.structural_parameters.len() != site.structural_arg_count as usize
    {
        return None;
    }
    Some((descriptor.machine, target_pos))
}

#[test]
fn direct_service_reach_requires_all_ancestors_and_rejects_cycles() {
    let service = |id| ServiceId::new(id).unwrap();
    let declaration = |id, parents| ServiceDeclaration {
        id: service(id),
        identity: terminal_psi::TerminalIdentityIndex(id as u32),
        parents,
    };
    let mut services = [
        declaration(2, vec![service(7)]),
        declaration(7, vec![service(11)]),
        declaration(11, Vec::new()),
    ];
    let parents = DirectServiceParents::new(&services).unwrap();
    assert!(parents.validate_row(&[service(2), service(7), service(11)]));
    assert!(!parents.validate_row(&[service(2), service(7)]));
    assert!(!parents.validate_row(&[service(2), service(11)]));
    services[2].parents.push(service(2));
    assert!(DirectServiceParents::new(&services).is_none());
    services[2].parents[0] = service(13);
    assert!(DirectServiceParents::new(&services).is_none());
}
