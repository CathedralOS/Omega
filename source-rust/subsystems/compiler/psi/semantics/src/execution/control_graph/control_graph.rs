/*
Control-flow graph reachability, predecessor/successor indices, dominance, and edge-order queries
over `TerminalMachine` blocks.
*/

mod dominance;
mod required_invocation;

pub use dominance::{DominanceInterval, dominance_forest, immediate_dominators};
pub use required_invocation::{
    InvocationOnReturn, invocation_on_return, normal_return_possible_through_direct_calls,
};

use arena::NumericId;
use semantic_vocabulary::CycleComponentId;
use semantic_vocabulary::MachineId;
use semantic_vocabulary::{BlockId, EdgeId, ValueId};
use terminal_psi::{Block, StructuralArgument, TerminalMachine, TerminalNaturalCycle, Terminator};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ControlGraphError {
    DuplicateBlock(BlockId),
    MissingEntry(BlockId),
    UnknownTarget(BlockId),
    UnreachableBlock(BlockId),
}

type SuccessorTable = Vec<(BlockId, Vec<(EdgeId, BlockId)>)>;

pub fn successors(machine: &TerminalMachine) -> SuccessorTable {
    let mut rows: SuccessorTable = machine
        .blocks
        .iter()
        .map(|block| (block.id, block.terminator.successor_edges()))
        .collect();
    if rows.len() > 1 && !rows.is_sorted_by_key(|(block, _)| *block) {
        rows.sort_unstable_by_key(|(block, _)| *block);
    }
    rows
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ForwardedBinding<'block> {
    pub target: BlockId,
    pub arguments: Option<&'block [ValueId]>,
    pub structural_arguments: &'block [StructuralArgument],
    pub cleanup_actions: &'block [terminal_psi::TerminalAffineCleanupAction],
}

pub(crate) fn forwarded_bindings(block: &Block) -> impl Iterator<Item = ForwardedBinding<'_>> {
    feasible_bindings(block, None)
}

/// A known condition selects the branch together with its arguments and cleanup.
pub(crate) fn feasible_bindings(
    block: &Block,
    condition: Option<bool>,
) -> impl DoubleEndedIterator<Item = ForwardedBinding<'_>> {
    let (forwarded, cases) = match &block.terminator {
        Terminator::Jump {
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => (
            [
                Some(ForwardedBinding {
                    target: *target,
                    arguments: Some(arguments.as_slice()),
                    structural_arguments,
                    cleanup_actions,
                }),
                None,
            ],
            &[][..],
        ),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => (
            [(true, when_true), (false, when_false)].map(|(value, successor)| {
                condition
                    .is_none_or(|known| known == value)
                    .then_some(ForwardedBinding {
                        target: successor.target,
                        arguments: Some(successor.arguments.as_slice()),
                        structural_arguments: &successor.structural_arguments,
                        cleanup_actions: &successor.cleanup_actions,
                    })
            }),
            &[][..],
        ),
        Terminator::StructuralCase { cases, .. } => ([None, None], cases.as_slice()),
        _ => ([None, None], &[][..]),
    };
    forwarded
        .into_iter()
        .flatten()
        .chain(cases.iter().map(|successor| ForwardedBinding {
            target: successor.target,
            arguments: None,
            structural_arguments: &successor.structural_arguments,
            cleanup_actions: &successor.cleanup_actions,
        }))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionGraphError {
    UnknownMachine(MachineId),
    AmbiguousMachine(MachineId),
    InvalidControl {
        machine: MachineId,
        error: ControlGraphError,
    },
}

pub(crate) trait NormalCompletionGraph {
    type Error;
    fn entry(&mut self, machine: MachineId) -> Result<BlockId, Self::Error>;
    fn disposition(
        &self,
        machine: MachineId,
        block: BlockId,
    ) -> Result<NormalCompletionDisposition, Self::Error>;
}

pub(crate) enum NormalCompletionDisposition {
    Return,
    Stop,
    Invoke(MachineId),
    Successors(Vec<BlockId>),
}

pub(crate) fn normal_completion_possible_in<Graph: NormalCompletionGraph>(
    graph: &mut Graph,
    initial: MachineId,
) -> Result<bool, Graph::Error> {
    let entry = graph.entry(initial)?;
    let mut visited = Vec::new();
    let mut pending = vec![(initial, entry)];
    while let Some((machine, block)) = pending.pop() {
        let state = (machine, block);
        if visited.last().is_some_and(|last| *last < state) {
            visited.push(state);
        } else {
            let Err(slot) = visited.binary_search(&state) else {
                continue;
            };
            visited.insert(slot, state);
        }
        match graph.disposition(machine, block)? {
            NormalCompletionDisposition::Return => return Ok(true),
            NormalCompletionDisposition::Stop => {}
            NormalCompletionDisposition::Invoke(callee) => {
                let entry = graph.entry(callee)?;
                pending.push((callee, entry));
            }
            NormalCompletionDisposition::Successors(targets) => {
                pending.extend(targets.into_iter().map(|target| (machine, target)))
            }
        }
    }
    Ok(false)
}

struct ModuleCompletionGraph<'a> {
    module: &'a terminal_psi::TerminalModule,
    machine_index: Vec<(MachineId, usize)>,
    validated: Vec<bool>,
    block_indices: Vec<Option<Vec<(BlockId, usize)>>>,
}
impl<'a> ModuleCompletionGraph<'a> {
    fn new(module: &'a terminal_psi::TerminalModule) -> Self {
        let machine_count = module.machines.len();
        let mut machine_index: Vec<(MachineId, usize)> = module
            .machines
            .iter()
            .enumerate()
            .map(|(machine_slot, machine)| (machine.id, machine_slot))
            .collect();
        if machine_index.len() > 1 && !machine_index.is_sorted_by_key(|(id, _)| *id) {
            machine_index.sort_unstable_by_key(|(id, _)| *id);
        }
        Self {
            module,
            machine_index,
            validated: vec![false; machine_count],
            block_indices: vec![None; machine_count],
        }
    }

    fn machine_slot(&self, identity: MachineId) -> Result<usize, CompletionGraphError> {
        let first = self.machine_index.partition_point(|(id, _)| *id < identity);
        if first >= self.machine_index.len() || self.machine_index[first].0 != identity {
            return Err(CompletionGraphError::UnknownMachine(identity));
        }
        if first + 1 < self.machine_index.len() && self.machine_index[first + 1].0 == identity {
            return Err(CompletionGraphError::AmbiguousMachine(identity));
        }
        Ok(self.machine_index[first].1)
    }
}
impl NormalCompletionGraph for ModuleCompletionGraph<'_> {
    type Error = CompletionGraphError;
    fn entry(&mut self, identity: MachineId) -> Result<BlockId, Self::Error> {
        let machine_slot = self.machine_slot(identity)?;
        let machine = &self.module.machines[machine_slot];
        if !self.validated[machine_slot] {
            validate_control_graph(machine).map_err(|error| {
                CompletionGraphError::InvalidControl {
                    machine: identity,
                    error,
                }
            })?;
            let mut block_index: Vec<(BlockId, usize)> = machine
                .blocks
                .iter()
                .enumerate()
                .map(|(block_slot, block)| (block.id, block_slot))
                .collect();
            if block_index.len() > 1 && !block_index.is_sorted_by_key(|(id, _)| *id) {
                block_index.sort_unstable_by_key(|(id, _)| *id);
            }
            self.block_indices[machine_slot] = Some(block_index);
            self.validated[machine_slot] = true;
        }
        Ok(machine.entry)
    }
    fn disposition(
        &self,
        machine_id: MachineId,
        block_id: BlockId,
    ) -> Result<NormalCompletionDisposition, Self::Error> {
        let machine_slot = self.machine_slot(machine_id)?;
        let machine = &self.module.machines[machine_slot];
        let block = if let Some(block_index) = &self.block_indices[machine_slot] {
            block_index
                .binary_search_by_key(&block_id, |(id, _)| *id)
                .ok()
                .map(|entry_index| &machine.blocks[block_index[entry_index].1])
        } else {
            machine.block(&block_id)
        }
        .ok_or(CompletionGraphError::InvalidControl {
            machine: machine_id,
            error: ControlGraphError::UnknownTarget(block_id),
        })?;
        Ok(completion_disposition(&block.terminator))
    }
}

fn completion_disposition(terminator: &Terminator) -> NormalCompletionDisposition {
    match terminator {
        // The checked suffix may return. An open tail can never prove a
        // no-normal callee or let its caller omit the result contract.
        Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. } => NormalCompletionDisposition::Return,
        Terminator::InvokeNoNormal { callee, .. } => NormalCompletionDisposition::Invoke(*callee),
        Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. } => NormalCompletionDisposition::Stop,
        Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::StructuralCase { .. } => {
            NormalCompletionDisposition::Successors(terminator.successor_targets())
        }
    }
}

pub fn normal_completion_possible(
    module: &terminal_psi::TerminalModule,
    initial: MachineId,
) -> Result<bool, CompletionGraphError> {
    normal_completion_possible_in(&mut ModuleCompletionGraph::new(module), initial)
}

struct IndexedSuccessors {
    outgoing: SuccessorTable,
    entry_index: usize,
    target_offsets: Vec<usize>,
    target_slots: Vec<usize>,
}

impl IndexedSuccessors {
    #[inline]
    fn targets_of(&self, block_index: usize) -> &[usize] {
        &self.target_slots[self.target_offsets[block_index]..self.target_offsets[block_index + 1]]
    }
}

fn index_successors_from(
    entry: BlockId,
    outgoing: SuccessorTable,
) -> Result<IndexedSuccessors, ControlGraphError> {
    if let Some(pair) = outgoing.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(ControlGraphError::DuplicateBlock(pair[0].0));
    }
    let entry_index = outgoing
        .binary_search_by_key(&entry, |(id, _)| *id)
        .map_err(|_| ControlGraphError::MissingEntry(entry))?;
    let total_edges: usize = outgoing.iter().map(|(_, edges)| edges.len()).sum();
    let mut target_offsets = Vec::with_capacity(outgoing.len() + 1);
    let mut target_slots = Vec::with_capacity(total_edges);
    target_offsets.push(0);
    for (_, edges) in &outgoing {
        for (_, target) in edges {
            let target_index = outgoing
                .binary_search_by_key(target, |(id, _)| *id)
                .map_err(|_| ControlGraphError::UnknownTarget(*target))?;
            target_slots.push(target_index);
        }
        target_offsets.push(target_slots.len());
    }
    Ok(IndexedSuccessors {
        outgoing,
        entry_index,
        target_offsets,
        target_slots,
    })
}

fn validate_indexed_control_graph(
    machine: &TerminalMachine,
) -> Result<IndexedSuccessors, ControlGraphError> {
    let indexed = index_successors_from(machine.entry, successors(machine))?;
    let mut reached = vec![false; indexed.outgoing.len()];
    reached[indexed.entry_index] = true;
    let mut pending = vec![indexed.entry_index];
    while let Some(block_index) = pending.pop() {
        for &target_index in indexed.targets_of(block_index) {
            if !reached[target_index] {
                reached[target_index] = true;
                pending.push(target_index);
            }
        }
    }
    if let Some((index, _)) = reached.iter().enumerate().find(|(_, seen)| !**seen) {
        return Err(ControlGraphError::UnreachableBlock(
            indexed.outgoing[index].0,
        ));
    }
    Ok(indexed)
}

fn finished_indices(
    entry_index: usize,
    target_offsets: &[usize],
    target_slots: &[usize],
) -> Vec<usize> {
    let block_count = target_offsets.len().saturating_sub(1);
    let mut entered = vec![false; block_count];
    let mut finished = Vec::with_capacity(block_count);
    entered[entry_index] = true;
    let mut pending = vec![(entry_index, 0usize)];
    while let Some((block_index, position)) = pending.last_mut() {
        let current = *block_index;
        let edges = &target_slots[target_offsets[current]..target_offsets[current + 1]];
        let Some(&target_index) = edges.get(*position) else {
            finished.push(current);
            pending.pop();
            continue;
        };
        *position += 1;
        if !entered[target_index] {
            entered[target_index] = true;
            pending.push((target_index, 0));
        }
    }
    finished
}

fn cyclic_components_from(indexed: &IndexedSuccessors) -> Vec<Vec<BlockId>> {
    let count = indexed.outgoing.len();
    let finished = finished_indices(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    let mut incoming_offsets = vec![0usize; count + 1];
    for &target_index in &indexed.target_slots {
        incoming_offsets[target_index + 1] += 1;
    }
    for block_index in 0..count {
        incoming_offsets[block_index + 1] += incoming_offsets[block_index];
    }
    let mut incoming_slots = vec![0usize; indexed.target_slots.len()];
    let mut write_cursors = incoming_offsets[..count].to_vec();
    for block_index in 0..count {
        for &target_index in indexed.targets_of(block_index) {
            let slot = write_cursors[target_index];
            incoming_slots[slot] = block_index;
            write_cursors[target_index] = slot + 1;
        }
    }
    let mut assigned = vec![false; count];
    let mut components = Vec::new();
    let mut pending = Vec::new();
    for root_index in finished.into_iter().rev() {
        if assigned[root_index] {
            continue;
        }
        assigned[root_index] = true;
        let mut component = vec![indexed.outgoing[root_index].0];
        pending.push(root_index);
        while let Some(block_index) = pending.pop() {
            let preds =
                &incoming_slots[incoming_offsets[block_index]..incoming_offsets[block_index + 1]];
            for &pred_index in preds {
                if !assigned[pred_index] {
                    assigned[pred_index] = true;
                    component.push(indexed.outgoing[pred_index].0);
                    pending.push(pred_index);
                }
            }
        }
        if component.len() > 1 && !component.is_sorted() {
            component.sort_unstable();
        }
        if component.len() > 1 || indexed.targets_of(root_index).contains(&root_index) {
            components.push(component);
        }
    }
    if components.len() > 1 && !components.is_sorted() {
        components.sort();
    }
    components
}

pub fn control_cycle_members(
    machine: &TerminalMachine,
) -> Result<Vec<Vec<BlockId>>, ControlGraphError> {
    let indexed = validate_indexed_control_graph(machine)?;
    Ok(cyclic_components_from(&indexed))
}

pub(crate) fn validate_control_graph(machine: &TerminalMachine) -> Result<(), ControlGraphError> {
    validate_indexed_control_graph(machine).map(|_| ())
}

pub fn reverse_postorder(machine: &TerminalMachine) -> Vec<BlockId> {
    let indexed =
        index_successors_from(machine.entry, successors(machine)).expect("validated control graph");
    let mut finished = finished_indices(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    finished.reverse();
    finished
        .into_iter()
        .map(|index| indexed.outgoing[index].0)
        .collect()
}

pub struct DominatorTree {
    positions: Vec<(BlockId, usize)>,
    nodes: Vec<DominanceInterval>,
}

impl DominatorTree {
    fn position(&self, block: BlockId) -> Option<usize> {
        self.positions
            .binary_search_by_key(&block, |(id, _)| *id)
            .ok()
            .map(|index| self.positions[index].1)
    }

    pub fn dominates(&self, definition: BlockId, use_block: BlockId) -> bool {
        let (Some(definition), Some(use_block)) =
            (self.position(definition), self.position(use_block))
        else {
            return false;
        };
        self.nodes[definition].dominates(&self.nodes[use_block])
    }

    pub fn depth(&self, block: BlockId) -> Option<usize> {
        self.position(block)
            .map(|position| self.nodes[position].depth())
    }
}

fn dominators_from(indexed: &IndexedSuccessors) -> DominatorTree {
    let mut ordered_indices = finished_indices(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    ordered_indices.reverse();
    let count = ordered_indices.len();
    let mut rpo_of_slot = vec![usize::MAX; indexed.outgoing.len()];
    for (rpo_pos, &slot) in ordered_indices.iter().enumerate() {
        rpo_of_slot[slot] = rpo_pos;
    }
    // `indexed.outgoing` is already sorted by `BlockId`, so filtering to reached
    // blocks yields `positions` sorted by `BlockId` without a second sort.
    let mut positions = Vec::with_capacity(count);
    for (slot, (block_id, _)) in indexed.outgoing.iter().enumerate() {
        let rpo_pos = rpo_of_slot[slot];
        if rpo_pos != usize::MAX {
            positions.push((*block_id, rpo_pos));
        }
    }
    let mut predecessors = vec![Vec::new(); count];
    for slot in 0..indexed.outgoing.len() {
        let source_position = rpo_of_slot[slot];
        if source_position == usize::MAX {
            continue;
        }
        for &target_slot in indexed.targets_of(slot) {
            let target_position = rpo_of_slot[target_slot];
            if target_position != usize::MAX {
                predecessors[target_position].push(source_position);
            }
        }
    }
    let mut roots = vec![false; count];
    roots[0] = true;
    let slots: Vec<_> = (0..count).collect();
    let nodes = dominance_forest(&predecessors, &slots, &roots)
        .expect("the validated machine graph is reachable in reverse postorder");
    DominatorTree { positions, nodes }
}

pub fn checked_dominators(machine: &TerminalMachine) -> Result<DominatorTree, ControlGraphError> {
    let indexed = validate_indexed_control_graph(machine)?;
    Ok(dominators_from(&indexed))
}

pub fn dominators(machine: &TerminalMachine) -> DominatorTree {
    let indexed =
        index_successors_from(machine.entry, successors(machine)).expect("validated control graph");
    dominators_from(&indexed)
}

pub fn control_cycle_identity(
    machine: &TerminalMachine,
    component: &TerminalNaturalCycle,
) -> CycleComponentId {
    let edges = component
        .edges
        .iter()
        .map(|edge| (edge.edge, edge.source, edge.target));
    topology_identity(machine, edges)
}

fn topology_identity(
    machine: &TerminalMachine,
    edges: impl IntoIterator<Item = (EdgeId, BlockId, BlockId)>,
) -> CycleComponentId {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(b"psi.control-cycle.topology.v1\0");
    digest.u64(machine.id.get());
    for (edge, source, target) in edges {
        digest.u64(edge.get());
        digest.u64(source.get());
        digest.u64(target.get());
    }
    semantic_id(&digest.finish())
}

fn semantic_id<Identity: NumericId>(digest: &[u8; 32]) -> Identity {
    let raw = u64::from_le_bytes(digest[..8].try_into().expect("SHA-256 prefix")) | 1;
    Identity::new(raw).expect("the low bit establishes a nonzero semantic identity")
}
