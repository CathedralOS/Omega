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
    rows.sort_unstable_by_key(|(block, _)| *block);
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
        let Err(slot) = visited.binary_search(&(machine, block)) else {
            continue;
        };
        visited.insert(slot, (machine, block));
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
    validated: Vec<MachineId>,
}
impl ModuleCompletionGraph<'_> {
    fn machine(&self, identity: MachineId) -> Result<&TerminalMachine, CompletionGraphError> {
        let mut candidates = self
            .module
            .machines
            .iter()
            .filter(|machine| machine.id == identity);
        let machine = candidates
            .next()
            .ok_or(CompletionGraphError::UnknownMachine(identity))?;
        if candidates.next().is_some() {
            return Err(CompletionGraphError::AmbiguousMachine(identity));
        }
        Ok(machine)
    }
}
impl NormalCompletionGraph for ModuleCompletionGraph<'_> {
    type Error = CompletionGraphError;
    fn entry(&mut self, identity: MachineId) -> Result<BlockId, Self::Error> {
        if let Err(slot) = self.validated.binary_search(&identity) {
            validate_control_graph(self.machine(identity)?).map_err(|error| {
                CompletionGraphError::InvalidControl {
                    machine: identity,
                    error,
                }
            })?;
            self.validated.insert(slot, identity);
        }
        Ok(self.machine(identity)?.entry)
    }
    fn disposition(
        &self,
        machine: MachineId,
        block: BlockId,
    ) -> Result<NormalCompletionDisposition, Self::Error> {
        let block =
            self.machine(machine)?
                .block(&block)
                .ok_or(CompletionGraphError::InvalidControl {
                    machine,
                    error: ControlGraphError::UnknownTarget(block),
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
    normal_completion_possible_in(
        &mut ModuleCompletionGraph {
            module,
            validated: Vec::new(),
        },
        initial,
    )
}

struct IndexedSuccessors {
    outgoing: SuccessorTable,
    entry_index: usize,
    targets: Vec<Vec<usize>>,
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
    let mut targets = Vec::with_capacity(outgoing.len());
    for (_, edges) in &outgoing {
        let mut row = Vec::with_capacity(edges.len());
        for (_, target) in edges {
            let target_index = outgoing
                .binary_search_by_key(target, |(id, _)| *id)
                .map_err(|_| ControlGraphError::UnknownTarget(*target))?;
            row.push(target_index);
        }
        targets.push(row);
    }
    Ok(IndexedSuccessors {
        outgoing,
        entry_index,
        targets,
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
        for &target_index in &indexed.targets[block_index] {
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

fn finished_indices(entry_index: usize, targets: &[Vec<usize>]) -> Vec<usize> {
    let mut entered = vec![false; targets.len()];
    let mut finished = Vec::with_capacity(targets.len());
    entered[entry_index] = true;
    let mut pending = vec![(entry_index, 0usize)];
    while let Some((block_index, position)) = pending.last_mut() {
        let current = *block_index;
        let Some(&target_index) = targets[current].get(*position) else {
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
    let finished = finished_indices(indexed.entry_index, &indexed.targets);
    let mut incoming = vec![Vec::new(); count];
    for (block_index, edges) in indexed.targets.iter().enumerate() {
        for &target_index in edges {
            incoming[target_index].push(block_index);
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
            for &pred_index in &incoming[block_index] {
                if !assigned[pred_index] {
                    assigned[pred_index] = true;
                    component.push(indexed.outgoing[pred_index].0);
                    pending.push(pred_index);
                }
            }
        }
        component.sort_unstable();
        if component.len() > 1 || indexed.targets[root_index].contains(&root_index) {
            components.push(component);
        }
    }
    components.sort();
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
    let mut finished = finished_indices(indexed.entry_index, &indexed.targets);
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
    let mut ordered_indices = finished_indices(indexed.entry_index, &indexed.targets);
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
    for (slot, edges) in indexed.targets.iter().enumerate() {
        let source_position = rpo_of_slot[slot];
        if source_position == usize::MAX {
            continue;
        }
        for &target_slot in edges {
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
