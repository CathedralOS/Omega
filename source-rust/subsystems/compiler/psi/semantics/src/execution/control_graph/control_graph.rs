/*
Control-flow graph reachability, predecessor/successor indices, dominance, and edge-order queries
over `TerminalMachine` blocks.
*/

mod dominance;
mod required_invocation;

pub use dominance::{DominanceInterval, dominance_forest, immediate_dominators};
pub use required_invocation::{InvocationOnReturn, invocation_on_return};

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

fn successor_index(outgoing: &[(BlockId, Vec<(EdgeId, BlockId)>)], block: BlockId) -> usize {
    outgoing
        .binary_search_by_key(&block, |(id, _)| *id)
        .expect("validated block")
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

pub(crate) fn finished_order<Node: Ord + Copy>(
    entry: Node,
    successor: impl Fn(Node, usize) -> Option<Node>,
) -> Vec<Node> {
    let mut entered = vec![entry];
    let mut finished = Vec::new();
    let mut pending = vec![(entry, 0usize)];
    while let Some((block, position)) = pending.last_mut() {
        let Some(target) = successor(*block, *position) else {
            finished.push(*block);
            pending.pop();
            continue;
        };
        *position += 1;
        if let Err(slot) = entered.binary_search(&target) {
            entered.insert(slot, target);
            pending.push((target, 0));
        }
    }
    finished
}

pub(crate) fn cyclic_components(machine: &TerminalMachine) -> Vec<Vec<BlockId>> {
    let outgoing = successors(machine);
    let finished = finished_order(machine.entry, |block, position| {
        let index = successor_index(&outgoing, block);
        outgoing[index].1.get(position).map(|(_, target)| *target)
    });
    let mut incoming = vec![Vec::new(); outgoing.len()];
    for (block, edges) in &outgoing {
        for (_, target) in edges {
            let target_index = successor_index(&outgoing, *target);
            incoming[target_index].push(*block);
        }
    }
    let mut assigned = vec![false; outgoing.len()];
    let mut components = Vec::new();
    for root in finished.into_iter().rev() {
        let root_index = successor_index(&outgoing, root);
        if assigned[root_index] {
            continue;
        }
        assigned[root_index] = true;
        let mut component = vec![root];
        let mut pending = vec![root_index];
        while let Some(block_index) = pending.pop() {
            for &predecessor in &incoming[block_index] {
                let pred_index = successor_index(&outgoing, predecessor);
                if !assigned[pred_index] {
                    assigned[pred_index] = true;
                    component.push(predecessor);
                    pending.push(pred_index);
                }
            }
        }
        component.sort();
        if component.len() > 1
            || outgoing[root_index]
                .1
                .iter()
                .any(|(_, target)| *target == root)
        {
            components.push(component);
        }
    }
    components.sort();
    components
}

pub fn control_cycle_members(
    machine: &TerminalMachine,
) -> Result<Vec<Vec<BlockId>>, ControlGraphError> {
    validate_control_graph(machine)?;
    Ok(cyclic_components(machine))
}

pub(crate) fn validate_control_graph(machine: &TerminalMachine) -> Result<(), ControlGraphError> {
    let mut blocks = Vec::with_capacity(machine.blocks.len());
    for block in &machine.blocks {
        let Err(slot) = blocks.binary_search(&block.id) else {
            return Err(ControlGraphError::DuplicateBlock(block.id));
        };
        blocks.insert(slot, block.id);
    }
    if blocks.binary_search(&machine.entry).is_err() {
        return Err(ControlGraphError::MissingEntry(machine.entry));
    }
    let outgoing = successors(machine);
    for (_, edges) in &outgoing {
        for (_, target) in edges {
            if blocks.binary_search(target).is_err() {
                return Err(ControlGraphError::UnknownTarget(*target));
            }
        }
    }
    let mut reached = vec![false; blocks.len()];
    let entry_index = blocks
        .binary_search(&machine.entry)
        .expect("entry checked above");
    reached[entry_index] = true;
    let mut pending = vec![entry_index];
    while let Some(block_index) = pending.pop() {
        for (_, target) in &outgoing[block_index].1 {
            let target_index = blocks.binary_search(target).expect("target checked above");
            if !reached[target_index] {
                reached[target_index] = true;
                pending.push(target_index);
            }
        }
    }
    if let Some((index, _)) = reached.iter().enumerate().find(|(_, seen)| !**seen) {
        return Err(ControlGraphError::UnreachableBlock(blocks[index]));
    }
    Ok(())
}

pub fn reverse_postorder(machine: &TerminalMachine) -> Vec<BlockId> {
    let outgoing = successors(machine);
    reverse_postorder_from_successors(machine.entry, &outgoing)
}

fn reverse_postorder_from_successors(
    entry: BlockId,
    outgoing: &[(BlockId, Vec<(EdgeId, BlockId)>)],
) -> Vec<BlockId> {
    let mut finished = finished_order(entry, |block, position| {
        let index = successor_index(outgoing, block);
        outgoing[index].1.get(position).map(|(_, target)| *target)
    });
    finished.reverse();
    finished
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

pub fn checked_dominators(machine: &TerminalMachine) -> Result<DominatorTree, ControlGraphError> {
    validate_control_graph(machine)?;
    Ok(dominators(machine))
}

pub fn dominators(machine: &TerminalMachine) -> DominatorTree {
    let outgoing = successors(machine);
    let ordered = reverse_postorder_from_successors(machine.entry, &outgoing);
    let mut positions: Vec<(BlockId, usize)> = ordered
        .iter()
        .enumerate()
        .map(|(position, block)| (*block, position))
        .collect();
    positions.sort_unstable_by_key(|(block, _)| *block);
    let position_of = |block: BlockId| {
        positions
            .binary_search_by_key(&block, |(id, _)| *id)
            .map(|index| positions[index].1)
            .expect("validated block")
    };
    let mut predecessors = vec![Vec::new(); ordered.len()];
    for (block, edges) in &outgoing {
        let source_position = position_of(*block);
        for (_, target) in edges {
            predecessors[position_of(*target)].push(source_position);
        }
    }
    let mut roots = vec![false; ordered.len()];
    roots[0] = true;
    let slots: Vec<_> = (0..ordered.len()).collect();
    let nodes = dominance_forest(&predecessors, &slots, &roots)
        .expect("the validated machine graph is reachable in reverse postorder");
    DominatorTree { positions, nodes }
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
