// Control-flow graph validation, reachability, dominance, cycle membership,
// and normal-completion queries over `TerminalMachine` blocks.
//
// Every graph query starts by indexing a machine's blocks into a flat,
// `BlockId`-sorted CSR (`IndexedSuccessors`) so we catch duplicate blocks,
// missing entries, and unknown targets once before walking edges. From that
// CSR we run an iterative DFS (`finished_indices_with_cycle_flag`) that
// produces reverse-postorder indices, detects unreachable blocks, and notes
// whether any back-edge exists; acyclic machines skip Kosaraju's reverse-graph
// pass altogether. Dominance queries transpose reached edges into RPO
// coordinates and hand them to `dominance.rs` for Cooper-Harvey-Kennedy
// interval construction. Normal-completion checks walk `(MachineId, BlockId)`
// pairs across `InvokeNoNormal` edges using a stack-inline visited set that
// promotes to an open-addressed table past 16 states.
//
// We keep cycle identities stable across runs by hashing `(machine_id, edge,
// source, target)` under a domain-separated SHA-256 tag and forcing the low
// bit to 1 so the resulting `CycleComponentId` is guaranteed nonzero.

// This module operates strictly on the control-flow skeleton of `TerminalMachine`
// blocks and terminators. It does not evaluate branch predicates, resolve
// indirect call targets, or track dataflow facts; callers that need direct-call
// return reachability or required-invocation checks use the `required_invocation`
// submodule, and callers needing dominance over non-machine graphs call
// `dominance` directly.

mod dominance;
mod trail;
pub use trail::DominatorTrail;
mod required_invocation;

pub use dominance::{
    DominanceInterval, dominance_forest, dominance_forest_csr, immediate_dominators,
};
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
    successors_body(
        crate::module_analyses::body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

pub(crate) fn successors_body(
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> SuccessorTable {
    let mut rows: SuccessorTable = (0..body.len())
        .map(|slot| {
            (
                body.block_id(slot),
                body.terminator_at(slot).successor_edges(),
            )
        })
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
                (!condition.is_some_and(|known| known != value)).then_some(ForwardedBinding {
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

const VISITED_STATE_INLINE_LIMIT: usize = 16;

fn mix_visited_state(machine_raw: u64, block_raw: u64) -> usize {
    let mut mixed = machine_raw
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(block_raw.rotate_left(29));
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

// `(0, 0)` is safe as an empty slot sentinel because `MachineId` and `BlockId`
// are both `NonZeroU64`.
const EMPTY_VISITED_STATE_SLOT: (u64, u64) = (0, 0);
const _: () = assert!(std::mem::size_of::<(u64, u64)>() == 16);

// Starts inline on the stack to avoid heap allocation for small single-machine
// traversals, and promotes to a power-of-two linear-probing table once more
// than 16 `(machine, block)` states are visited.
enum VisitedStateSet {
    Inline {
        entries: [(u64, u64); VISITED_STATE_INLINE_LIMIT],
        len: usize,
    },
    Table {
        slots: Vec<(u64, u64)>, // Power-of-two length; rehashed at 75% load.
        len: usize,
    },
}

impl Default for VisitedStateSet {
    fn default() -> Self {
        Self::Inline {
            entries: [EMPTY_VISITED_STATE_SLOT; VISITED_STATE_INLINE_LIMIT],
            len: 0,
        }
    }
}

impl VisitedStateSet {
    fn insert_into_slots(slots: &mut [(u64, u64)], pair: (u64, u64)) -> bool {
        debug_assert_ne!(pair.0, 0);
        debug_assert_ne!(pair.1, 0);
        let mask = slots.len() - 1;
        let mut slot_index = mix_visited_state(pair.0, pair.1) & mask;
        loop {
            let existing = slots[slot_index];
            if existing == EMPTY_VISITED_STATE_SLOT {
                slots[slot_index] = pair;
                return true;
            }
            if existing == pair {
                return false;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert_unique(&mut self, machine: MachineId, block: BlockId) -> bool {
        let pair = (machine.get(), block.get());
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].contains(&pair) {
                    return false;
                }
                if *len < VISITED_STATE_INLINE_LIMIT {
                    entries[*len] = pair;
                    *len += 1;
                    return true;
                }
                let mut slots = vec![EMPTY_VISITED_STATE_SLOT; 64];
                for &existing in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, existing);
                }
                let _ = Self::insert_into_slots(&mut slots, pair);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    len: next_len,
                };
                true
            }
            Self::Table { slots, len } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![EMPTY_VISITED_STATE_SLOT; slots.len() * 2];
                    for &existing in slots.iter() {
                        if existing != EMPTY_VISITED_STATE_SLOT {
                            let _ = Self::insert_into_slots(&mut grown, existing);
                        }
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, pair) {
                    *len += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

pub(crate) fn normal_completion_possible_in<Graph: NormalCompletionGraph>(
    graph: &mut Graph,
    initial: MachineId,
) -> Result<bool, Graph::Error> {
    let entry = graph.entry(initial)?;
    let mut visited = VisitedStateSet::default();
    let mut pending = vec![(initial, entry)];
    while let Some((machine, block)) = pending.pop() {
        if !visited.insert_unique(machine, block) {
            continue;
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

// Flat 2-allocation per-machine sorted block index pool replacing
// `validated: Vec<bool>` + `block_indices: Vec<Option<Vec<(BlockId, usize)>>>`.
struct MachineBlockIndexPool {
    ranges: Vec<(u32, u32)>, // Per-machine `[start, end)` slice in `entries`; `UNSET` until validated.
    entries: Vec<(BlockId, u32)>, // Sorted by `BlockId` within each machine's range; value is block slot.
}

impl MachineBlockIndexPool {
    const UNSET: (u32, u32) = (u32::MAX, u32::MAX);

    fn new(machine_count: usize) -> Self {
        Self {
            ranges: vec![Self::UNSET; machine_count],
            entries: Vec::new(),
        }
    }

    fn is_registered(&self, machine_slot: usize) -> bool {
        self.ranges[machine_slot] != Self::UNSET
    }

    fn register<I>(&mut self, machine_slot: usize, block_ids: I)
    where
        I: IntoIterator<Item = BlockId>,
    {
        let start = self.entries.len();
        for (block_slot, id) in block_ids.into_iter().enumerate() {
            self.entries.push((id, block_slot as u32));
        }
        let end = self.entries.len();
        let slice = &mut self.entries[start..end];
        if slice.len() > 1 && !slice.is_sorted_by_key(|(id, _)| *id) {
            slice.sort_unstable_by_key(|(id, _)| *id);
        }
        self.ranges[machine_slot] = (start as u32, end as u32);
    }

    fn lookup(&self, machine_slot: usize, block_id: BlockId) -> Option<Option<usize>> {
        let (start, end) = self.ranges[machine_slot];
        if (start, end) == Self::UNSET {
            return None;
        }
        let slice = &self.entries[start as usize..end as usize];
        Some(
            slice
                .binary_search_by_key(&block_id, |(id, _)| *id)
                .ok()
                .map(|entry_index| slice[entry_index].1 as usize),
        )
    }
}

struct ModuleCompletionGraph<'a> {
    module: &'a terminal_psi::TerminalModule,
    machine_index: Vec<(MachineId, usize)>,
    block_indices: MachineBlockIndexPool,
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
            block_indices: MachineBlockIndexPool::new(machine_count),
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
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
            self.module,
            machine_slot,
        );
        if !self.block_indices.is_registered(machine_slot) {
            validate_control_graph_body(machine, body).map_err(|error| {
                CompletionGraphError::InvalidControl {
                    machine: identity,
                    error,
                }
            })?;
            self.block_indices.register(
                machine_slot,
                (0..body.len()).map(|slot| body.block_id(slot)),
            );
        }
        Ok(machine.entry)
    }
    fn disposition(
        &self,
        machine_id: MachineId,
        block_id: BlockId,
    ) -> Result<NormalCompletionDisposition, Self::Error> {
        let machine_slot = self.machine_slot(machine_id)?;
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
            self.module,
            machine_slot,
        );
        let block_slot = if let Some(found) = self.block_indices.lookup(machine_slot, block_id) {
            found
        } else {
            body.block_slot(block_id)
        }
        .ok_or(CompletionGraphError::InvalidControl {
            machine: machine_id,
            error: ControlGraphError::UnknownTarget(block_id),
        })?;
        Ok(completion_disposition(&body.terminator_at(block_slot)))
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
    block_ids: Vec<BlockId>, // Sorted strictly ascending by `BlockId`; index is dense block slot.
    entry_index: usize,      // Slot in `block_ids` matching `machine.entry`.
    target_offsets: Vec<usize>, // CSR offsets into `target_slots`, length `block_ids.len() + 1`.
    target_slots: Vec<usize>, // Successor block slots for each block's terminator edges.
}

impl IndexedSuccessors {
    #[inline]
    fn targets_of(&self, block_index: usize) -> &[usize] {
        &self.target_slots[self.target_offsets[block_index]..self.target_offsets[block_index + 1]]
    }
}

fn index_machine_successors(
    machine: &TerminalMachine,
) -> Result<IndexedSuccessors, ControlGraphError> {
    index_machine_successors_body(
        machine,
        crate::module_analyses::body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

fn index_machine_successors_body(
    machine: &TerminalMachine,
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> Result<IndexedSuccessors, ControlGraphError> {
    let mut sorted_blocks: Vec<(BlockId, usize)> = (0..body.len())
        .map(|raw_index| (body.block_id(raw_index), raw_index))
        .collect();
    if sorted_blocks.len() > 1 && !sorted_blocks.is_sorted_by_key(|(id, _)| *id) {
        sorted_blocks.sort_unstable_by_key(|(id, _)| *id);
    }
    if let Some(pair) = sorted_blocks.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(ControlGraphError::DuplicateBlock(pair[0].0));
    }
    let entry_index = sorted_blocks
        .binary_search_by_key(&machine.entry, |(id, _)| *id)
        .map_err(|_| ControlGraphError::MissingEntry(machine.entry))?;
    let mut block_ids = Vec::with_capacity(sorted_blocks.len());
    let mut target_offsets = Vec::with_capacity(sorted_blocks.len() + 1);
    let mut target_slots = Vec::with_capacity(sorted_blocks.len());
    target_offsets.push(0);
    for &(block_id, raw_index) in &sorted_blocks {
        block_ids.push(block_id);
        let mut unknown: Option<BlockId> = None;
        body.visit_successor_targets(raw_index, |target| {
            if unknown.is_some() {
                return;
            }
            match sorted_blocks.binary_search_by_key(&target, |(id, _)| *id) {
                Ok(target_index) => target_slots.push(target_index),
                Err(_) => unknown = Some(target),
            }
        });
        if let Some(target) = unknown {
            return Err(ControlGraphError::UnknownTarget(target));
        }
        target_offsets.push(target_slots.len());
    }
    Ok(IndexedSuccessors {
        block_ids,
        entry_index,
        target_offsets,
        target_slots,
    })
}

pub(crate) fn validate_control_graph_body(
    machine: &TerminalMachine,
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> Result<(), ControlGraphError> {
    index_machine_successors_body(machine, body).map(|_| ())
}

fn validate_indexed_control_graph(
    machine: &TerminalMachine,
) -> Result<IndexedSuccessors, ControlGraphError> {
    let indexed = index_machine_successors(machine)?;
    let mut reached = vec![false; indexed.block_ids.len()];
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
            indexed.block_ids[index],
        ));
    }
    Ok(indexed)
}

fn finished_indices_with_cycle_flag(
    entry_index: usize,
    target_offsets: &[usize],
    target_slots: &[usize],
) -> (Vec<usize>, Vec<u8>, bool) {
    let block_count = target_offsets.len().saturating_sub(1);
    // 0 = unseen, 1 = active on DFS stack, 2 = finished.
    let mut visit_state = vec![0u8; block_count];
    let mut finished = Vec::with_capacity(block_count);
    let mut has_back_edge = false;
    visit_state[entry_index] = 1;
    let mut pending = vec![(entry_index, 0usize)];
    while let Some((block_index, position)) = pending.last_mut() {
        let current = *block_index;
        let edges = &target_slots[target_offsets[current]..target_offsets[current + 1]];
        let Some(&target_index) = edges.get(*position) else {
            visit_state[current] = 2;
            finished.push(current);
            pending.pop();
            continue;
        };
        *position += 1;
        match visit_state[target_index] {
            0 => {
                visit_state[target_index] = 1;
                pending.push((target_index, 0));
            }
            1 => {
                has_back_edge = true;
            }
            _ => {}
        }
    }
    (finished, visit_state, has_back_edge)
}

fn cyclic_components_from_finished(
    indexed: &IndexedSuccessors,
    finished: Vec<usize>,
) -> Vec<Vec<BlockId>> {
    let count = indexed.block_ids.len();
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
        let root_preds =
            &incoming_slots[incoming_offsets[root_index]..incoming_offsets[root_index + 1]];
        let mut component: Option<Vec<BlockId>> = None;
        for &pred_index in root_preds {
            if !assigned[pred_index] {
                assigned[pred_index] = true;
                let members = component.get_or_insert_with(|| vec![indexed.block_ids[root_index]]);
                members.push(indexed.block_ids[pred_index]);
                pending.push(pred_index);
            }
        }
        if let Some(mut members) = component {
            while let Some(block_index) = pending.pop() {
                let predecessors = &incoming_slots
                    [incoming_offsets[block_index]..incoming_offsets[block_index + 1]];
                for &pred_index in predecessors {
                    if !assigned[pred_index] {
                        assigned[pred_index] = true;
                        members.push(indexed.block_ids[pred_index]);
                        pending.push(pred_index);
                    }
                }
            }
            if !members.is_sorted() {
                members.sort_unstable();
            }
            components.push(members);
        } else if indexed.targets_of(root_index).contains(&root_index) {
            components.push(vec![indexed.block_ids[root_index]]);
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
    let indexed = index_machine_successors(machine)?;
    let (finished, visit_state, has_back_edge) = finished_indices_with_cycle_flag(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    if finished.len() < indexed.block_ids.len()
        && let Some((index, _)) = visit_state
            .iter()
            .enumerate()
            .find(|(_, state)| **state == 0)
    {
        return Err(ControlGraphError::UnreachableBlock(
            indexed.block_ids[index],
        ));
    }
    if !has_back_edge {
        return Ok(Vec::new());
    }
    Ok(cyclic_components_from_finished(&indexed, finished))
}

pub(crate) fn validate_control_graph(machine: &TerminalMachine) -> Result<(), ControlGraphError> {
    validate_indexed_control_graph(machine).map(|_| ())
}

pub fn reverse_postorder(machine: &TerminalMachine) -> Vec<BlockId> {
    let indexed = index_machine_successors(machine).expect("validated control graph");
    let (mut finished, _, _) = finished_indices_with_cycle_flag(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    finished.reverse();
    finished
        .into_iter()
        .map(|index| indexed.block_ids[index])
        .collect()
}

pub struct DominatorTree {
    positions: Vec<(BlockId, usize)>, // Sorted by `BlockId`; maps each reached block to its RPO slot in `nodes`.
    nodes: Vec<DominanceInterval>,    // Indexed by RPO slot (`0..positions.len()`).
}

impl DominatorTree {
    fn position(&self, block: BlockId) -> Option<usize> {
        self.positions
            .binary_search_by_key(&block, |(id, _)| *id)
            .ok()
            .map(|index| self.positions[index].1)
    }

    #[inline]
    pub fn position_of(&self, block: BlockId) -> Option<usize> {
        self.position(block)
    }

    #[inline]
    pub fn dominates_positions(&self, definition: usize, use_block: usize) -> bool {
        self.nodes
            .get(definition)
            .zip(self.nodes.get(use_block))
            .is_some_and(|(definition_node, use_node)| definition_node.dominates(use_node))
    }

    #[inline]
    pub fn immediate_dominator_position(&self, position: usize) -> Option<usize> {
        self.nodes.get(position)?.immediate_dominator()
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

fn dominators_from_finished(
    indexed: &IndexedSuccessors,
    mut ordered_indices: Vec<usize>,
) -> DominatorTree {
    ordered_indices.reverse();
    let count = ordered_indices.len();
    let mut rpo_of_slot = vec![u32::MAX; indexed.block_ids.len()];
    for (rpo_pos, &slot) in ordered_indices.iter().enumerate() {
        rpo_of_slot[slot] = rpo_pos as u32;
    }
    // `indexed.block_ids` is already sorted by `BlockId`, so filtering to reached
    // blocks yields `positions` sorted by `BlockId` without a second sort.
    let mut positions = Vec::with_capacity(count);
    for (slot, &block_id) in indexed.block_ids.iter().enumerate() {
        let rpo_pos = rpo_of_slot[slot];
        if rpo_pos != u32::MAX {
            positions.push((block_id, rpo_pos as usize));
        }
    }
    // Two-pass flat `u32` CSR transpose of reached edges into RPO coordinates.
    let mut predecessor_offsets = vec![0u32; count + 1];
    for (slot, &source_position) in rpo_of_slot.iter().enumerate() {
        if source_position == u32::MAX {
            continue;
        }
        for &target_slot in indexed.targets_of(slot) {
            let target_position = rpo_of_slot[target_slot];
            if target_position != u32::MAX {
                predecessor_offsets[target_position as usize + 1] += 1;
            }
        }
    }
    for target in 0..count {
        predecessor_offsets[target + 1] += predecessor_offsets[target];
    }
    let total_edges = predecessor_offsets[count] as usize;
    let mut predecessors = vec![0u32; total_edges];
    for (slot, &source_position) in rpo_of_slot.iter().enumerate() {
        if source_position == u32::MAX {
            continue;
        }
        for &target_slot in indexed.targets_of(slot) {
            let target_position = rpo_of_slot[target_slot];
            if target_position != u32::MAX {
                let insert_position = predecessor_offsets[target_position as usize] as usize;
                predecessors[insert_position] = source_position;
                predecessor_offsets[target_position as usize] = (insert_position + 1) as u32;
            }
        }
    }
    predecessor_offsets.copy_within(0..count, 1);
    predecessor_offsets[0] = 0;
    let nodes = dominance::dominance_forest_rpo_u32_csr(&predecessor_offsets, &predecessors, count)
        .expect("the validated machine graph is reachable in reverse postorder");
    DominatorTree { positions, nodes }
}

pub fn checked_dominators(machine: &TerminalMachine) -> Result<DominatorTree, ControlGraphError> {
    checked_dominators_body(
        machine,
        crate::module_analyses::body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

pub(crate) fn checked_dominators_body(
    machine: &TerminalMachine,
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> Result<DominatorTree, ControlGraphError> {
    let indexed = index_machine_successors_body(machine, body)?;
    let (finished, visit_state, _) = finished_indices_with_cycle_flag(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    if finished.len() < indexed.block_ids.len()
        && let Some((index, _)) = visit_state
            .iter()
            .enumerate()
            .find(|(_, state)| **state == 0)
    {
        return Err(ControlGraphError::UnreachableBlock(
            indexed.block_ids[index],
        ));
    }
    Ok(dominators_from_finished(&indexed, finished))
}

pub fn dominators(machine: &TerminalMachine) -> DominatorTree {
    dominators_body(
        machine,
        crate::module_analyses::body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

pub(crate) fn dominators_body(
    machine: &TerminalMachine,
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> DominatorTree {
    let indexed = index_machine_successors_body(machine, body).expect("validated control graph");
    let (finished, _, _) = finished_indices_with_cycle_flag(
        indexed.entry_index,
        &indexed.target_offsets,
        &indexed.target_slots,
    );
    dominators_from_finished(&indexed, finished)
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

#[cfg(test)]
mod tests {
    use super::{
        NormalCompletionDisposition, NormalCompletionGraph, normal_completion_possible_in,
    };
    use semantic_vocabulary::{BlockId, MachineId};

    struct ChainGraph {
        node_count: u64,
        return_at_end: bool,
    }

    impl NormalCompletionGraph for ChainGraph {
        type Error = ();

        fn entry(&mut self, _machine: MachineId) -> Result<BlockId, Self::Error> {
            Ok(BlockId::new(1).expect("nonzero block"))
        }

        fn disposition(
            &self,
            _machine: MachineId,
            block: BlockId,
        ) -> Result<NormalCompletionDisposition, Self::Error> {
            let current = block.get();
            if current >= self.node_count {
                if self.return_at_end {
                    Ok(NormalCompletionDisposition::Return)
                } else {
                    Ok(NormalCompletionDisposition::Successors(vec![
                        BlockId::new(1).expect("nonzero block"),
                    ]))
                }
            } else {
                Ok(NormalCompletionDisposition::Successors(vec![
                    BlockId::new(current + 1).expect("nonzero block"),
                    BlockId::new(1).expect("nonzero block"),
                ]))
            }
        }
    }

    #[test]
    fn normal_completion_visited_set_handles_cycles_past_inline_limit() {
        let initial = MachineId::new(1).expect("nonzero machine");
        let mut looping = ChainGraph {
            node_count: 28,
            return_at_end: false,
        };
        assert_eq!(
            normal_completion_possible_in(&mut looping, initial),
            Ok(false)
        );

        let mut returning = ChainGraph {
            node_count: 28,
            return_at_end: true,
        };
        assert_eq!(
            normal_completion_possible_in(&mut returning, initial),
            Ok(true)
        );
    }

    #[test]
    fn machine_block_index_pool_registers_sorts_and_looks_up_per_machine() {
        let mut pool = super::MachineBlockIndexPool::new(3);
        let block_1 = BlockId::new(1).expect("nonzero block");
        let block_5 = BlockId::new(5).expect("nonzero block");
        let block_9 = BlockId::new(9).expect("nonzero block");
        let block_20 = BlockId::new(20).expect("nonzero block");

        assert!(!pool.is_registered(0));
        assert_eq!(pool.lookup(0, block_1), None);

        // Unsorted block IDs for machine 0 and sorted IDs for machine 2.
        pool.register(0, [block_9, block_1, block_5]);
        pool.register(2, [block_5, block_20]);

        assert!(pool.is_registered(0));
        assert!(!pool.is_registered(1));
        assert!(pool.is_registered(2));

        assert_eq!(pool.lookup(0, block_9), Some(Some(0)));
        assert_eq!(pool.lookup(0, block_1), Some(Some(1)));
        assert_eq!(pool.lookup(0, block_5), Some(Some(2)));
        assert_eq!(pool.lookup(0, block_20), Some(None));
        assert_eq!(pool.lookup(1, block_1), None);
        assert_eq!(pool.lookup(2, block_5), Some(Some(0)));
        assert_eq!(pool.lookup(2, block_20), Some(Some(1)));
    }
}
