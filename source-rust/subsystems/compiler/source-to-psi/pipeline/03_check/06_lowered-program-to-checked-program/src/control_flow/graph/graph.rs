// Control-flow topology, dominance forest, and program-point ordering for one
// lowered machine (fact_validity.md).
//
// `Graph::new` builds a flat CSR representation of both incoming and outgoing
// table edges in two linear passes (degree count -> prefix sum -> scatter),
// validates dense 1-based block identities and unique operation placements, and
// delegates to `roots::virtual_entries` plus `dominance_forest_csr` to produce
// a linear-size interval dominance forest (`DominanceInterval` per block).
// Cyclic blocks are precomputed once via `csr_scc::cyclic_blocks_csr`.
//
// `dominates(available, used)` compares two `ProgramPoint`s in O(1):
// - Within a block: `BlockEntry` is position 0, `AfterOperation` is
//   `operation_index + 1`, cleanup points sit at `block_end` and order among
//   themselves by `(action_ordinal, is_after)` only on the same edge, and
//   `Edge` sits at `usize::MAX`.
// - Across blocks: an `Edge` (or cleanup on that edge) dominates a downstream
//   point only when its target block has a single incoming edge and is not a
//   virtual entry root (`depth() != 1`); otherwise a backedge could invent a
//   premise on the first visit to the machine or a disconnected source SCC.

// Scope boundary: `Graph` intentionally builds from `tables.edges`, not only
// from edges owned by block terminators. Extra table edges still participate
// and conservatively remove dominance/availability so unowned paths cannot
// slip past proof checks.

// Provenance: exhaustive 4-block verification against an independent
// transitive-closure path-exclusion oracle, randomized larger-graph checks,
// and an ignored scaling driver live in `tests.rs`.

use crate::storage::places::InlineBitset;
use semantic_vocabulary::{BlockId, EdgeId, MachineId};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::TerminalMachine;
use terminal_semantics::control_graph::{DominanceInterval, dominance_forest_csr};

mod roots;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
struct OperationLocation {
    block_raw: u32, // 1-based BlockId; 0 is the EMPTY sentinel to keep this 8 bytes without an Option tag.
    position: u32,  // 0-based index within the owning block's operations slice.
}

impl OperationLocation {
    const EMPTY: Self = Self {
        block_raw: 0,
        position: 0,
    };

    #[inline]
    fn is_occupied(self) -> bool {
        self.block_raw != 0
    }

    #[inline]
    fn get(self) -> Option<(BlockId, usize)> {
        let block = BlockId::new(u64::from(self.block_raw))?;
        Some((block, self.position as usize))
    }
}

const _: () = assert!(std::mem::size_of::<OperationLocation>() == 8);

pub(crate) struct Graph {
    machine: MachineId,
    dominance: Vec<DominanceInterval>, // Indexed by dense block slot (BlockId - 1); depth 1 marks virtual roots.
    operations: Vec<OperationLocation>, // Indexed by OperationId - 1; EMPTY if that id is absent.
    incoming_offsets: Vec<usize>, // CSR offsets for predecessor_blocks and incoming_edges (length block_count + 1).
    predecessor_blocks: Vec<BlockId>, // Every incoming source block in table order, including repeated sources.
    incoming_edges: Vec<EdgeId>,      // Aligned 1:1 with predecessor_blocks.
    ordered: std::sync::Arc<[BlockId]>, // Entry-first DFS reverse postorder for consumer walks.
    entry: BlockId,
    tables_edges: Vec<(BlockId, Destination)>, // Indexed by EdgeId - 1; mirrors tables.edges for O(1) lookup.
    cleanup_counts: std::sync::Arc<[u32]>, // Indexed by EdgeId - 1; number of cleanup actions attached to that edge.
    block_ends: std::sync::Arc<[u32]>, // Indexed by dense block slot; operation count (position of cleanup points).
    cyclic_blocks: InlineBitset,       // Dense block slots participating in any control-flow cycle.
    vector_control_writes: std::sync::Arc<[(BlockId, usize)]>, // (block, position + 1) of CR0/CR4 writes that invalidate CpuSupports facts (assembly.md:353-357).
}

fn index(raw: u64) -> usize {
    usize::try_from(raw - 1).unwrap_or(usize::MAX)
}

impl Graph {
    pub(crate) fn new(
        machine: MachineId,
        lowered: &TerminalMachine,
        tables: &MachineTables,
    ) -> Checked<Self> {
        let refuse = |detail: &str| Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            source_span: None,
            detail: Box::from(detail),
            obligation: None,
        };
        let count = lowered.blocks.len();
        if u32::try_from(count).is_err() {
            return Err(refuse("block count exceeds u32 capacity"));
        }
        let mut block_ends = Vec::with_capacity(count);
        let mut total_operations = 0usize;
        for (position, block) in lowered.blocks.iter().enumerate() {
            if index(block.id.get()) != position {
                return Err(refuse("blocks are not dense in identity order"));
            }
            let op_len = block.operations.len();
            let op_len_u32 =
                u32::try_from(op_len).map_err(|_| refuse("block operation count exceeds u32"))?;
            block_ends.push(op_len_u32);
            total_operations += op_len;
        }
        if index(lowered.entry.get()) >= count {
            return Err(refuse("entry block is past the end"));
        }
        let mut operations: Vec<OperationLocation> =
            vec![OperationLocation::EMPTY; total_operations];
        let mut vector_control_writes: Vec<(BlockId, usize)> = Vec::new();
        for block in &lowered.blocks {
            let block_raw =
                u32::try_from(block.id.get()).map_err(|_| refuse("block identity exceeds u32"))?;
            for (position, operation) in block.operations.iter().enumerate() {
                let slot = index(operation.id.get());
                if operations.len() <= slot {
                    operations.resize(slot + 1, OperationLocation::EMPTY);
                }
                if operations[slot].is_occupied() {
                    return Err(refuse("an operation appears twice"));
                }
                operations[slot] = OperationLocation {
                    block_raw,
                    position: position as u32,
                };
                if matches!(
                    operation.kind,
                    terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::Write {
                            register: terminal_psi::SystemRegister::Control(
                                terminal_psi::ControlRegister::Cr0
                                    | terminal_psi::ControlRegister::Cr4,
                            ),
                            ..
                        },
                        ..
                    }
                ) {
                    vector_control_writes.push((block.id, position + 1));
                }
            }
        }
        // Pass 1: validate edge endpoints and count CSR degrees for both incoming and outgoing block edges.
        let mut incoming_offsets = vec![0usize; count + 1];
        let mut succ_offsets = vec![0usize; count + 1];
        let mut tables_edges = Vec::with_capacity(tables.edges.len());
        for (_, edge) in tables.edges.iter() {
            let source_slot = index(edge.source.get());
            if source_slot >= count {
                return Err(refuse("edge leaves a block past the end"));
            }
            if let Destination::Block(target) = edge.destination {
                let destination_slot = index(target.get());
                if destination_slot >= count {
                    return Err(refuse("edge enters a block past the end"));
                }
                incoming_offsets[destination_slot + 1] += 1;
                succ_offsets[source_slot + 1] += 1;
            }
            tables_edges.push((edge.source, edge.destination));
        }
        // Prefix sum both CSR offset arrays and scatter aligned predecessor/edge and successor slices in pass 2.
        for slot in 0..count {
            incoming_offsets[slot + 1] += incoming_offsets[slot];
            succ_offsets[slot + 1] += succ_offsets[slot];
        }
        let total_block_edges = incoming_offsets[count];
        let (predecessor_blocks, incoming_edges, succ_targets) = if total_block_edges == 0 {
            (Vec::new(), Vec::new(), Vec::new())
        } else {
            let mut pred_cursor = incoming_offsets[..count].to_vec();
            let mut succ_cursor = succ_offsets[..count].to_vec();
            let mut predecessor_blocks = vec![lowered.entry; total_block_edges];
            let mut incoming_edges = vec![EdgeId::new(1).unwrap(); total_block_edges];
            let mut succ_targets = vec![lowered.entry; total_block_edges];
            for (id, edge) in tables.edges.iter() {
                if let Destination::Block(target) = edge.destination {
                    let p_slot = &mut pred_cursor[index(target.get())];
                    predecessor_blocks[*p_slot] = edge.source;
                    incoming_edges[*p_slot] = id;
                    *p_slot += 1;
                    let s_slot = &mut succ_cursor[index(edge.source.get())];
                    succ_targets[*s_slot] = target;
                    *s_slot += 1;
                }
            }
            (predecessor_blocks, incoming_edges, succ_targets)
        };
        let mut cleanup_counts = vec![0u32; tables_edges.len()];
        for block in &lowered.blocks {
            for (edge, actions) in block.terminator.cleanup_rosters() {
                if actions.is_empty() {
                    continue;
                }
                let count = cleanup_counts
                    .get_mut(index(edge.get()))
                    .ok_or_else(|| refuse("cleanup edge is outside the graph"))?;
                if tables_edges[index(edge.get())].0 != block.id {
                    return Err(refuse("cleanup edge belongs to another block"));
                }
                *count = u32::try_from(actions.len())
                    .map_err(|_| refuse("cleanup roster exceeds u32 capacity"))?;
            }
        }
        let ordered = ordered_blocks(
            std::iter::once(lowered.entry).chain(
                (1..=count).map(|raw| BlockId::new(raw as u64).expect("dense block identity")),
            ),
            &succ_offsets,
            &succ_targets,
        );
        let (roots, has_disconnected_roots) = roots::virtual_entries(
            lowered.entry,
            &incoming_offsets,
            &predecessor_blocks,
            &succ_offsets,
            &succ_targets,
            &ordered,
        );
        // The legacy traversal may start inside a disconnected downstream
        // component before visiting its source. Keep that consumer order, but
        // dominance needs the actual reverse postorder of the virtual entries.
        let disconnected_order = has_disconnected_roots.then(|| {
            ordered_blocks(
                roots
                    .iter()
                    .enumerate()
                    .filter(|(_, root)| **root)
                    .map(|(slot, _)| BlockId::new(slot as u64 + 1).expect("dense block identity")),
                &succ_offsets,
                &succ_targets,
            )
        });
        let dominance_order = disconnected_order.as_deref().unwrap_or(&ordered);
        let incoming_sources: Vec<usize> = predecessor_blocks
            .iter()
            .map(|block| index(block.get()))
            .collect();
        let ordered_positions: Vec<_> = dominance_order
            .iter()
            .map(|block| index(block.get()))
            .collect();
        let dominance = dominance_forest_csr(
            &incoming_offsets,
            &incoming_sources,
            &ordered_positions,
            &roots,
        )
        .ok_or_else(|| refuse("control graph has no complete dominance forest"))?;
        let cyclic_blocks =
            crate::control_flow::csr_scc::cyclic_blocks_csr(&succ_offsets, &succ_targets, &ordered);
        Ok(Self {
            machine,
            dominance,
            operations,
            incoming_offsets,
            predecessor_blocks,
            incoming_edges,
            ordered: std::sync::Arc::from(ordered),
            entry: lowered.entry,
            tables_edges,
            cleanup_counts: std::sync::Arc::from(cleanup_counts),
            block_ends: std::sync::Arc::from(block_ends),
            cyclic_blocks,
            vector_control_writes: std::sync::Arc::from(vector_control_writes),
        })
    }

    #[inline]
    pub(crate) fn has_vector_control_writes(&self) -> bool {
        !self.vector_control_writes.is_empty()
    }

    /// Whether any vector-enablement control-register write (`CR0`/`CR4`) can
    /// execute on a control-flow path after `from_point` and at or before
    /// `(to_block, to_pos)` (wiki/spec/language/assembly.md:353-357).
    pub(crate) fn vector_control_write_between(
        &self,
        from_point: ProgramPoint,
        to_block: BlockId,
        to_pos: usize,
    ) -> bool {
        if self.vector_control_writes.is_empty() {
            return false;
        }
        let Ok((from_block, from_pos)) = self.locate(from_point) else {
            return true;
        };
        if from_block == to_block
            && self
                .vector_control_writes
                .iter()
                .any(|&(write_block, write_pos)| {
                    write_block == to_block && write_pos > from_pos && write_pos <= to_pos
                })
        {
            return true;
        }
        if from_block != to_block
            && self
                .vector_control_writes
                .iter()
                .any(|&(write_block, write_pos)| write_block == to_block && write_pos <= to_pos)
        {
            return true;
        }
        let block_count = self.block_count();
        let mut visited = vec![false; block_count];
        let mut worklist = Vec::new();
        if let Ok(preds) = self.predecessors(to_block) {
            for &pred in preds {
                let slot = index(pred.get());
                if slot < block_count && !visited[slot] {
                    visited[slot] = true;
                    worklist.push(pred);
                }
            }
        }
        while let Some(block) = worklist.pop() {
            if block == from_block {
                if self
                    .vector_control_writes
                    .iter()
                    .any(|&(write_block, write_pos)| {
                        write_block == from_block && write_pos > from_pos
                    })
                {
                    return true;
                }
                continue;
            }
            if self
                .vector_control_writes
                .iter()
                .any(|&(write_block, _)| write_block == block)
            {
                return true;
            }
            if let Ok(preds) = self.predecessors(block) {
                for &pred in preds {
                    let slot = index(pred.get());
                    if slot < block_count && !visited[slot] {
                        visited[slot] = true;
                        worklist.push(pred);
                    }
                }
            }
        }
        false
    }

    fn refuse(&self, concerns: Construct) -> Refusal {
        Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(self.machine, concerns),
            source_span: None,
            detail: Box::from("program point is not in this machine"),
            obligation: None,
        }
    }

    pub(crate) fn entry(&self) -> BlockId {
        self.entry
    }
    /// Whether every control-flow path from the virtual root to `block` enters
    /// through `self.entry` (so `block` is reachable from `entry` and has no
    /// disconnected entry root reaching it).
    pub(crate) fn dominated_by_entry(&self, block: BlockId) -> Checked<bool> {
        let entry_slot = index(self.entry.get());
        let block_slot = index(block.get());
        let block_dom = self
            .dominance
            .get(block_slot)
            .ok_or_else(|| self.refuse(Construct::Block(block)))?;
        Ok(self.dominance[entry_slot].dominates(block_dom))
    }
    pub(crate) fn block_count(&self) -> usize {
        self.incoming_offsets.len().saturating_sub(1)
    }
    /// Whether `block` belongs to a control-flow cycle in the table-edge graph.
    pub(crate) fn in_cycle(&self, block: BlockId) -> Checked<bool> {
        let slot = index(block.get());
        if slot >= self.block_count() {
            return Err(self.refuse(Construct::Block(block)));
        }
        Ok(self.cyclic_blocks.contains(slot))
    }
    /// One past the largest operation identity the machine holds.
    pub(crate) fn operation_count(&self) -> usize {
        self.operations.len()
    }
    /// The source block of every edge that enters `block`.
    pub(crate) fn predecessors(&self, block: BlockId) -> Checked<&[BlockId]> {
        let slot = index(block.get());
        let end = self
            .incoming_offsets
            .get(slot.saturating_add(1))
            .ok_or_else(|| self.refuse(Construct::Block(block)))?;
        Ok(&self.predecessor_blocks[self.incoming_offsets[slot]..*end])
    }
    pub(crate) fn incoming_edges(&self, block: BlockId) -> Checked<&[EdgeId]> {
        let slot = index(block.get());
        let end = self
            .incoming_offsets
            .get(slot.saturating_add(1))
            .ok_or_else(|| self.refuse(Construct::Block(block)))?;
        Ok(&self.incoming_edges[self.incoming_offsets[slot]..*end])
    }
    /// Preserve the entry-first DFS forest's reverse finish order. Consumers
    /// borrow the prepared order instead of reconstructing table-edge topology.
    pub(crate) fn reverse_postorder(&self) -> Checked<&[BlockId]> {
        Ok(&self.ordered)
    }

    /// Entry is before every operation, a normal successor is after its
    /// operation, and an outgoing edge is after them all.
    pub(crate) fn locate(&self, point: ProgramPoint) -> Checked<(BlockId, usize)> {
        let (block, position, _) = self.locate_with_dominance(point)?;
        Ok((block, position))
    }

    /// Keep the checked block association through the query instead of
    /// resolving each interval again after locating the two program points.
    fn locate_with_dominance(
        &self,
        point: ProgramPoint,
    ) -> Checked<(BlockId, usize, &DominanceInterval)> {
        let (block, position) = match point {
            ProgramPoint::BlockEntry(block) => (block, 0),
            ProgramPoint::AfterOperation(operation) => self
                .operations
                .get(index(operation.get()))
                .copied()
                .and_then(OperationLocation::get)
                .map(|(block, position)| (block, position + 1))
                .ok_or_else(|| self.refuse(Construct::Operation(operation)))?,
            ProgramPoint::BeforeCleanup {
                edge,
                action_ordinal,
            }
            | ProgramPoint::AfterCleanup {
                edge,
                action_ordinal,
            } => {
                if !self
                    .cleanup_counts
                    .get(index(edge.get()))
                    .is_some_and(|count| action_ordinal < *count)
                {
                    return Err(self.refuse(Construct::Edge(edge)));
                }
                let source = self
                    .tables_edges
                    .get(index(edge.get()))
                    .ok_or_else(|| self.refuse(Construct::Edge(edge)))?
                    .0;
                (source, self.block_ends[index(source.get())] as usize)
            }
            ProgramPoint::Edge(edge) => self
                .tables_edges
                .get(index(edge.get()))
                .map(|(source, _)| (*source, usize::MAX))
                .ok_or_else(|| self.refuse(Construct::Edge(edge)))?,
        };
        let dominance = self
            .dominance
            .get(index(block.get()))
            .ok_or_else(|| self.refuse(Construct::Block(block)))?;
        Ok((block, position, dominance))
    }

    fn predecessor_count(&self, target: BlockId) -> usize {
        let slot = index(target.get());
        self.incoming_offsets[slot + 1] - self.incoming_offsets[slot]
    }

    /// Whether every path to `used` passes `available` first.
    pub(crate) fn dominates(&self, available: ProgramPoint, used: ProgramPoint) -> Checked<bool> {
        let (used_block, used_position, used_dominance) = self.locate_with_dominance(used)?;
        if available == used {
            return Ok(true);
        }
        let (block, position, dominance) = self.locate_with_dominance(available)?;
        let cleanup = |point| match point {
            ProgramPoint::BeforeCleanup {
                edge,
                action_ordinal,
            } => Some((edge, action_ordinal, false)),
            ProgramPoint::AfterCleanup {
                edge,
                action_ordinal,
            } => Some((edge, action_ordinal, true)),
            ProgramPoint::BlockEntry(_)
            | ProgramPoint::AfterOperation(_)
            | ProgramPoint::Edge(_) => None,
        };
        if let Some((edge, ordinal, after)) = cleanup(available) {
            if let Some((used_edge, used_ordinal, used_after)) = cleanup(used)
                && edge == used_edge
            {
                return Ok((ordinal, after) <= (used_ordinal, used_after));
            }
            if let ProgramPoint::Edge(used_edge) = used
                && edge == used_edge
            {
                return Ok(true);
            }
            if block == used_block {
                return Ok(false);
            }
            let (_, destination) = self.tables_edges[index(edge.get())];
            let Destination::Block(target) = destination else {
                return Ok(false);
            };
            return Ok(self.predecessor_count(target) == 1
                && self.dominance[index(target.get())].depth() != 1
                && self.dominance[index(target.get())].dominates(used_dominance));
        }
        if let (ProgramPoint::Edge(edge), Some((used_edge, _, _))) = (available, cleanup(used))
            && (edge == used_edge || block == used_block)
        {
            return Ok(false);
        }
        if let ProgramPoint::Edge(edge) = available {
            let (_, destination) = self
                .tables_edges
                .get(index(edge.get()))
                .ok_or_else(|| self.refuse(Construct::Edge(edge)))?;
            let Destination::Block(target) = destination else {
                return Ok(false);
            };
            // A real edge supplies a premise only if it is the sole way in.
            // Virtual entries also count: a backedge cannot establish a fact
            // on the first visit to the machine or a disconnected source SCC.
            if self.predecessor_count(*target) != 1
                || self.dominance[index(target.get())].depth() == 1
            {
                return Ok(false);
            }
            return Ok(self.dominance[index(target.get())].dominates(used_dominance));
        }
        if block == used_block {
            return Ok(position <= used_position);
        }
        Ok(dominance.dominates(used_dominance))
    }

    /// Test many points against the same set of block entries. Dominance
    /// subtrees are contiguous and either disjoint or nested. Retain the
    /// outermost intervals so only the last preceding root can cover a point.
    pub(crate) fn entry_dominance<'graph>(
        &'graph self,
        entries: &[BlockId],
    ) -> Checked<impl Fn(ProgramPoint) -> Checked<bool> + use<'graph>> {
        let mut roots = Vec::with_capacity(entries.len());
        for &block in entries {
            roots.push(self.dominance_of(block)?);
        }
        roots.sort_unstable_by_key(|root| root.traversal_start());
        roots.dedup_by(|later, earlier| earlier.dominates(later));
        Ok(move |point| {
            let (_, _, used) = self.locate_with_dominance(point)?;
            let end =
                roots.partition_point(|root| root.traversal_start() <= used.traversal_start());
            Ok(end != 0 && roots[end - 1].dominates(used))
        })
    }

    pub(crate) fn immediate_dominator(&self, block: BlockId) -> Checked<Option<BlockId>> {
        Ok(self
            .dominance_of(block)?
            .immediate_dominator()
            .map(|slot| BlockId::new(slot as u64 + 1).expect("dense block identity")))
    }

    pub(crate) fn dominance_of(&self, block: BlockId) -> Checked<&DominanceInterval> {
        self.dominance
            .get(index(block.get()))
            .ok_or_else(|| self.refuse(Construct::Block(block)))
    }

    pub(crate) fn locate_with_dominance_info(
        &self,
        point: ProgramPoint,
    ) -> Checked<(BlockId, usize, &DominanceInterval)> {
        self.locate_with_dominance(point)
    }

    pub(crate) fn edge_dominator(
        &self,
        edge: semantic_vocabulary::EdgeId,
    ) -> Checked<Option<BlockId>> {
        let (_, destination) = self
            .tables_edges
            .get(index(edge.get()))
            .ok_or_else(|| self.refuse(Construct::Edge(edge)))?;
        let Destination::Block(target) = destination else {
            return Ok(None);
        };
        if self.predecessor_count(*target) != 1 || self.dominance[index(target.get())].depth() == 1
        {
            return Ok(None);
        }
        Ok(Some(*target))
    }
}

fn ordered_blocks(
    roots: impl Iterator<Item = BlockId>,
    succ_offsets: &[usize],
    succ_targets: &[BlockId],
) -> Vec<BlockId> {
    let count = succ_offsets.len().saturating_sub(1);
    let mut visited = InlineBitset::new();
    let mut postorder = Vec::with_capacity(count);
    let mut pending = Vec::new();
    for root in roots {
        if !visited.insert(index(root.get())) {
            continue;
        }
        pending.push((root, 0));
        while let Some((block, next)) = pending.last_mut() {
            let slot = index(block.get());
            let successors = &succ_targets[succ_offsets[slot]..succ_offsets[slot + 1]];
            if let Some(&successor) = successors.get(*next) {
                *next += 1;
                if visited.insert(index(successor.get())) {
                    pending.push((successor, 0));
                }
            } else {
                postorder.push(*block);
                pending.pop();
            }
        }
    }
    postorder.reverse();
    postorder
}
