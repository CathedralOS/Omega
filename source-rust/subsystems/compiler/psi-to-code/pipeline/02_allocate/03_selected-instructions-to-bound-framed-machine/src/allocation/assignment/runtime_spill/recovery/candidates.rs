// Support submodule for `runtime_spill::recovery`: enumerates spill/split/remat
// candidates, computes natural and Tarjan-SCC loop topologies, and builds
// `BatchFunctionIndex` for per-function interference and on-demand loop-use queries.

use crate::register_mask::RegisterMask;
use register_homes::PostAllocationSelectedTransformation;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FunctionLiveRanges, LiveRangeFragment, LiveRangePoint, SelectedBlockId, SelectedFunction,
    SelectedInstructionPlan, VirtualRegisterId, VirtualRegisterOrigin, terminator_successors,
};

pub(crate) fn candidates(
    plan: &SelectedInstructionPlan,
    function: usize,
) -> Vec<(usize, VirtualRegisterId)> {
    let Some(body) = plan.functions.get(function) else {
        return Vec::new();
    };
    let mut instruction_count = 0usize;
    let mut maximum_instruction_id = 0usize;
    for block in &body.blocks {
        instruction_count += block.instructions.len();
        for instruction in &block.instructions {
            maximum_instruction_id = maximum_instruction_id.max(instruction.id.0 as usize);
        }
    }
    let dense_limit = instruction_count.saturating_mul(4).saturating_add(256);
    let instruction_locations = if maximum_instruction_id <= dense_limit {
        let mut locations_by_instruction = vec![(u32::MAX, u32::MAX); maximum_instruction_id + 1];
        for (block_index, block) in body.blocks.iter().enumerate() {
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                locations_by_instruction[instruction.id.0 as usize] =
                    (block_index as u32, instruction_index as u32);
            }
        }
        Some(locations_by_instruction)
    } else {
        None
    };
    body.virtual_registers
        .iter()
        .filter(|register| {
            is_recovery_candidate_indexed(body, register, instruction_locations.as_deref())
        })
        .map(|register| (function, register.id))
        .collect()
}

/// Whether a spill, split or rematerialization might relieve pressure by
/// rewriting `register`. Selection scratch qualifies in three shapes: a
/// 128-bit packed vector (spills to a 16-byte slot), a fixed-width scalar
/// integer in a general-purpose register (such as wide-width integer limb
/// intermediates, spilling to an 8-byte slot), and a `FrameAddress` result
/// (rematerializes before each use).
pub(super) fn is_recovery_candidate(
    body: &selected_instructions::SelectedFunction,
    register: &selected_instructions::VirtualRegister,
) -> bool {
    is_recovery_candidate_indexed(body, register, None)
}

fn is_recovery_candidate_indexed(
    body: &selected_instructions::SelectedFunction,
    register: &selected_instructions::VirtualRegister,
    instruction_locations: Option<&[(u32, u32)]>,
) -> bool {
    if crate::allocation::rewrites::runtime_spill::is_foreign_call_return_transport(body, register)
    {
        return false;
    }
    match register.origin {
        VirtualRegisterOrigin::InstructionResult { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => true,
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            let def_instruction = if let Some(locations_by_instruction) = instruction_locations {
                locations_by_instruction
                    .get(instruction.0 as usize)
                    .filter(|&&(block_index, _)| block_index != u32::MAX)
                    .and_then(|&(block_index, instruction_index)| {
                        body.blocks[block_index as usize]
                            .instructions
                            .get(instruction_index as usize)
                    })
            } else {
                body.blocks
                    .instruction_block(instruction)
                    .and_then(|block| {
                        let index = body.blocks.instruction_index_in_block(block, instruction)?;
                        body.blocks[block].instructions.get(index)
                    })
            };
            register.scalar_type.as_integer().is_some_and(|integer| {
                matches!(integer.bits(), Some(8 | 16 | 32 | 64 | 128 | 256 | 512))
            }) || (matches!(
                register.scalar_type,
                semantic_vocabulary::ScalarType::IeeeFloat(_)
            ) && def_instruction.is_some_and(|inst| {
                crate::allocation::rewrites::runtime_spill::is_scalar_float_scratch_def(body, inst)
            })) || def_instruction.is_some_and(|inst| {
                matches!(
                    inst.kind,
                    selected_instructions::SelectedInstructionKind::FrameAddress { .. }
                )
            }) || body.is_entry_register(register)
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. } => body.is_entry_register(register),
    }
}

pub(crate) fn transformations(
    prefix: &[PostAllocationSelectedTransformation],
    recorded: &[PostAllocationSelectedTransformation],
) -> Vec<PostAllocationSelectedTransformation> {
    prefix.iter().chain(recorded).cloned().collect()
}

#[derive(Clone, Copy, Default)]
struct RegisterIndexEntry {
    live_points: u64,
    degree: u32,
    occurrence_count: u32,
    neighbor_start: u32,
    neighbor_end: u32,
    zero_relief: bool,
}

#[derive(Clone, Copy, Default)]
struct RegisterBuildScratch {
    cursor: u32,
    row_unsorted: bool,
    in_edge_transfer: bool,
}

struct LoopUseSlot {
    transfer_loop_uses: u64,
    reg_to_range: u32,
    cached: std::cell::Cell<u64>,
}

impl LoopUseSlot {
    #[inline]
    fn empty() -> Self {
        Self {
            transfer_loop_uses: 0,
            reg_to_range: u32::MAX,
            cached: std::cell::Cell::new(LoopUseIndex::UNCOMPUTED),
        }
    }
}

/// Reusable CSR graph buffers transferred between `BatchFunctionIndexScratch` and `BatchFunctionIndex`.
#[derive(Default)]
struct BatchGraphBuffers {
    registers: Vec<RegisterIndexEntry>, // Interference degree, CSR neighbor range, live-range span, occurrence count, and zero-relief flag per `VirtualRegisterId`.
    indexed_bits: Vec<u64>, // Focus bitset words when `has_indexed_bits` is true; capacity kept across rounds.
    neighbor_targets: Vec<VirtualRegisterId>, // Sorted interference neighbors for indexed registers.
}

/// Reusable loop-use buffers transferred between `BatchFunctionIndexScratch` and `LoopUseIndex`.
#[derive(Default)]
struct LoopUseBuffers {
    loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)>, // `(start, end, weight)` for blocks with `depth > 0` when `domains_sorted` holds.
    slots: Vec<LoopUseSlot>, // Per-register edge-transfer loop weight, dense range index (`u32::MAX` if absent), and memoized loop-use score.
}

/// Reusable scratch buffers for rebuilding `BatchFunctionIndex` across spill rounds.
#[derive(Default)]
pub(super) struct BatchFunctionIndexScratch {
    graph: BatchGraphBuffers,
    build_scratch: Vec<RegisterBuildScratch>,
    loop_use: LoopUseBuffers,
}

impl BatchFunctionIndexScratch {
    pub(super) fn recycle(&mut self, mut index: BatchFunctionIndex) {
        self.graph = index.graph;
        index.loop_use_index.buffers.slots.clear();
        self.loop_use = index.loop_use_index.buffers;
    }
}

pub(crate) struct BatchFunctionIndex {
    pub(super) components: crate::allocation::assignment::same_home::SameHomeComponents, // Tied-register union-find components for this function.
    graph: BatchGraphBuffers,
    pub(super) pressure_count: usize, // Failed homes at the start of this placement round.
    has_indexed_bits: bool,           // When false, every register has a CSR row in `graph`.
    extra_neighbors: std::cell::RefCell<ExtraNeighborTable>, // Lazy fallback neighbor cache for registers excluded by `graph.indexed_bits`.
    loop_use_index: LoopUseIndex, // Lazy depth-weighted loop-use scorer queried only on failing neighborhoods.
    pub(super) topology: std::sync::Arc<LoopTopology>, // Natural + SCC loop depths and exit edges shared with `next_use`.
    component_unit_masks: Vec<RegisterMask>, // Per-component-leader physical register unit bitmask from common legality candidate views; empty when legality/model metadata was not supplied.
}

/// On-demand per-register loop-use scorer. Spill recovery queries only the
/// small neighborhood of the failed component (typically tens of registers)
/// rather than all virtual registers in the function.
struct LoopUseIndex {
    topology: std::sync::Arc<LoopTopology>, // Shared natural + SCC loop depths; empty `depths` when acyclic.
    domains_sorted: bool, // True when `block_domains` are monotonic in `(start, end)` for cursor/binary search.
    domain_min: LiveRangePoint, // Lowest point covered by `block_domains` (fast-path guard).
    domain_max: LiveRangePoint, // Exclusive upper bound of `block_domains`.
    buffers: LoopUseBuffers,
}

impl LoopUseIndex {
    const UNCOMPUTED: u64 = u64::MAX;

    fn rebuild(
        mut self,
        ranges: &FunctionLiveRanges,
        topology: std::sync::Arc<LoopTopology>,
    ) -> Self {
        let depths = &topology.depths;
        if depths.is_empty() {
            self.topology = topology;
            self.domains_sorted = false;
            self.buffers.loop_domains.clear();
            self.domain_min = LiveRangePoint(0);
            self.domain_max = LiveRangePoint(0);
            self.buffers.slots.clear();
            return self;
        }
        let block_domains = &ranges.block_domains;
        let domains_sorted = !block_domains.is_empty()
            && block_domains
                .windows(2)
                .all(|pair| pair[0].start <= pair[1].start && pair[0].end <= pair[1].end);
        self.buffers.loop_domains.clear();
        let (domain_min, domain_max) = if domains_sorted {
            for domain in block_domains {
                let depth = depths.get(domain.block.0 as usize).copied().unwrap_or(0);
                if depth > 0 {
                    self.buffers.loop_domains.push((
                        domain.start,
                        domain.end,
                        loop_depth_weight(depth),
                    ));
                }
            }
            (
                block_domains.first().unwrap().start,
                block_domains.last().unwrap().end,
            )
        } else {
            (LiveRangePoint(0), LiveRangePoint(0))
        };
        for transfer in &ranges.edge_transfers {
            let src_depth = depths.get(transfer.source.0 as usize).copied().unwrap_or(0);
            if src_depth > 0
                && let Some(slot) = self.buffers.slots.get_mut(transfer.argument.0 as usize)
            {
                slot.transfer_loop_uses = slot
                    .transfer_loop_uses
                    .saturating_add(loop_depth_weight(src_depth));
            }
            let tgt_depth = depths.get(transfer.target.0 as usize).copied().unwrap_or(0);
            if tgt_depth > 0
                && let Some(slot) = self.buffers.slots.get_mut(transfer.parameter.0 as usize)
            {
                slot.transfer_loop_uses = slot
                    .transfer_loop_uses
                    .saturating_add(loop_depth_weight(tgt_depth));
            }
        }
        self.topology = topology;
        self.domains_sorted = domains_sorted;
        self.domain_min = domain_min;
        self.domain_max = domain_max;
        self
    }

    #[inline]
    fn get(&self, ranges: &FunctionLiveRanges, register: VirtualRegisterId) -> u64 {
        if self.topology.depths.is_empty() {
            return 0;
        }
        let register_index = register.0 as usize;
        let Some(slot) = self.buffers.slots.get(register_index) else {
            return 0;
        };
        let cached = slot.cached.get();
        if cached != Self::UNCOMPUTED {
            return cached;
        }
        let mut total = slot.transfer_loop_uses;
        let range_index = slot.reg_to_range;
        if range_index != u32::MAX
            && let Some(range) = ranges.virtual_registers.get(range_index as usize)
            && !range.occurrences.is_empty()
        {
            if self.domains_sorted {
                if let (Some(&(min_loop, _, _)), Some(&(_, max_loop, _))) = (
                    self.buffers.loop_domains.first(),
                    self.buffers.loop_domains.last(),
                ) {
                    let mut cursor = 0usize;
                    for occ in ranges.occurrences(range) {
                        let point = occ.point;
                        let weight = if point >= min_loop && point < max_loop {
                            let current = self.buffers.loop_domains[cursor];
                            if point >= current.0 && point < current.1 {
                                current.2
                            } else {
                                let domain_index = if point >= current.1 {
                                    let next = cursor + 1;
                                    if next < self.buffers.loop_domains.len()
                                        && point >= self.buffers.loop_domains[next].0
                                        && point < self.buffers.loop_domains[next].1
                                    {
                                        next
                                    } else {
                                        next + self.buffers.loop_domains[next..]
                                            .partition_point(|entry| entry.1 <= point)
                                    }
                                } else {
                                    self.buffers.loop_domains[..cursor]
                                        .partition_point(|entry| entry.1 <= point)
                                };
                                if domain_index < self.buffers.loop_domains.len() {
                                    cursor = domain_index;
                                    let domain = self.buffers.loop_domains[domain_index];
                                    if point >= domain.0 && point < domain.1 {
                                        domain.2
                                    } else {
                                        0
                                    }
                                } else {
                                    0
                                }
                            }
                        } else if point < self.domain_min || point >= self.domain_max {
                            ranges
                                .fragments(range)
                                .iter()
                                .find(|fragment| fragment.start <= point && point < fragment.end)
                                .and_then(|fragment| {
                                    self.topology.depths.get(fragment.block.0 as usize).copied()
                                })
                                .filter(|&depth| depth > 0)
                                .map_or(0, loop_depth_weight)
                        } else {
                            0
                        };
                        if weight > 0 {
                            let access_cost = match occ.access {
                                RegisterOperandAccess::UseDef => 2,
                                RegisterOperandAccess::Use | RegisterOperandAccess::Def => 1,
                            };
                            total = total.saturating_add(weight.saturating_mul(access_cost));
                        }
                    }
                }
            } else {
                let block_domains = &ranges.block_domains;
                for occ in ranges.occurrences(range) {
                    let block = block_domains
                        .iter()
                        .find(|domain| domain.start <= occ.point && occ.point < domain.end)
                        .map(|domain| domain.block)
                        .or_else(|| {
                            ranges
                                .fragments(range)
                                .iter()
                                .find(|fragment| {
                                    fragment.start <= occ.point && occ.point < fragment.end
                                })
                                .map(|fragment| fragment.block)
                        });
                    if let Some(block) = block {
                        let depth = self
                            .topology
                            .depths
                            .get(block.0 as usize)
                            .copied()
                            .unwrap_or(0);
                        if depth > 0 {
                            let access_cost = match occ.access {
                                RegisterOperandAccess::UseDef => 2,
                                RegisterOperandAccess::Use | RegisterOperandAccess::Def => 1,
                            };
                            total = total.saturating_add(
                                loop_depth_weight(depth).saturating_mul(access_cost),
                            );
                        }
                    }
                }
            }
        }
        if total != Self::UNCOMPUTED {
            slot.cached.set(total);
        }
        total
    }
}

/// Weight of one register occurrence at loop nesting depth `depth`.
/// Depth 0 (outside loops) is 0; depth 1 is 1; each deeper nesting level
/// scales by 8x so inner-loop values are strongly protected over outer-loop values.
#[inline]
fn loop_depth_weight(depth: u32) -> u64 {
    if depth == 0 {
        0
    } else {
        1u64 << ((depth - 1).min(16) * 3)
    }
}

#[derive(Clone, Copy)]
struct TarjanNode {
    index: u32,
    lowlink: u32,
    on_stack: bool,
    component: usize,
}

impl TarjanNode {
    const UNVISITED: Self = Self {
        index: u32::MAX,
        lowlink: 0,
        on_stack: false,
        component: usize::MAX,
    };
}

#[derive(Default)]
pub(crate) struct LoopTopologyScratch {
    succ_offsets: Vec<usize>,
    succ_targets: Vec<usize>,
    tarjan_nodes: Vec<TarjanNode>,
    tarjan_stack: Vec<usize>,
    call_stack: Vec<(usize, usize)>,
    scc_scratch: Vec<usize>,
    cyclic_nodes: Vec<usize>,
    pub(crate) depths: Vec<u32>,
}

/// Computes per-`SelectedBlockId` loop nesting depths into `scratch.depths`,
/// reusing all intermediate CFG and Tarjan SCC buffers across functions.
pub(crate) fn compute_loop_depths_into(
    ranges: &FunctionLiveRanges,
    body: Option<&SelectedFunction>,
    scratch: &mut LoopTopologyScratch,
) {
    scratch.depths.clear();
    if let Some(body) = body {
        let block_count = body.blocks.len();
        if block_count == 0 {
            return;
        }
        let position = |id: SelectedBlockId| -> Option<usize> {
            if body
                .blocks
                .get(id.0 as usize)
                .is_some_and(|block| block.id == id)
            {
                Some(id.0 as usize)
            } else {
                body.block_index(id)
            }
        };
        scratch.succ_offsets.clear();
        scratch.succ_targets.clear();
        scratch.succ_offsets.reserve(block_count + 1);
        for block in &body.blocks {
            let edge_start = scratch.succ_targets.len();
            scratch.succ_offsets.push(edge_start);
            for successor in terminator_successors(&block.terminator) {
                if let Some(tgt_pos) = position(successor.block)
                    && !scratch.succ_targets[edge_start..].contains(&tgt_pos)
                {
                    scratch.succ_targets.push(tgt_pos);
                }
            }
        }
        scratch.succ_offsets.push(scratch.succ_targets.len());

        if block_count == 1 && scratch.succ_targets.is_empty() {
            return;
        }

        find_cyclic_sccs_csr_into(block_count, scratch);
        if scratch.cyclic_nodes.is_empty() {
            return;
        }

        let (pred_offsets, pred_targets) =
            build_pred_csr(block_count, &scratch.succ_offsets, &scratch.succ_targets);
        let dominance = crate::allocation::BlockDominance::of_function(0, body).ok();
        let succ = CsrGraph {
            offsets: &scratch.succ_offsets,
            targets: &scratch.succ_targets,
        };
        let pred = CsrGraph {
            offsets: &pred_offsets,
            targets: &pred_targets,
        };
        let mut depths_by_pos = natural_and_scc_loop_depths_csr(
            block_count,
            succ,
            pred,
            dominance.as_ref(),
            &scratch.tarjan_nodes,
            &scratch.cyclic_nodes,
            |_src, _tgt| {},
        );
        if let Some(dom) = dominance.as_ref() {
            discount_conditional_cold_call_blocks_csr(
                body,
                &scratch.succ_offsets,
                &scratch.succ_targets,
                dom,
                &mut depths_by_pos,
            );
        }
        if depths_by_pos.iter().all(|&depth| depth == 0) {
            return;
        }
        let max_block_id = (0..block_count)
            .map(|position| body.blocks[position].id.0 as usize)
            .max()
            .unwrap_or(0);
        scratch.depths.resize(max_block_id + 1, 0);
        for (position, &depth) in depths_by_pos.iter().enumerate() {
            if depth > 0 {
                scratch.depths[body.blocks[position].id.0 as usize] = depth;
            }
        }
        return;
    }

    let topology = compute_loop_topology(ranges, None);
    scratch.depths.extend_from_slice(&topology.depths);
}

#[derive(Default)]
pub(crate) struct LoopTopology {
    pub(crate) depths: Vec<u32>,
    // One row per exited natural loop. SCC-only exits have at least one row.
    exits: Vec<(SelectedBlockId, SelectedBlockId)>,
}

impl LoopTopology {
    pub(super) fn exits_on(&self, edge: (SelectedBlockId, SelectedBlockId)) -> u32 {
        let start = self.exits.partition_point(|exit| *exit < edge);
        self.exits[start..]
            .iter()
            .take_while(|&&exit| exit == edge)
            .count() as u32
    }
}

/// Computes per-`SelectedBlockId` loop nesting depths.
///
/// When the full `SelectedFunction` CFG is available, counts exact dominator
/// natural loops (grouping all back-edges `latch -> header` where `header`
/// dominates `latch` into one natural loop per header) and floors every block
/// in a non-trivial Tarjan SCC to depth 1 so irreducible multi-state Omega
/// state machines are recognized as loops without inflating depth across
/// sibling states.
///
/// When only `FunctionLiveRanges` is available (synthetic tests without a
/// `SelectedFunction`), falls back to merging backward-branch intervals
/// `[target..=max_latch]`.
pub(crate) fn compute_loop_topology(
    ranges: &FunctionLiveRanges,
    body: Option<&SelectedFunction>,
) -> LoopTopology {
    if let Some(body) = body {
        let block_count = body.blocks.len();
        if block_count == 0 {
            return LoopTopology::default();
        }
        let position = |id: SelectedBlockId| -> Option<usize> {
            if body
                .blocks
                .get(id.0 as usize)
                .is_some_and(|block| block.id == id)
            {
                Some(id.0 as usize)
            } else {
                body.block_index(id)
            }
        };
        // Build flat CSR successor graph (2 Vecs total instead of `block_count` heap Vecs).
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_targets = Vec::with_capacity(block_count.saturating_mul(2));
        for block in &body.blocks {
            let edge_start = succ_targets.len();
            succ_offsets.push(edge_start);
            for successor in terminator_successors(&block.terminator) {
                if let Some(tgt_pos) = position(successor.block)
                    && !succ_targets[edge_start..].contains(&tgt_pos)
                {
                    succ_targets.push(tgt_pos);
                }
            }
        }
        succ_offsets.push(succ_targets.len());

        // Fast exit: a single block without a self-loop is trivially acyclic.
        if block_count == 1 && succ_targets.is_empty() {
            return LoopTopology::default();
        }

        // Tarjan SCC first: if no cyclic SCC exists, skip predecessor CSR,
        // dominance, latch CSR, and cold-call discounting completely.
        let succ = CsrGraph {
            offsets: &succ_offsets,
            targets: &succ_targets,
        };
        let (component, cyclic_nodes) = find_cyclic_sccs_csr(block_count, succ);
        if cyclic_nodes.is_empty() {
            return LoopTopology::default();
        }

        let (pred_offsets, pred_targets) =
            build_pred_csr(block_count, &succ_offsets, &succ_targets);
        let pred = CsrGraph {
            offsets: &pred_offsets,
            targets: &pred_targets,
        };
        let dominance = crate::allocation::BlockDominance::of_function(0, body).ok();
        let mut exits = Vec::new();
        let mut depths_by_pos = natural_and_scc_loop_depths_csr(
            block_count,
            succ,
            pred,
            dominance.as_ref(),
            &component,
            &cyclic_nodes,
            |source_index, target_index| {
                exits.push((body.blocks[source_index].id, body.blocks[target_index].id));
            },
        );
        if let Some(dom) = dominance.as_ref() {
            discount_conditional_cold_call_blocks_csr(
                body,
                &succ_offsets,
                &succ_targets,
                dom,
                &mut depths_by_pos,
            );
        }
        if depths_by_pos.iter().all(|&depth| depth == 0) {
            return LoopTopology::default();
        }
        if exits.len() > 1 && !exits.is_sorted() {
            exits.sort_unstable();
        }
        let max_block_id = (0..block_count)
            .map(|position| body.blocks[position].id.0 as usize)
            .max()
            .unwrap_or(0);
        let mut depths = vec![0u32; max_block_id + 1];
        for (position, &depth) in depths_by_pos.iter().enumerate() {
            if depth > 0 {
                depths[body.blocks[position].id.0 as usize] = depth;
            }
        }
        return LoopTopology { depths, exits };
    }

    // Fallback when only `FunctionLiveRanges` is available: infer back-edges
    // from edge transfers and live-range edge connectors.
    let mut max_block_id: Option<usize> = None;
    let mut observe_back_edge = |source: SelectedBlockId, target: SelectedBlockId| {
        if target.0 <= source.0 {
            let source_index = source.0 as usize;
            max_block_id = Some(max_block_id.map_or(source_index, |prev| prev.max(source_index)));
        }
    };
    for transfer in &ranges.edge_transfers {
        observe_back_edge(transfer.source, transfer.target);
    }
    for range in &ranges.virtual_registers {
        for connector in ranges.edge_connectors(range) {
            observe_back_edge(connector.source, connector.target);
        }
    }
    for unit in &ranges.architectural_units {
        for connector in ranges.arch_edge_connectors(unit) {
            observe_back_edge(connector.source, connector.target);
        }
    }
    let Some(max_id) = max_block_id else {
        return LoopTopology::default();
    };
    let mut max_latch = vec![u32::MAX; max_id + 1];
    let mut record = |source: SelectedBlockId, target: SelectedBlockId| {
        if target.0 <= source.0 {
            let slot = &mut max_latch[target.0 as usize];
            if *slot == u32::MAX || source.0 > *slot {
                *slot = source.0;
            }
        }
    };
    for transfer in &ranges.edge_transfers {
        record(transfer.source, transfer.target);
    }
    for range in &ranges.virtual_registers {
        for connector in ranges.edge_connectors(range) {
            record(connector.source, connector.target);
        }
    }
    for unit in &ranges.architectural_units {
        for connector in ranges.arch_edge_connectors(unit) {
            record(connector.source, connector.target);
        }
    }
    let mut diff = vec![0i32; max_id + 2];
    for (header, &latch) in max_latch.iter().enumerate() {
        if latch != u32::MAX {
            diff[header] += 1;
            diff[latch as usize + 1] -= 1;
        }
    }
    let mut depths = vec![0u32; max_id + 1];
    let mut active = 0i32;
    for id in 0..=max_id {
        active += diff[id];
        if active > 0 {
            depths[id] = active as u32;
        }
    }
    LoopTopology {
        depths,
        exits: Vec::new(),
    }
}

/// Discounts the loop depth of conditional call blocks inside loops (such as
/// `if nb < 16 { refill() }` cold refill/slow-path blocks).
///
/// A block `pos` inside a loop (`depths[pos] > 0`) that contains a call
/// instruction and does not dominate any natural-loop back-edge latch is
/// executed only on a conditional side-branch rather than every loop iteration.
/// Lowering its effective depth by 1 ensures spill recovery spills cold-call
/// values before hot loop-body accumulators.
fn discount_conditional_cold_call_blocks_csr(
    body: &SelectedFunction,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    dom: &crate::allocation::BlockDominance,
    depths: &mut [u32],
) {
    let block_count = body.blocks.len();
    let mut latches = Vec::new();
    for latch in 0..block_count {
        for &header in &succ_targets[succ_offsets[latch]..succ_offsets[latch + 1]] {
            if dom.dominates(header, latch) {
                latches.push(latch);
                break;
            }
        }
    }
    if latches.is_empty() {
        return;
    }
    for (block_position, block) in body.blocks.iter().enumerate() {
        if depths[block_position] == 0 {
            continue;
        }
        let term = selected_instructions::terminator_instruction(&block.terminator);
        let has_call = block
            .instructions
            .iter()
            .chain(std::iter::once(term))
            .any(|inst| {
                inst.kind.call_target().is_some()
                    || matches!(
                        inst.kind,
                        selected_instructions::SelectedInstructionKind::NormalizedForeignCall { .. }
                    )
            });
        if has_call
            && !latches
                .iter()
                .any(|&latch| dom.dominates(block_position, latch))
        {
            depths[block_position] = depths[block_position].saturating_sub(1);
        }
    }
}

fn build_pred_csr(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
) -> (Vec<usize>, Vec<usize>) {
    let mut pred_counts = vec![0usize; block_count];
    for &tgt in succ_targets {
        pred_counts[tgt] += 1;
    }
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut cursor = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(cursor);
        cursor += count;
    }
    pred_offsets.push(cursor);
    let mut pred_targets = vec![0usize; cursor];
    let mut write_cursors = pred_offsets[..block_count].to_vec();
    for source_index in 0..block_count {
        for &tgt in &succ_targets[succ_offsets[source_index]..succ_offsets[source_index + 1]] {
            let slot = write_cursors[tgt];
            pred_targets[slot] = source_index;
            write_cursors[tgt] = slot + 1;
        }
    }
    (pred_offsets, pred_targets)
}

#[derive(Clone, Copy)]
struct CsrGraph<'a> {
    offsets: &'a [usize],
    targets: &'a [usize],
}

fn find_cyclic_sccs_csr_into(block_count: usize, scratch: &mut LoopTopologyScratch) {
    let succ = CsrGraph {
        offsets: &scratch.succ_offsets,
        targets: &scratch.succ_targets,
    };
    find_cyclic_sccs_csr_parts(
        block_count,
        succ,
        &mut scratch.tarjan_nodes,
        &mut scratch.tarjan_stack,
        &mut scratch.call_stack,
        &mut scratch.scc_scratch,
        &mut scratch.cyclic_nodes,
    );
}

fn find_cyclic_sccs_csr_parts(
    block_count: usize,
    succ: CsrGraph<'_>,
    tarjan_nodes: &mut Vec<TarjanNode>,
    tarjan_stack: &mut Vec<usize>,
    call_stack: &mut Vec<(usize, usize)>,
    scc_scratch: &mut Vec<usize>,
    cyclic_nodes: &mut Vec<usize>,
) {
    let succ_offsets = succ.offsets;
    let succ_targets = succ.targets;
    tarjan_nodes.clear();
    tarjan_nodes.resize(block_count, TarjanNode::UNVISITED);
    tarjan_stack.clear();
    call_stack.clear();
    scc_scratch.clear();
    cyclic_nodes.clear();
    let mut next_index = 0u32;

    for start in 0..block_count {
        if tarjan_nodes[start].index != u32::MAX {
            continue;
        }
        tarjan_nodes[start].index = next_index;
        tarjan_nodes[start].lowlink = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        tarjan_nodes[start].on_stack = true;
        call_stack.push((start, succ_offsets[start]));
        while let Some((node, edge_pos)) = call_stack.last_mut() {
            let node = *node;
            let edge_end = succ_offsets[node + 1];
            if *edge_pos < edge_end {
                let neighbor = succ_targets[*edge_pos];
                *edge_pos += 1;
                if tarjan_nodes[neighbor].index == u32::MAX {
                    tarjan_nodes[neighbor].index = next_index;
                    tarjan_nodes[neighbor].lowlink = next_index;
                    next_index += 1;
                    tarjan_stack.push(neighbor);
                    tarjan_nodes[neighbor].on_stack = true;
                    call_stack.push((neighbor, succ_offsets[neighbor]));
                } else if tarjan_nodes[neighbor].on_stack {
                    tarjan_nodes[node].lowlink =
                        tarjan_nodes[node].lowlink.min(tarjan_nodes[neighbor].index);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    tarjan_nodes[parent].lowlink =
                        tarjan_nodes[parent].lowlink.min(tarjan_nodes[node].lowlink);
                }
                if tarjan_nodes[node].lowlink == tarjan_nodes[node].index {
                    scc_scratch.clear();
                    while let Some(member) = tarjan_stack.pop() {
                        tarjan_nodes[member].on_stack = false;
                        tarjan_nodes[member].component = node;
                        scc_scratch.push(member);
                        if member == node {
                            break;
                        }
                    }
                    let is_loop = scc_scratch.len() > 1
                        || succ_targets
                            [succ_offsets[scc_scratch[0]]..succ_offsets[scc_scratch[0] + 1]]
                            .contains(&scc_scratch[0]);
                    if is_loop {
                        cyclic_nodes.extend_from_slice(scc_scratch);
                    }
                }
            }
        }
    }
}

fn find_cyclic_sccs_csr(block_count: usize, succ: CsrGraph<'_>) -> (Vec<TarjanNode>, Vec<usize>) {
    let mut tarjan_nodes = Vec::with_capacity(block_count);
    let mut tarjan_stack = Vec::with_capacity(block_count);
    let mut call_stack = Vec::new();
    let mut scc_scratch = Vec::new();
    let mut cyclic_nodes = Vec::new();
    find_cyclic_sccs_csr_parts(
        block_count,
        succ,
        &mut tarjan_nodes,
        &mut tarjan_stack,
        &mut call_stack,
        &mut scc_scratch,
        &mut cyclic_nodes,
    );
    (tarjan_nodes, cyclic_nodes)
}

fn natural_and_scc_loop_depths_csr(
    block_count: usize,
    succ: CsrGraph<'_>,
    pred: CsrGraph<'_>,
    dominance: Option<&crate::allocation::BlockDominance>,
    tarjan_nodes: &[TarjanNode],
    cyclic_nodes: &[usize],
    mut record_exit: impl FnMut(usize, usize),
) -> Vec<u32> {
    let succ_offsets = succ.offsets;
    let succ_targets = succ.targets;
    let pred_offsets = pred.offsets;
    let pred_targets = pred.targets;
    let mut depths = vec![0u32; block_count];
    if cyclic_nodes.is_empty() {
        return depths;
    }

    // 1. Exact natural loops: group every back-edge `latch -> header` where
    //    `header` dominates `latch` into one flat CSR bucket per header.
    if let Some(dom) = dominance {
        let mut latch_counts = vec![0usize; block_count];
        let mut total_backedges = 0usize;
        for latch in 0..block_count {
            for &header in &succ_targets[succ_offsets[latch]..succ_offsets[latch + 1]] {
                if dom.dominates(header, latch) {
                    latch_counts[header] += 1;
                    total_backedges += 1;
                }
            }
        }
        if total_backedges > 0 {
            let mut latch_offsets = Vec::with_capacity(block_count + 1);
            let mut latch_cursor = 0usize;
            for &count in &latch_counts {
                latch_offsets.push(latch_cursor);
                latch_cursor += count;
            }
            latch_offsets.push(latch_cursor);
            let mut latch_sources = vec![0usize; latch_cursor];
            let mut latch_write = latch_offsets[..block_count].to_vec();
            for latch in 0..block_count {
                for &header in &succ_targets[succ_offsets[latch]..succ_offsets[latch + 1]] {
                    if dom.dominates(header, latch) {
                        let slot = latch_write[header];
                        latch_sources[slot] = latch;
                        latch_write[header] = slot + 1;
                    }
                }
            }

            let mut seen_stamp = vec![0u32; block_count];
            let mut stamp = 0u32;
            let mut stack: Vec<usize> = Vec::new();
            let mut members: Vec<usize> = Vec::new();
            for header in 0..block_count {
                let latches = &latch_sources[latch_offsets[header]..latch_offsets[header + 1]];
                if latches.is_empty() {
                    continue;
                }
                members.clear();
                members.push(header);
                stamp += 1;
                seen_stamp[header] = stamp;
                depths[header] += 1;
                for &latch in latches {
                    if seen_stamp[latch] != stamp {
                        seen_stamp[latch] = stamp;
                        depths[latch] += 1;
                        stack.push(latch);
                    }
                }
                while let Some(node) = stack.pop() {
                    members.push(node);
                    for &pred in &pred_targets[pred_offsets[node]..pred_offsets[node + 1]] {
                        if seen_stamp[pred] != stamp {
                            seen_stamp[pred] = stamp;
                            depths[pred] += 1;
                            stack.push(pred);
                        }
                    }
                }
                for &node in &members {
                    for &succ in &succ_targets[succ_offsets[node]..succ_offsets[node + 1]] {
                        if seen_stamp[succ] != stamp {
                            record_exit(node, succ);
                        }
                    }
                }
            }
        }
    }

    // 2. Apply Tarjan SCC floor (depth >= 1) and record exits for irreducible cycles.
    for &node in cyclic_nodes {
        if depths[node] == 0 {
            let comp = tarjan_nodes[node].component;
            for &succ in &succ_targets[succ_offsets[node]..succ_offsets[node + 1]] {
                if tarjan_nodes[succ].component != comp {
                    record_exit(node, succ);
                }
            }
            depths[node] = 1;
        }
    }
    depths
}

#[cfg(test)]
pub(super) fn natural_and_scc_loop_depths(
    block_count: usize,
    adj: &[Vec<usize>],
    predecessors: &[Vec<usize>],
    dominance: Option<&crate::allocation::BlockDominance>,
    record_exit: impl FnMut(usize, usize),
) -> Vec<u32> {
    let mut succ_offsets = Vec::with_capacity(block_count + 1);
    let mut succ_targets = Vec::new();
    for targets in adj {
        succ_offsets.push(succ_targets.len());
        succ_targets.extend_from_slice(targets);
    }
    succ_offsets.push(succ_targets.len());
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut pred_targets = Vec::new();
    for sources in predecessors {
        pred_offsets.push(pred_targets.len());
        pred_targets.extend_from_slice(sources);
    }
    pred_offsets.push(pred_targets.len());
    let succ = CsrGraph {
        offsets: &succ_offsets,
        targets: &succ_targets,
    };
    let pred = CsrGraph {
        offsets: &pred_offsets,
        targets: &pred_targets,
    };
    let (tarjan_nodes, cyclic_nodes) = find_cyclic_sccs_csr(block_count, succ);
    natural_and_scc_loop_depths_csr(
        block_count,
        succ,
        pred,
        dominance,
        &tarjan_nodes,
        &cyclic_nodes,
        record_exit,
    )
}

/// Computes per-register depth-weighted occurrence counts inside loop blocks.
/// Values live-through a loop with zero occurrences inside the loop score 0.
pub(super) fn compute_loop_uses(
    ranges: &FunctionLiveRanges,
    body: Option<&SelectedFunction>,
    max_reg_id: usize,
) -> Vec<u64> {
    let depths = compute_loop_topology(ranges, body).depths;
    if depths.is_empty() {
        return Vec::new();
    }
    let mut loop_uses = vec![0u64; max_reg_id + 1];
    let block_domains = &ranges.block_domains;
    let domains_sorted = !block_domains.is_empty()
        && block_domains
            .windows(2)
            .all(|pair| pair[0].start <= pair[1].start && pair[0].end <= pair[1].end);
    if domains_sorted {
        let mut loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)> = Vec::new();
        for domain in block_domains {
            let depth = depths.get(domain.block.0 as usize).copied().unwrap_or(0);
            if depth > 0 {
                loop_domains.push((domain.start, domain.end, loop_depth_weight(depth)));
            }
        }
        let domain_min = block_domains.first().unwrap().start;
        let domain_max = block_domains.last().unwrap().end;
        if let (Some(&(min_loop, _, _)), Some(&(_, max_loop, _))) =
            (loop_domains.first(), loop_domains.last())
        {
            for range in &ranges.virtual_registers {
                let reg_idx = range.virtual_register.0 as usize;
                if reg_idx >= loop_uses.len() || range.occurrences.is_empty() {
                    continue;
                }
                let mut total = 0u64;
                let mut cursor = 0usize;
                for occ in ranges.occurrences(range) {
                    let point = occ.point;
                    let weight = if point >= min_loop && point < max_loop {
                        let current = loop_domains[cursor];
                        if point >= current.0 && point < current.1 {
                            current.2
                        } else {
                            let domain_index = if point >= current.1 {
                                let next = cursor + 1;
                                if next < loop_domains.len()
                                    && point >= loop_domains[next].0
                                    && point < loop_domains[next].1
                                {
                                    next
                                } else {
                                    next + loop_domains[next..]
                                        .partition_point(|entry| entry.1 <= point)
                                }
                            } else {
                                loop_domains[..cursor].partition_point(|entry| entry.1 <= point)
                            };
                            if domain_index < loop_domains.len() {
                                cursor = domain_index;
                                let domain = loop_domains[domain_index];
                                if point >= domain.0 && point < domain.1 {
                                    domain.2
                                } else {
                                    0
                                }
                            } else {
                                0
                            }
                        }
                    } else if point < domain_min || point >= domain_max {
                        ranges
                            .fragments(range)
                            .iter()
                            .find(|fragment| fragment.start <= point && point < fragment.end)
                            .and_then(|fragment| depths.get(fragment.block.0 as usize).copied())
                            .filter(|&depth| depth > 0)
                            .map_or(0, loop_depth_weight)
                    } else {
                        0
                    };
                    if weight > 0 {
                        let access_cost = match occ.access {
                            RegisterOperandAccess::UseDef => 2,
                            RegisterOperandAccess::Use | RegisterOperandAccess::Def => 1,
                        };
                        total = total.saturating_add(weight.saturating_mul(access_cost));
                    }
                }
                loop_uses[reg_idx] = total;
            }
        }
    } else {
        let block_for_point =
            |point: LiveRangePoint, fragments: &[LiveRangeFragment]| -> Option<SelectedBlockId> {
                if let Some(domain) = block_domains
                    .iter()
                    .find(|domain| domain.start <= point && point < domain.end)
                {
                    return Some(domain.block);
                }
                fragments
                    .iter()
                    .find(|fragment| fragment.start <= point && point < fragment.end)
                    .map(|fragment| fragment.block)
            };
        for range in &ranges.virtual_registers {
            let reg_idx = range.virtual_register.0 as usize;
            if reg_idx >= loop_uses.len() {
                continue;
            }
            let mut total = 0u64;
            for occ in ranges.occurrences(range) {
                if let Some(block) = block_for_point(occ.point, ranges.fragments(range)) {
                    let depth = depths.get(block.0 as usize).copied().unwrap_or(0);
                    if depth > 0 {
                        let access_cost = match occ.access {
                            RegisterOperandAccess::UseDef => 2,
                            RegisterOperandAccess::Use | RegisterOperandAccess::Def => 1,
                        };
                        total = total
                            .saturating_add(loop_depth_weight(depth).saturating_mul(access_cost));
                    }
                }
            }
            loop_uses[reg_idx] = total;
        }
    }
    for transfer in &ranges.edge_transfers {
        let src_depth = depths.get(transfer.source.0 as usize).copied().unwrap_or(0);
        if src_depth > 0
            && let Some(slot) = loop_uses.get_mut(transfer.argument.0 as usize)
        {
            *slot = slot.saturating_add(loop_depth_weight(src_depth));
        }
        let tgt_depth = depths.get(transfer.target.0 as usize).copied().unwrap_or(0);
        if tgt_depth > 0
            && let Some(slot) = loop_uses.get_mut(transfer.parameter.0 as usize)
        {
            *slot = slot.saturating_add(loop_depth_weight(tgt_depth));
        }
    }
    loop_uses
}

impl BatchFunctionIndex {
    #[cfg(test)]
    pub(crate) fn new(ranges: &FunctionLiveRanges) -> Self {
        Self::with_function(ranges, None)
    }

    #[cfg(test)]
    pub(crate) fn with_function(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
    ) -> Self {
        Self::with_function_and_depths(ranges, body, None)
    }

    #[cfg(test)]
    pub(crate) fn with_function_and_depths(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
        cached_topology: Option<&std::sync::Arc<LoopTopology>>,
    ) -> Self {
        Self::with_function_depths_and_focus(ranges, body, cached_topology, None)
    }

    #[cfg(test)]
    pub(crate) fn with_function_depths_and_focus(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
        cached_topology: Option<&std::sync::Arc<LoopTopology>>,
        focus: Option<&[VirtualRegisterId]>,
    ) -> Self {
        Self::with_function_legality_depths_and_focus(
            ranges,
            body,
            None,
            None,
            cached_topology,
            focus,
        )
    }

    pub(crate) fn with_function_legality_depths_and_focus(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
        legality: Option<&register_homes::FunctionAllocationLegality>,
        physical: Option<&register_model::ValidatedPhysicalRegisterModel>,
        cached_topology: Option<&std::sync::Arc<LoopTopology>>,
        focus: Option<&[VirtualRegisterId]>,
    ) -> Self {
        let mut scratch = BatchFunctionIndexScratch::default();
        Self::build_reusing(
            ranges,
            body,
            legality,
            physical,
            cached_topology,
            focus,
            &mut scratch,
        )
    }

    pub(super) fn build_reusing(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
        legality: Option<&register_homes::FunctionAllocationLegality>,
        physical: Option<&register_model::ValidatedPhysicalRegisterModel>,
        cached_topology: Option<&std::sync::Arc<LoopTopology>>,
        focus: Option<&[VirtualRegisterId]>,
        scratch: &mut BatchFunctionIndexScratch,
    ) -> Self {
        let components =
            crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
        let mut max_reg_id =
            ranges
                .virtual_registers
                .iter()
                .map(|range| range.virtual_register.0 as usize)
                .chain(ranges.edge_transfers.iter().flat_map(|transfer| {
                    [transfer.argument.0 as usize, transfer.parameter.0 as usize]
                }))
                .max()
                .unwrap_or(0);
        let mut graph = std::mem::take(&mut scratch.graph);
        graph.registers.clear();
        graph
            .registers
            .resize(max_reg_id + 1, RegisterIndexEntry::default());
        for pair in &ranges.interference {
            let l_idx = pair.lower.0 as usize;
            let h_idx = pair.higher.0 as usize;
            let needed = l_idx.max(h_idx);
            if needed > max_reg_id {
                max_reg_id = needed;
                graph
                    .registers
                    .resize(max_reg_id + 1, RegisterIndexEntry::default());
            }
            graph.registers[l_idx].degree += 1;
            graph.registers[h_idx].degree += 1;
        }
        let has_indexed_bits = if let Some(regs) = focus {
            graph.indexed_bits.clear();
            graph.indexed_bits.resize((max_reg_id + 1).div_ceil(64), 0);
            for &reg in regs {
                components.visit_members(reg, |member| {
                    let member_index = member.0 as usize;
                    if member_index <= max_reg_id {
                        graph.indexed_bits[member_index >> 6] |= 1u64 << (member_index & 63);
                    }
                });
            }
            true
        } else {
            graph.indexed_bits.clear();
            false
        };
        let build_scratch = &mut scratch.build_scratch;
        build_scratch.clear();
        build_scratch.resize(max_reg_id + 1, RegisterBuildScratch::default());
        let mut total_neighbors = 0u32;
        if has_indexed_bits {
            let bits = &graph.indexed_bits;
            for (register_index, entry) in graph.registers.iter_mut().enumerate() {
                let start = total_neighbors;
                let add = if (bits[register_index >> 6] & (1u64 << (register_index & 63))) != 0 {
                    entry.degree
                } else {
                    0
                };
                total_neighbors += add;
                entry.neighbor_start = start;
                entry.neighbor_end = total_neighbors;
                build_scratch[register_index].cursor = start;
            }
        } else {
            for (register_index, entry) in graph.registers.iter_mut().enumerate() {
                let start = total_neighbors;
                total_neighbors += entry.degree;
                entry.neighbor_start = start;
                entry.neighbor_end = total_neighbors;
                build_scratch[register_index].cursor = start;
            }
        }
        graph.neighbor_targets.clear();
        graph
            .neighbor_targets
            .resize(total_neighbors as usize, VirtualRegisterId(0));
        let mut any_row_unsorted = false;
        if has_indexed_bits {
            let bits = &graph.indexed_bits;
            for pair in &ranges.interference {
                let l_idx = pair.lower.0 as usize;
                if (bits[l_idx >> 6] & (1u64 << (l_idx & 63))) != 0 {
                    let l_pos = build_scratch[l_idx].cursor as usize;
                    if l_pos > graph.registers[l_idx].neighbor_start as usize
                        && graph.neighbor_targets[l_pos - 1] > pair.higher
                    {
                        build_scratch[l_idx].row_unsorted = true;
                        any_row_unsorted = true;
                    }
                    graph.neighbor_targets[l_pos] = pair.higher;
                    build_scratch[l_idx].cursor = (l_pos + 1) as u32;
                }
                let h_idx = pair.higher.0 as usize;
                if (bits[h_idx >> 6] & (1u64 << (h_idx & 63))) != 0 {
                    let h_pos = build_scratch[h_idx].cursor as usize;
                    if h_pos > graph.registers[h_idx].neighbor_start as usize
                        && graph.neighbor_targets[h_pos - 1] > pair.lower
                    {
                        build_scratch[h_idx].row_unsorted = true;
                        any_row_unsorted = true;
                    }
                    graph.neighbor_targets[h_pos] = pair.lower;
                    build_scratch[h_idx].cursor = (h_pos + 1) as u32;
                }
            }
        } else {
            for pair in &ranges.interference {
                let l_idx = pair.lower.0 as usize;
                let h_idx = pair.higher.0 as usize;
                let l_pos = build_scratch[l_idx].cursor as usize;
                if l_pos > graph.registers[l_idx].neighbor_start as usize
                    && graph.neighbor_targets[l_pos - 1] > pair.higher
                {
                    build_scratch[l_idx].row_unsorted = true;
                    any_row_unsorted = true;
                }
                graph.neighbor_targets[l_pos] = pair.higher;
                build_scratch[l_idx].cursor = (l_pos + 1) as u32;
                let h_pos = build_scratch[h_idx].cursor as usize;
                if h_pos > graph.registers[h_idx].neighbor_start as usize
                    && graph.neighbor_targets[h_pos - 1] > pair.lower
                {
                    build_scratch[h_idx].row_unsorted = true;
                    any_row_unsorted = true;
                }
                graph.neighbor_targets[h_pos] = pair.lower;
                build_scratch[h_idx].cursor = (h_pos + 1) as u32;
            }
        }
        if any_row_unsorted {
            for (reg_idx, entry) in graph.registers.iter().enumerate() {
                if build_scratch[reg_idx].row_unsorted {
                    graph.neighbor_targets
                        [entry.neighbor_start as usize..entry.neighbor_end as usize]
                        .sort_unstable();
                }
            }
        }
        let topology = cached_topology
            .cloned()
            .unwrap_or_else(|| std::sync::Arc::new(compute_loop_topology(ranges, body)));
        let depths = &topology.depths;
        for transfer in &ranges.edge_transfers {
            build_scratch[transfer.argument.0 as usize].in_edge_transfer = true;
            build_scratch[transfer.parameter.0 as usize].in_edge_transfer = true;
        }
        let mut loop_use = std::mem::take(&mut scratch.loop_use);
        loop_use.slots.clear();
        if !depths.is_empty() {
            loop_use
                .slots
                .resize_with(max_reg_id + 1, LoopUseSlot::empty);
        }
        for (range_index, range) in ranges.virtual_registers.iter().enumerate() {
            let reg_idx = range.virtual_register.0 as usize;
            let points: u64 = ranges
                .fragments(range)
                .iter()
                .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                .sum();
            let entry = &mut graph.registers[reg_idx];
            entry.live_points = points;
            entry.occurrence_count = u32::try_from(range.occurrences.len()).unwrap_or(u32::MAX);
            // A single-fragment, single-step live range (`points <= 2`, e.g.,
            // adjacent def -> use with no intervening instructions and no edge
            // transfers/connectors) cannot break any interference edge when
            // spilled; spilling it emits FrameAddress + Store + FrameAddress +
            // Load in place, adding pressure and an immediate STLF stall.
            entry.zero_relief = points > 0
                && points <= 2
                && range.fragments.len() == 1
                && range.edge_connectors.is_empty()
                && !build_scratch[reg_idx].in_edge_transfer;
            if !loop_use.slots.is_empty() {
                loop_use.slots[reg_idx].reg_to_range = range_index as u32;
            }
        }
        let loop_use_index = LoopUseIndex {
            topology: std::sync::Arc::clone(&topology),
            domains_sorted: false,
            domain_min: LiveRangePoint(0),
            domain_max: LiveRangePoint(0),
            buffers: loop_use,
        }
        .rebuild(ranges, std::sync::Arc::clone(&topology));
        let component_unit_masks = match (legality, physical) {
            (Some(function_legality), Some(physical_model)) => compute_component_unit_masks(
                function_legality,
                physical_model,
                &components,
                max_reg_id,
            ),
            _ => Vec::new(),
        };
        Self {
            components,
            graph,
            pressure_count: focus.map_or(0, <[_]>::len),
            has_indexed_bits,
            extra_neighbors: std::cell::RefCell::new(ExtraNeighborTable::default()),
            loop_use_index,
            topology,
            component_unit_masks,
        }
    }

    #[inline]
    pub(super) fn register_slot_count(&self) -> usize {
        self.graph.registers.len()
    }

    #[inline]
    pub(super) fn live_points_of(&self, register: VirtualRegisterId) -> u64 {
        self.graph
            .registers
            .get(register.0 as usize)
            .map_or(0, |entry| entry.live_points)
    }

    #[inline]
    pub(super) fn occurrence_count_of(&self, register: VirtualRegisterId) -> u32 {
        self.graph
            .registers
            .get(register.0 as usize)
            .map_or(0, |entry| entry.occurrence_count)
    }

    #[inline]
    pub(super) fn is_zero_relief(&self, register: VirtualRegisterId) -> bool {
        self.graph
            .registers
            .get(register.0 as usize)
            .is_some_and(|entry| entry.zero_relief)
    }

    #[inline]
    pub(super) fn component_unit_mask(&self, register: VirtualRegisterId) -> RegisterMask {
        if self.component_unit_masks.is_empty() {
            return RegisterMask::ALL;
        }
        let leader_index = self.components.leader(register).0 as usize;
        self.component_unit_masks
            .get(leader_index)
            .copied()
            .unwrap_or(RegisterMask::ALL)
    }

    #[inline]
    pub(super) fn units_overlap_mask(
        &self,
        register: VirtualRegisterId,
        target_unit_mask: RegisterMask,
    ) -> bool {
        if self.component_unit_masks.is_empty() {
            return true;
        }
        self.component_unit_mask(register)
            .intersects(target_unit_mask)
    }

    #[inline]
    pub(super) fn loop_uses_of(
        &self,
        ranges: &FunctionLiveRanges,
        register: VirtualRegisterId,
    ) -> u64 {
        self.loop_use_index.get(ranges, register)
    }

    /// The ordinary loop score charges both the store and reloads. A
    /// rematerialized value has one definition and pays only at its uses.
    pub(super) fn rematerialization_loop_cost(
        &self,
        ranges: &FunctionLiveRanges,
        body: &SelectedFunction,
        register: VirtualRegisterId,
    ) -> u64 {
        let total = self.loop_uses_of(ranges, register);
        if total == 0 {
            return 0;
        }
        let store = body
            .virtual_register(register)
            .and_then(|value| value.origin.origin_instruction())
            .and_then(|definition| body.blocks.instruction_block(definition))
            .and_then(|block| self.topology.depths.get(body.blocks[block].id.0 as usize))
            .copied()
            .map_or(0, loop_depth_weight);
        total.saturating_sub(store)
    }

    #[inline]
    pub(super) fn register_degree(&self, register: VirtualRegisterId) -> usize {
        self.graph
            .registers
            .get(register.0 as usize)
            .map_or(0, |entry| entry.degree as usize)
    }

    #[inline]
    fn is_indexed(&self, register: VirtualRegisterId) -> bool {
        if !self.has_indexed_bits {
            return true;
        }
        let register_index = register.0 as usize;
        self.graph
            .indexed_bits
            .get(register_index >> 6)
            .is_some_and(|&word| (word & (1u64 << (register_index & 63))) != 0)
    }

    pub(super) fn register_neighbors(
        &self,
        ranges: &FunctionLiveRanges,
        register: VirtualRegisterId,
    ) -> std::borrow::Cow<'_, [VirtualRegisterId]> {
        let Some(entry) = self.graph.registers.get(register.0 as usize) else {
            return std::borrow::Cow::Borrowed(&[]);
        };
        if self.is_indexed(register) {
            return std::borrow::Cow::Borrowed(
                &self.graph.neighbor_targets
                    [entry.neighbor_start as usize..entry.neighbor_end as usize],
            );
        }
        let mut neighbor_rows = self.extra_neighbors.borrow_mut();
        let neighbors = neighbor_rows.get_or_insert_with(register, |out| {
            out.reserve(entry.degree as usize);
            let start = out.len();
            for pair in &ranges.interference {
                if pair.lower == register {
                    out.push(pair.higher);
                } else if pair.higher == register {
                    out.push(pair.lower);
                }
            }
            if !out[start..].is_sorted() {
                out[start..].sort_unstable();
            }
        });
        std::borrow::Cow::Owned(neighbors.to_vec())
    }
}

/// Computes per-component-leader physical register unit bitmasks from each
/// virtual register's common legality candidate views. Two virtual registers
/// with disjoint unit masks (for example, a callee-saved GPR in `x19..x28`
/// versus a `VECTOR128` register in `v0..v31` or a call argument pinned to
/// `x0..x7`) cannot occupy each other's physical homes, so spilling one can
/// never relieve `NoCompatibleHome` pressure on the other.
fn compute_component_unit_masks(
    legality: &register_homes::FunctionAllocationLegality,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    components: &crate::allocation::assignment::same_home::SameHomeComponents,
    max_reg_id: usize,
) -> Vec<RegisterMask> {
    let model = physical.model();
    let view_count = model.views.len();
    if view_count == 0
        || !model.views.iter().enumerate().all(|(index, view)| {
            usize::from(view.id.0) == index
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| usize::from(unit.0) < RegisterMask::CAPACITY)
        })
    {
        return Vec::new();
    }
    let mut view_unit_masks = vec![RegisterMask::EMPTY; view_count];
    for (index, view) in model.views.iter().enumerate() {
        let mut unit_mask = RegisterMask::EMPTY;
        for &unit in view.units.iter().chain(&view.write_units) {
            unit_mask.set(usize::from(unit.0));
        }
        view_unit_masks[index] = unit_mask;
    }
    let mut register_unit_masks = vec![RegisterMask::ALL; max_reg_id + 1];
    let mut intersected_views: Vec<register_model::RegisterViewId> = Vec::new();
    let mut next_views: Vec<register_model::RegisterViewId> = Vec::new();
    for entry in &legality.virtual_registers {
        let reg_index = entry.virtual_register.0 as usize;
        let entry_spans = legality.spans(entry);
        if reg_index > max_reg_id || entry_spans.is_empty() {
            continue;
        }
        let mut unit_mask = if entry_spans.len() == 1 {
            let mut mask = RegisterMask::EMPTY;
            for &view_id in legality.span_candidates(&entry_spans[0]) {
                if let Some(&view_mask) = view_unit_masks.get(usize::from(view_id.0)) {
                    mask |= view_mask;
                }
            }
            mask
        } else if view_count <= RegisterMask::CAPACITY {
            let mut common_view_mask = RegisterMask::ALL;
            for span in entry_spans {
                let mut span_view_mask = RegisterMask::EMPTY;
                for &view_id in legality.span_candidates(span) {
                    span_view_mask.set(usize::from(view_id.0));
                }
                common_view_mask &= span_view_mask;
            }
            let mut mask = RegisterMask::EMPTY;
            for view_index in common_view_mask.iter_ones().map(usize::from) {
                mask |= view_unit_masks[view_index];
            }
            mask
        } else {
            intersected_views.clear();
            intersected_views.extend_from_slice(legality.span_candidates(&entry_spans[0]));
            for span in &entry_spans[1..] {
                if span.candidates_id == entry_spans[0].candidates_id {
                    continue;
                }
                next_views.clear();
                let mut left_cursor = 0usize;
                let mut right_cursor = 0usize;
                let right = legality.span_candidates(span);
                while left_cursor < intersected_views.len() && right_cursor < right.len() {
                    match intersected_views[left_cursor].cmp(&right[right_cursor]) {
                        std::cmp::Ordering::Less => left_cursor += 1,
                        std::cmp::Ordering::Greater => right_cursor += 1,
                        std::cmp::Ordering::Equal => {
                            next_views.push(intersected_views[left_cursor]);
                            left_cursor += 1;
                            right_cursor += 1;
                        }
                    }
                }
                std::mem::swap(&mut intersected_views, &mut next_views);
                if intersected_views.is_empty() {
                    break;
                }
            }
            let mut mask = RegisterMask::EMPTY;
            for &view_id in &intersected_views {
                if let Some(&view_mask) = view_unit_masks.get(usize::from(view_id.0)) {
                    mask |= view_mask;
                }
            }
            mask
        };
        if unit_mask == RegisterMask::EMPTY {
            for span in entry_spans {
                for &view_id in legality.span_candidates(span) {
                    if let Some(&view_mask) = view_unit_masks.get(usize::from(view_id.0)) {
                        unit_mask |= view_mask;
                    }
                }
            }
            if unit_mask == RegisterMask::EMPTY {
                unit_mask = RegisterMask::ALL;
            }
        }
        register_unit_masks[reg_index] = unit_mask;
    }
    let mut component_masks = register_unit_masks.clone();
    for (reg_index, &member_mask) in register_unit_masks.iter().enumerate() {
        let leader_index = components.leader(VirtualRegisterId(reg_index as u32)).0 as usize;
        if leader_index != reg_index && leader_index <= max_reg_id {
            let narrowed = component_masks[leader_index] & member_mask;
            if narrowed != RegisterMask::EMPTY {
                component_masks[leader_index] = narrowed;
            } else {
                component_masks[leader_index] |= member_mask;
            }
        }
    }
    component_masks
}

const EXTRA_NEIGHBOR_INLINE_LIMIT: usize = 16;

#[inline]
fn hash_virtual_register_id(register: VirtualRegisterId) -> u64 {
    let mut mixed = u64::from(register.0);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

const EXTRA_NEIGHBOR_EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct ExtraNeighborTable {
    entries: Vec<(VirtualRegisterId, u32, u32)>, // Linearly scanned up to `EXTRA_NEIGHBOR_INLINE_LIMIT` (16) entries; ranges into `neighbors`.
    neighbors: Vec<VirtualRegisterId>,           // Flat pool holding cached neighbor slices.
    slots: Vec<u32>, // Open-addressed index into `entries` once above 16 entries; rehashed above 50% load.
}

impl ExtraNeighborTable {
    fn find_index(&self, register: VirtualRegisterId) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|&(existing, _, _)| existing == register);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_position = (hash_virtual_register_id(register) as usize) & slot_mask;
        loop {
            let slot_value = self.slots[slot_position];
            if slot_value == EXTRA_NEIGHBOR_EMPTY_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            if self.entries[entry_index].0 == register {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn get_or_insert_with(
        &mut self,
        register: VirtualRegisterId,
        build: impl FnOnce(&mut Vec<VirtualRegisterId>),
    ) -> &[VirtualRegisterId] {
        if let Some(entry_index) = self.find_index(register) {
            let (_, start, end) = self.entries[entry_index];
            return &self.neighbors[start as usize..end as usize];
        }
        let entry_index = self.entries.len();
        let start = u32::try_from(self.neighbors.len()).expect("extra neighbors pool fits in u32");
        build(&mut self.neighbors);
        let end = u32::try_from(self.neighbors.len()).expect("extra neighbors pool fits in u32");
        self.entries.push((register, start, end));
        if !self.slots.is_empty() {
            if self.entries.len() * 2 > self.slots.len() {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > EXTRA_NEIGHBOR_INLINE_LIMIT {
            self.rehash();
        }
        &self.neighbors[start as usize..end as usize]
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        self.slots.clear();
        self.slots.resize(slot_count, EXTRA_NEIGHBOR_EMPTY_SLOT);
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_register, _, _)) in self.entries.iter().enumerate() {
            let compact_index =
                u32::try_from(entry_index).expect("extra neighbor count fits in u32");
            debug_assert_ne!(compact_index, EXTRA_NEIGHBOR_EMPTY_SLOT);
            let mut slot_position = (hash_virtual_register_id(entry_register) as usize) & slot_mask;
            while self.slots[slot_position] != EXTRA_NEIGHBOR_EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            self.slots[slot_position] = compact_index;
        }
    }

    fn place_slot(&mut self, entry_index: usize) {
        let register_hash = hash_virtual_register_id(self.entries[entry_index].0);
        let compact_index = u32::try_from(entry_index).expect("extra neighbor count fits in u32");
        debug_assert_ne!(compact_index, EXTRA_NEIGHBOR_EMPTY_SLOT);
        if self.slots.is_empty() {
            return;
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_position = (register_hash as usize) & slot_mask;
        while self.slots[slot_position] != EXTRA_NEIGHBOR_EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        self.slots[slot_position] = compact_index;
    }
}

#[cfg(test)]
mod extra_neighbor_table_tests {
    use super::*;

    #[test]
    fn extra_neighbor_table_rehashes_and_reuses_rows() {
        let mut table = ExtraNeighborTable::default();
        for step in (1u32..=36).rev() {
            let reg = VirtualRegisterId(step * 9);
            let built = table.get_or_insert_with(reg, |out| out.push(VirtualRegisterId(step)));
            assert_eq!(built, &[VirtualRegisterId(step)]);
            let reused = table.get_or_insert_with(reg, |_| panic!("row must be reused"));
            assert_eq!(reused, &[VirtualRegisterId(step)]);
        }
        assert!(!table.slots.is_empty());
        assert_eq!(table.entries.len(), 36);
        for step in 1u32..=36 {
            let reg = VirtualRegisterId(step * 9);
            let reused = table.get_or_insert_with(reg, |_| panic!("row must remain indexed"));
            assert_eq!(reused, &[VirtualRegisterId(step)]);
        }
    }
}
