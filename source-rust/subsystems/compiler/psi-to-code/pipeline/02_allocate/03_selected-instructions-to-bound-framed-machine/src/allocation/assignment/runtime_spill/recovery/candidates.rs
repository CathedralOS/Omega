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
    let mut total_insts = 0usize;
    let mut max_inst_id = 0usize;
    for block in &body.blocks {
        total_insts += block.instructions.len();
        for inst in &block.instructions {
            max_inst_id = max_inst_id.max(inst.id.0 as usize);
        }
    }
    let dense_limit = total_insts.saturating_mul(4).saturating_add(256);
    let inst_locs = if max_inst_id <= dense_limit {
        let mut locs = vec![(u32::MAX, u32::MAX); max_inst_id + 1];
        for (block_idx, block) in body.blocks.iter().enumerate() {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                locs[inst.id.0 as usize] = (block_idx as u32, inst_idx as u32);
            }
        }
        Some(locs)
    } else {
        None
    };
    body.virtual_registers
        .iter()
        .filter(|register| is_recovery_candidate_indexed(body, register, inst_locs.as_deref()))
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
    inst_locs: Option<&[(u32, u32)]>,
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
            let def_inst = if let Some(locs) = inst_locs {
                locs.get(instruction.0 as usize)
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
            ) && def_inst.is_some_and(|inst| {
                crate::allocation::rewrites::runtime_spill::is_scalar_float_scratch_def(body, inst)
            })) || def_inst.is_some_and(|inst| {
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

/// Reusable scratch buffers for rebuilding `BatchFunctionIndex` across spill rounds.
#[derive(Default)]
pub(super) struct BatchFunctionIndexScratch {
    degrees: Vec<u32>,
    indexed_bits: Vec<u64>,
    neighbor_offsets: Vec<u32>,
    cursors: Vec<u32>,
    neighbor_targets: Vec<VirtualRegisterId>,
    row_unsorted: Vec<bool>,
    live_points: Vec<u64>,
    occurrence_counts: Vec<u32>,
    zero_relief: Vec<bool>,
    in_edge_transfer: Vec<bool>,
    reg_to_range: Vec<u32>,
    loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)>,
    transfer_loop_uses: Vec<u64>,
    loop_use_scores: Vec<std::cell::Cell<u64>>,
}

impl BatchFunctionIndexScratch {
    pub(super) fn recycle(&mut self, mut index: BatchFunctionIndex) {
        self.degrees = index.degrees;
        if let Some(bits) = index.indexed_bits {
            self.indexed_bits = bits;
        }
        self.neighbor_offsets = index.neighbor_offsets;
        self.neighbor_targets = index.neighbor_targets;
        self.live_points = index.live_points;
        self.occurrence_counts = index.occurrence_counts;
        self.zero_relief = index.zero_relief;
        self.reg_to_range = index.loop_use_index.reg_to_range;
        self.loop_domains = index.loop_use_index.loop_domains;
        self.transfer_loop_uses = index.loop_use_index.transfer_loop_uses;
        index.loop_use_index.cached.clear();
        self.loop_use_scores = index.loop_use_index.cached;
    }
}

pub(crate) struct BatchFunctionIndex {
    pub(super) components: crate::allocation::assignment::same_home::SameHomeComponents, // Tied-register union-find components for this function.
    degrees: Vec<u32>, // Interference degree indexed by `VirtualRegisterId`.
    pub(super) pressure_count: usize, // Failed homes at the start of this placement round.
    indexed_bits: Option<Vec<u64>>, // Optional focus bitset; `None` means every register has a CSR row.
    neighbor_offsets: Vec<u32>, // CSR row offsets into `neighbor_targets` (length `max_reg_id + 2`).
    neighbor_targets: Vec<VirtualRegisterId>, // Sorted interference neighbors for indexed registers.
    extra_neighbors: std::cell::RefCell<ExtraNeighborTable>, // Lazy fallback neighbor cache for registers excluded by `indexed_bits`.
    pub(super) live_points: Vec<u64>, // Total live-range point span per virtual register.
    pub(super) occurrence_counts: Vec<u32>, // Saturated occurrence count per virtual register.
    pub(super) zero_relief: Vec<bool>, // True for single-step, single-fragment temps whose spill cannot break interference.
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
    loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)>, // `(start, end, weight)` for blocks with `depth > 0` when `domains_sorted` holds.
    domain_min: LiveRangePoint, // Lowest point covered by `block_domains` (fast-path guard).
    domain_max: LiveRangePoint, // Exclusive upper bound of `block_domains`.
    transfer_loop_uses: Vec<u64>, // Pre-accumulated loop-weighted edge-transfer uses per virtual register.
    reg_to_range: Vec<u32>, // Dense map `VirtualRegisterId -> index in ranges.virtual_registers` (`u32::MAX` if absent).
    cached: Vec<std::cell::Cell<u64>>, // Memoized loop-use scores; `UNCOMPUTED` (`u64::MAX`) marks unqueried slots.
}

impl LoopUseIndex {
    const UNCOMPUTED: u64 = u64::MAX;

    fn rebuild(
        mut self,
        ranges: &FunctionLiveRanges,
        topology: std::sync::Arc<LoopTopology>,
        max_reg_id: usize,
        reg_to_range: Vec<u32>,
    ) -> Self {
        let depths = &topology.depths;
        if depths.is_empty() {
            self.topology = topology;
            self.domains_sorted = false;
            self.loop_domains.clear();
            self.domain_min = LiveRangePoint(0);
            self.domain_max = LiveRangePoint(0);
            self.transfer_loop_uses.clear();
            self.reg_to_range = reg_to_range;
            self.cached.clear();
            return self;
        }
        let block_domains = &ranges.block_domains;
        let domains_sorted = !block_domains.is_empty()
            && block_domains
                .windows(2)
                .all(|pair| pair[0].start <= pair[1].start && pair[0].end <= pair[1].end);
        self.loop_domains.clear();
        let (domain_min, domain_max) = if domains_sorted {
            for domain in block_domains {
                let depth = depths.get(domain.block.0 as usize).copied().unwrap_or(0);
                if depth > 0 {
                    self.loop_domains
                        .push((domain.start, domain.end, loop_depth_weight(depth)));
                }
            }
            (
                block_domains.first().unwrap().start,
                block_domains.last().unwrap().end,
            )
        } else {
            (LiveRangePoint(0), LiveRangePoint(0))
        };
        let len = max_reg_id + 1;
        self.transfer_loop_uses.clear();
        self.transfer_loop_uses.resize(len, 0);
        for transfer in &ranges.edge_transfers {
            let src_depth = depths.get(transfer.source.0 as usize).copied().unwrap_or(0);
            if src_depth > 0
                && let Some(slot) = self
                    .transfer_loop_uses
                    .get_mut(transfer.argument.0 as usize)
            {
                *slot = slot.saturating_add(loop_depth_weight(src_depth));
            }
            let tgt_depth = depths.get(transfer.target.0 as usize).copied().unwrap_or(0);
            if tgt_depth > 0
                && let Some(slot) = self
                    .transfer_loop_uses
                    .get_mut(transfer.parameter.0 as usize)
            {
                *slot = slot.saturating_add(loop_depth_weight(tgt_depth));
            }
        }
        self.cached.clear();
        self.cached
            .resize_with(len, || std::cell::Cell::new(Self::UNCOMPUTED));
        self.topology = topology;
        self.domains_sorted = domains_sorted;
        self.domain_min = domain_min;
        self.domain_max = domain_max;
        self.reg_to_range = reg_to_range;
        self
    }

    #[inline]
    fn get(&self, ranges: &FunctionLiveRanges, register: VirtualRegisterId) -> u64 {
        if self.topology.depths.is_empty() {
            return 0;
        }
        let reg_idx = register.0 as usize;
        let Some(cell) = self.cached.get(reg_idx) else {
            return 0;
        };
        let cached = cell.get();
        if cached != Self::UNCOMPUTED {
            return cached;
        }
        let mut total = self.transfer_loop_uses.get(reg_idx).copied().unwrap_or(0);
        if let Some(&range_idx) = self.reg_to_range.get(reg_idx)
            && range_idx != u32::MAX
            && let Some(range) = ranges.virtual_registers.get(range_idx as usize)
            && !range.occurrences.is_empty()
        {
            if self.domains_sorted {
                if let (Some(&(min_loop, _, _)), Some(&(_, max_loop, _))) =
                    (self.loop_domains.first(), self.loop_domains.last())
                {
                    let mut cursor = 0usize;
                    for occ in ranges.occurrences(range) {
                        let point = occ.point;
                        let weight = if point >= min_loop && point < max_loop {
                            let current = self.loop_domains[cursor];
                            if point >= current.0 && point < current.1 {
                                current.2
                            } else {
                                let domain_index = if point >= current.1 {
                                    let next = cursor + 1;
                                    if next < self.loop_domains.len()
                                        && point >= self.loop_domains[next].0
                                        && point < self.loop_domains[next].1
                                    {
                                        next
                                    } else {
                                        next + self.loop_domains[next..]
                                            .partition_point(|entry| entry.1 <= point)
                                    }
                                } else {
                                    self.loop_domains[..cursor]
                                        .partition_point(|entry| entry.1 <= point)
                                };
                                if domain_index < self.loop_domains.len() {
                                    cursor = domain_index;
                                    let domain = self.loop_domains[domain_index];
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
            cell.set(total);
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

#[derive(Default)]
pub(crate) struct LoopTopologyScratch {
    succ_offsets: Vec<usize>,
    succ_targets: Vec<usize>,
    index_of: Vec<u32>,
    lowlink: Vec<u32>,
    on_stack: Vec<bool>,
    component: Vec<usize>,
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
        let mut depths_by_pos = natural_and_scc_loop_depths_csr(
            block_count,
            &scratch.succ_offsets,
            &scratch.succ_targets,
            &pred_offsets,
            &pred_targets,
            dominance.as_ref(),
            &scratch.component,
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
        let (component, cyclic_nodes) =
            find_cyclic_sccs_csr(block_count, &succ_offsets, &succ_targets);
        if cyclic_nodes.is_empty() {
            return LoopTopology::default();
        }

        let (pred_offsets, pred_targets) =
            build_pred_csr(block_count, &succ_offsets, &succ_targets);
        let dominance = crate::allocation::BlockDominance::of_function(0, body).ok();
        let mut exits = Vec::new();
        let mut depths_by_pos = natural_and_scc_loop_depths_csr(
            block_count,
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_targets,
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

fn find_cyclic_sccs_csr_into(block_count: usize, scratch: &mut LoopTopologyScratch) {
    scratch.index_of.clear();
    scratch.index_of.resize(block_count, u32::MAX);
    scratch.lowlink.clear();
    scratch.lowlink.resize(block_count, 0);
    scratch.on_stack.clear();
    scratch.on_stack.resize(block_count, false);
    scratch.component.clear();
    scratch.component.resize(block_count, usize::MAX);
    scratch.tarjan_stack.clear();
    scratch.call_stack.clear();
    scratch.scc_scratch.clear();
    scratch.cyclic_nodes.clear();
    let succ_offsets = &scratch.succ_offsets;
    let succ_targets = &scratch.succ_targets;
    let mut next_idx = 0u32;

    for start in 0..block_count {
        if scratch.index_of[start] != u32::MAX {
            continue;
        }
        scratch.index_of[start] = next_idx;
        scratch.lowlink[start] = next_idx;
        next_idx += 1;
        scratch.tarjan_stack.push(start);
        scratch.on_stack[start] = true;
        scratch.call_stack.push((start, succ_offsets[start]));
        while let Some((node, edge_pos)) = scratch.call_stack.last_mut() {
            let node = *node;
            let edge_end = succ_offsets[node + 1];
            if *edge_pos < edge_end {
                let neighbor = succ_targets[*edge_pos];
                *edge_pos += 1;
                if scratch.index_of[neighbor] == u32::MAX {
                    scratch.index_of[neighbor] = next_idx;
                    scratch.lowlink[neighbor] = next_idx;
                    next_idx += 1;
                    scratch.tarjan_stack.push(neighbor);
                    scratch.on_stack[neighbor] = true;
                    scratch.call_stack.push((neighbor, succ_offsets[neighbor]));
                } else if scratch.on_stack[neighbor] {
                    scratch.lowlink[node] = scratch.lowlink[node].min(scratch.index_of[neighbor]);
                }
            } else {
                scratch.call_stack.pop();
                if let Some(&(parent, _)) = scratch.call_stack.last() {
                    scratch.lowlink[parent] = scratch.lowlink[parent].min(scratch.lowlink[node]);
                }
                if scratch.lowlink[node] == scratch.index_of[node] {
                    scratch.scc_scratch.clear();
                    while let Some(member) = scratch.tarjan_stack.pop() {
                        scratch.on_stack[member] = false;
                        scratch.component[member] = node;
                        scratch.scc_scratch.push(member);
                        if member == node {
                            break;
                        }
                    }
                    let is_loop = scratch.scc_scratch.len() > 1
                        || succ_targets[succ_offsets[scratch.scc_scratch[0]]
                            ..succ_offsets[scratch.scc_scratch[0] + 1]]
                            .contains(&scratch.scc_scratch[0]);
                    if is_loop {
                        scratch.cyclic_nodes.extend_from_slice(&scratch.scc_scratch);
                    }
                }
            }
        }
    }
}

fn find_cyclic_sccs_csr(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
) -> (Vec<usize>, Vec<usize>) {
    let mut index_of = vec![u32::MAX; block_count];
    let mut lowlink = vec![0u32; block_count];
    let mut on_stack = vec![false; block_count];
    let mut component = vec![usize::MAX; block_count];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(block_count);
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut scc_scratch: Vec<usize> = Vec::new();
    let mut cyclic_nodes: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;

    for start in 0..block_count {
        if index_of[start] != u32::MAX {
            continue;
        }
        index_of[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, succ_offsets[start]));
        while let Some((node, edge_pos)) = call_stack.last_mut() {
            let node = *node;
            let edge_end = succ_offsets[node + 1];
            if *edge_pos < edge_end {
                let neighbor = succ_targets[*edge_pos];
                *edge_pos += 1;
                if index_of[neighbor] == u32::MAX {
                    index_of[neighbor] = next_idx;
                    lowlink[neighbor] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(neighbor);
                    on_stack[neighbor] = true;
                    call_stack.push((neighbor, succ_offsets[neighbor]));
                } else if on_stack[neighbor] {
                    lowlink[node] = lowlink[node].min(index_of[neighbor]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[node]);
                }
                if lowlink[node] == index_of[node] {
                    scc_scratch.clear();
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        component[member] = node;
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
                        cyclic_nodes.extend_from_slice(&scc_scratch);
                    }
                }
            }
        }
    }
    (component, cyclic_nodes)
}

fn natural_and_scc_loop_depths_csr(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    pred_offsets: &[usize],
    pred_targets: &[usize],
    dominance: Option<&crate::allocation::BlockDominance>,
    component: &[usize],
    cyclic_nodes: &[usize],
    mut record_exit: impl FnMut(usize, usize),
) -> Vec<u32> {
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
            let comp = component[node];
            for &succ in &succ_targets[succ_offsets[node]..succ_offsets[node + 1]] {
                if component[succ] != comp {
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
    preds: &[Vec<usize>],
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
    for sources in preds {
        pred_offsets.push(pred_targets.len());
        pred_targets.extend_from_slice(sources);
    }
    pred_offsets.push(pred_targets.len());
    let (component, cyclic_nodes) = find_cyclic_sccs_csr(block_count, &succ_offsets, &succ_targets);
    natural_and_scc_loop_depths_csr(
        block_count,
        &succ_offsets,
        &succ_targets,
        &pred_offsets,
        &pred_targets,
        dominance,
        &component,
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
        let mut degrees = std::mem::take(&mut scratch.degrees);
        degrees.clear();
        degrees.resize(max_reg_id + 1, 0);
        for pair in &ranges.interference {
            let l_idx = pair.lower.0 as usize;
            let h_idx = pair.higher.0 as usize;
            let needed = l_idx.max(h_idx);
            if needed > max_reg_id {
                max_reg_id = needed;
                degrees.resize(max_reg_id + 1, 0);
            }
            degrees[l_idx] += 1;
            degrees[h_idx] += 1;
        }
        let indexed_bits = focus.map(|regs| {
            let mut bits = std::mem::take(&mut scratch.indexed_bits);
            bits.clear();
            bits.resize((max_reg_id + 1).div_ceil(64), 0);
            for &reg in regs {
                components.visit_members(reg, |member| {
                    let member_index = member.0 as usize;
                    if member_index <= max_reg_id {
                        bits[member_index >> 6] |= 1u64 << (member_index & 63);
                    }
                });
            }
            bits
        });
        let mut neighbor_offsets = std::mem::take(&mut scratch.neighbor_offsets);
        neighbor_offsets.clear();
        neighbor_offsets.resize(max_reg_id + 2, 0);
        if let Some(bits) = indexed_bits.as_deref() {
            for register_index in 0..=max_reg_id {
                let add = if (bits[register_index >> 6] & (1u64 << (register_index & 63))) != 0 {
                    degrees[register_index]
                } else {
                    0
                };
                neighbor_offsets[register_index + 1] = neighbor_offsets[register_index] + add;
            }
        } else {
            for register_index in 0..=max_reg_id {
                neighbor_offsets[register_index + 1] =
                    neighbor_offsets[register_index] + degrees[register_index];
            }
        }
        let cursors = &mut scratch.cursors;
        cursors.clear();
        cursors.extend_from_slice(&neighbor_offsets);
        let mut neighbor_targets = std::mem::take(&mut scratch.neighbor_targets);
        neighbor_targets.clear();
        neighbor_targets.resize(
            neighbor_offsets[max_reg_id + 1] as usize,
            VirtualRegisterId(0),
        );
        let row_unsorted = &mut scratch.row_unsorted;
        row_unsorted.clear();
        row_unsorted.resize(max_reg_id + 1, false);
        let mut any_row_unsorted = false;
        if let Some(bits) = indexed_bits.as_deref() {
            for pair in &ranges.interference {
                let l_idx = pair.lower.0 as usize;
                if (bits[l_idx >> 6] & (1u64 << (l_idx & 63))) != 0 {
                    let l_pos = cursors[l_idx] as usize;
                    if l_pos > neighbor_offsets[l_idx] as usize
                        && neighbor_targets[l_pos - 1] > pair.higher
                    {
                        row_unsorted[l_idx] = true;
                        any_row_unsorted = true;
                    }
                    neighbor_targets[l_pos] = pair.higher;
                    cursors[l_idx] = (l_pos + 1) as u32;
                }
                let h_idx = pair.higher.0 as usize;
                if (bits[h_idx >> 6] & (1u64 << (h_idx & 63))) != 0 {
                    let h_pos = cursors[h_idx] as usize;
                    if h_pos > neighbor_offsets[h_idx] as usize
                        && neighbor_targets[h_pos - 1] > pair.lower
                    {
                        row_unsorted[h_idx] = true;
                        any_row_unsorted = true;
                    }
                    neighbor_targets[h_pos] = pair.lower;
                    cursors[h_idx] = (h_pos + 1) as u32;
                }
            }
        } else {
            for pair in &ranges.interference {
                let l_idx = pair.lower.0 as usize;
                let h_idx = pair.higher.0 as usize;
                let l_pos = cursors[l_idx] as usize;
                if l_pos > neighbor_offsets[l_idx] as usize
                    && neighbor_targets[l_pos - 1] > pair.higher
                {
                    row_unsorted[l_idx] = true;
                    any_row_unsorted = true;
                }
                neighbor_targets[l_pos] = pair.higher;
                cursors[l_idx] = (l_pos + 1) as u32;
                let h_pos = cursors[h_idx] as usize;
                if h_pos > neighbor_offsets[h_idx] as usize
                    && neighbor_targets[h_pos - 1] > pair.lower
                {
                    row_unsorted[h_idx] = true;
                    any_row_unsorted = true;
                }
                neighbor_targets[h_pos] = pair.lower;
                cursors[h_idx] = (h_pos + 1) as u32;
            }
        }
        if any_row_unsorted {
            for reg_idx in 0..=max_reg_id {
                if row_unsorted[reg_idx] {
                    let start = neighbor_offsets[reg_idx] as usize;
                    let end = neighbor_offsets[reg_idx + 1] as usize;
                    neighbor_targets[start..end].sort_unstable();
                }
            }
        }
        let topology = cached_topology
            .cloned()
            .unwrap_or_else(|| std::sync::Arc::new(compute_loop_topology(ranges, body)));
        let depths = &topology.depths;
        let mut live_points = std::mem::take(&mut scratch.live_points);
        live_points.clear();
        live_points.resize(max_reg_id + 1, 0);
        let mut occurrence_counts = std::mem::take(&mut scratch.occurrence_counts);
        occurrence_counts.clear();
        occurrence_counts.resize(max_reg_id + 1, 0);
        let mut zero_relief = std::mem::take(&mut scratch.zero_relief);
        zero_relief.clear();
        zero_relief.resize(max_reg_id + 1, false);
        let in_edge_transfer = &mut scratch.in_edge_transfer;
        in_edge_transfer.clear();
        in_edge_transfer.resize(max_reg_id + 1, false);
        for transfer in &ranges.edge_transfers {
            in_edge_transfer[transfer.argument.0 as usize] = true;
            in_edge_transfer[transfer.parameter.0 as usize] = true;
        }
        let mut reg_to_range = std::mem::take(&mut scratch.reg_to_range);
        reg_to_range.clear();
        if !depths.is_empty() {
            reg_to_range.resize(max_reg_id + 1, u32::MAX);
        }
        for (range_idx, range) in ranges.virtual_registers.iter().enumerate() {
            let reg_idx = range.virtual_register.0 as usize;
            let points: u64 = ranges
                .fragments(range)
                .iter()
                .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                .sum();
            live_points[reg_idx] = points;
            occurrence_counts[reg_idx] = u32::try_from(range.occurrences.len()).unwrap_or(u32::MAX);
            // A single-fragment, single-step live range (`points <= 2`, e.g.,
            // adjacent def -> use with no intervening instructions and no edge
            // transfers/connectors) cannot break any interference edge when
            // spilled; spilling it emits FrameAddress + Store + FrameAddress +
            // Load in place, adding pressure and an immediate STLF stall.
            zero_relief[reg_idx] = points > 0
                && points <= 2
                && range.fragments.len() == 1
                && range.edge_connectors.is_empty()
                && !in_edge_transfer[reg_idx];
            if !reg_to_range.is_empty() {
                reg_to_range[reg_idx] = range_idx as u32;
            }
        }
        let loop_use_index = LoopUseIndex {
            topology: std::sync::Arc::clone(&topology),
            domains_sorted: false,
            loop_domains: std::mem::take(&mut scratch.loop_domains),
            domain_min: LiveRangePoint(0),
            domain_max: LiveRangePoint(0),
            transfer_loop_uses: std::mem::take(&mut scratch.transfer_loop_uses),
            reg_to_range: Vec::new(),
            cached: std::mem::take(&mut scratch.loop_use_scores),
        }
        .rebuild(
            ranges,
            std::sync::Arc::clone(&topology),
            max_reg_id,
            reg_to_range,
        );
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
            degrees,
            pressure_count: focus.map_or(0, <[_]>::len),
            indexed_bits,
            neighbor_offsets,
            neighbor_targets,
            extra_neighbors: std::cell::RefCell::new(ExtraNeighborTable::default()),
            live_points,
            occurrence_counts,
            zero_relief,
            loop_use_index,
            topology,
            component_unit_masks,
        }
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
        self.degrees.get(register.0 as usize).copied().unwrap_or(0) as usize
    }

    #[inline]
    fn is_indexed(&self, register: VirtualRegisterId) -> bool {
        let Some(bits) = self.indexed_bits.as_deref() else {
            return true;
        };
        let register_index = register.0 as usize;
        bits.get(register_index >> 6)
            .is_some_and(|&word| (word & (1u64 << (register_index & 63))) != 0)
    }

    pub(super) fn register_neighbors(
        &self,
        ranges: &FunctionLiveRanges,
        register: VirtualRegisterId,
    ) -> std::borrow::Cow<'_, [VirtualRegisterId]> {
        let register_index = register.0 as usize;
        if register_index + 1 >= self.neighbor_offsets.len() {
            return std::borrow::Cow::Borrowed(&[]);
        }
        if self.is_indexed(register) {
            let start = self.neighbor_offsets[register_index] as usize;
            let end = self.neighbor_offsets[register_index + 1] as usize;
            return std::borrow::Cow::Borrowed(&self.neighbor_targets[start..end]);
        }
        let mut neighbor_rows = self.extra_neighbors.borrow_mut();
        let neighbors = neighbor_rows.get_or_insert_with(register, || {
            let mut list = Vec::with_capacity(self.register_degree(register));
            for pair in &ranges.interference {
                if pair.lower == register {
                    list.push(pair.higher);
                } else if pair.higher == register {
                    list.push(pair.lower);
                }
            }
            if !list.is_sorted() {
                list.sort_unstable();
            }
            list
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
    entries: Vec<(VirtualRegisterId, Vec<VirtualRegisterId>)>, // Linearly scanned up to `EXTRA_NEIGHBOR_INLINE_LIMIT` (16) entries.
    slots: Option<Box<[u32]>>, // Open-addressed index into `entries` once above 16 entries; rehashed above 50% load.
}

impl ExtraNeighborTable {
    fn find_index(&self, register: VirtualRegisterId) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing, _)| *existing == register);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_virtual_register_id(register) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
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
        build: impl FnOnce() -> Vec<VirtualRegisterId>,
    ) -> &[VirtualRegisterId] {
        if let Some(entry_index) = self.find_index(register) {
            return self.entries[entry_index].1.as_slice();
        }
        let entry_index = self.entries.len();
        self.entries.push((register, build()));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > EXTRA_NEIGHBOR_INLINE_LIMIT {
            self.rehash();
        }
        self.entries[entry_index].1.as_slice()
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EXTRA_NEIGHBOR_EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (entry_register, _)) in self.entries.iter().enumerate() {
            let compact_index =
                u32::try_from(entry_index).expect("extra neighbor count fits in u32");
            debug_assert_ne!(compact_index, EXTRA_NEIGHBOR_EMPTY_SLOT);
            let mut slot_position =
                (hash_virtual_register_id(*entry_register) as usize) & slot_mask;
            while slots[slot_position] != EXTRA_NEIGHBOR_EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = compact_index;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let register_hash = hash_virtual_register_id(self.entries[entry_index].0);
        let compact_index = u32::try_from(entry_index).expect("extra neighbor count fits in u32");
        debug_assert_ne!(compact_index, EXTRA_NEIGHBOR_EMPTY_SLOT);
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (register_hash as usize) & slot_mask;
        while slots[slot_position] != EXTRA_NEIGHBOR_EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = compact_index;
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
            let built = table.get_or_insert_with(reg, || vec![VirtualRegisterId(step)]);
            assert_eq!(built, &[VirtualRegisterId(step)]);
            let reused = table.get_or_insert_with(reg, || panic!("row must be reused"));
            assert_eq!(reused, &[VirtualRegisterId(step)]);
        }
        assert!(table.slots.is_some());
        assert_eq!(table.entries.len(), 36);
        for step in 1u32..=36 {
            let reg = VirtualRegisterId(step * 9);
            let reused = table.get_or_insert_with(reg, || panic!("row must remain indexed"));
            assert_eq!(reused, &[VirtualRegisterId(step)]);
        }
    }
}
