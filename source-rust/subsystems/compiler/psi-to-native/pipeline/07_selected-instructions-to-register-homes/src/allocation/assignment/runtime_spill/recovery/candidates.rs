//! Recovery candidate enumeration, transformation concatenation, and per-function interference indexing.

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
    plan.functions
        .get(function)
        .into_iter()
        .flat_map(|body| {
            body.virtual_registers
                .iter()
                .filter(|register| is_recovery_candidate(body, register))
                .map(move |register| (function, register.id))
        })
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
    match register.origin {
        VirtualRegisterOrigin::InstructionResult { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. } => true,
        VirtualRegisterOrigin::AbiTransport { place, .. } => {
            !body.normalized_foreign_calls.iter().any(|call| {
                call.call
                    .result
                    .structural_home()
                    .is_some_and(|home| home.place() == place)
            })
        }
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            register
                .scalar_type
                .as_integer()
                .is_some_and(|integer| matches!(integer.bits(), Some(8 | 16 | 32 | 64 | 128 | 256)))
                || body
                    .blocks
                    .instruction_block(instruction)
                    .and_then(|block| {
                        let index = body.blocks.instruction_index_in_block(block, instruction)?;
                        body.blocks[block].instructions.get(index)
                    })
                    .is_some_and(|definition| {
                        matches!(
                            definition.kind,
                            selected_instructions::SelectedInstructionKind::FrameAddress { .. }
                        )
                    })
                || body.is_entry_register(register)
        }
        _ => body.is_entry_register(register),
    }
}

pub(crate) fn transformations(
    prefix: &[PostAllocationSelectedTransformation],
    recorded: &[PostAllocationSelectedTransformation],
) -> Vec<PostAllocationSelectedTransformation> {
    prefix.iter().chain(recorded).cloned().collect()
}

pub(crate) struct BatchFunctionIndex {
    pub(super) components: crate::allocation::assignment::same_home::SameHomeComponents,
    neighbor_offsets: Vec<u32>,
    neighbor_targets: Vec<VirtualRegisterId>,
    pub(super) live_points: Vec<u64>,
    loop_use_index: LoopUseIndex,
}

/// On-demand per-register loop-use scorer. Spill recovery queries only the
/// small neighborhood of the failed component (typically tens of registers)
/// rather than all virtual registers in the function.
struct LoopUseIndex {
    depths: Vec<u32>,
    domains_sorted: bool,
    loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)>,
    domain_min: LiveRangePoint,
    domain_max: LiveRangePoint,
    transfer_loop_uses: Vec<u64>,
    reg_to_range: Vec<u32>,
    cached: Vec<std::cell::Cell<u64>>,
}

impl LoopUseIndex {
    const UNCOMPUTED: u64 = u64::MAX;

    fn new(
        ranges: &FunctionLiveRanges,
        depths: Vec<u32>,
        max_reg_id: usize,
        reg_to_range: Vec<u32>,
    ) -> Self {
        if depths.is_empty() {
            return Self {
                depths,
                domains_sorted: false,
                loop_domains: Vec::new(),
                domain_min: LiveRangePoint(0),
                domain_max: LiveRangePoint(0),
                transfer_loop_uses: Vec::new(),
                reg_to_range: Vec::new(),
                cached: Vec::new(),
            };
        }
        let block_domains = &ranges.block_domains;
        let domains_sorted = !block_domains.is_empty()
            && block_domains
                .windows(2)
                .all(|w| w[0].start <= w[1].start && w[0].end <= w[1].end);
        let mut loop_domains = Vec::new();
        let (domain_min, domain_max) = if domains_sorted {
            for d in block_domains {
                let depth = depths.get(d.block.0 as usize).copied().unwrap_or(0);
                if depth > 0 {
                    loop_domains.push((d.start, d.end, loop_depth_weight(depth)));
                }
            }
            (
                block_domains.first().unwrap().start,
                block_domains.last().unwrap().end,
            )
        } else {
            (LiveRangePoint(0), LiveRangePoint(0))
        };
        let mut transfer_loop_uses = vec![0u64; max_reg_id + 1];
        for transfer in &ranges.edge_transfers {
            let src_depth = depths.get(transfer.source.0 as usize).copied().unwrap_or(0);
            if src_depth > 0
                && let Some(slot) = transfer_loop_uses.get_mut(transfer.argument.0 as usize)
            {
                *slot = slot.saturating_add(loop_depth_weight(src_depth));
            }
            let tgt_depth = depths.get(transfer.target.0 as usize).copied().unwrap_or(0);
            if tgt_depth > 0
                && let Some(slot) = transfer_loop_uses.get_mut(transfer.parameter.0 as usize)
            {
                *slot = slot.saturating_add(loop_depth_weight(tgt_depth));
            }
        }
        let cached = vec![std::cell::Cell::new(Self::UNCOMPUTED); max_reg_id + 1];
        Self {
            depths,
            domains_sorted,
            loop_domains,
            domain_min,
            domain_max,
            transfer_loop_uses,
            reg_to_range,
            cached,
        }
    }

    #[inline]
    fn get(&self, ranges: &FunctionLiveRanges, register: VirtualRegisterId) -> u64 {
        if self.depths.is_empty() {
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
                    for occ in &range.occurrences {
                        let point = occ.point;
                        let weight = if point >= min_loop && point < max_loop {
                            let cur = self.loop_domains[cursor];
                            if point >= cur.0 && point < cur.1 {
                                cur.2
                            } else {
                                let idx = if point >= cur.1 {
                                    let next = cursor + 1;
                                    if next < self.loop_domains.len()
                                        && point >= self.loop_domains[next].0
                                        && point < self.loop_domains[next].1
                                    {
                                        next
                                    } else {
                                        next + self.loop_domains[next..]
                                            .partition_point(|d| d.1 <= point)
                                    }
                                } else {
                                    self.loop_domains[..cursor].partition_point(|d| d.1 <= point)
                                };
                                if idx < self.loop_domains.len() {
                                    cursor = idx;
                                    let d = self.loop_domains[idx];
                                    if point >= d.0 && point < d.1 { d.2 } else { 0 }
                                } else {
                                    0
                                }
                            }
                        } else if point < self.domain_min || point >= self.domain_max {
                            range
                                .fragments
                                .iter()
                                .find(|f| f.start <= point && point < f.end)
                                .and_then(|f| self.depths.get(f.block.0 as usize).copied())
                                .filter(|&depth| depth > 0)
                                .map_or(0, loop_depth_weight)
                        } else {
                            0
                        };
                        if weight > 0 {
                            let access_cost = match occ.access {
                                RegisterOperandAccess::UseDef => 2,
                                _ => 1,
                            };
                            total = total.saturating_add(weight.saturating_mul(access_cost));
                        }
                    }
                }
            } else {
                let block_domains = &ranges.block_domains;
                for occ in &range.occurrences {
                    let block = block_domains
                        .iter()
                        .find(|d| d.start <= occ.point && occ.point < d.end)
                        .map(|d| d.block)
                        .or_else(|| {
                            range
                                .fragments
                                .iter()
                                .find(|f| f.start <= occ.point && occ.point < f.end)
                                .map(|f| f.block)
                        });
                    if let Some(block) = block {
                        let depth = self.depths.get(block.0 as usize).copied().unwrap_or(0);
                        if depth > 0 {
                            let access_cost = match occ.access {
                                RegisterOperandAccess::UseDef => 2,
                                _ => 1,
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

/// Identifies blocks inside backward-branch intervals `[target..=source]` where
/// `target <= source`, returning per-`SelectedBlockId` loop nesting depths.
/// Multiple back-edges targeting the same header merge into one interval
/// `[header..=max_latch]` so `continue` edges do not inflate nesting depth.
pub(super) fn compute_loop_block_depths(
    ranges: &FunctionLiveRanges,
    body: Option<&SelectedFunction>,
) -> Vec<u32> {
    if let Some(body) = body {
        let block_count = body.blocks.len();
        if block_count == 0 {
            return Vec::new();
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
        let mut max_latch = vec![u32::MAX; block_count];
        let mut has_back_edge = false;
        for src_pos in 0..block_count {
            for successor in terminator_successors(&body.blocks[src_pos].terminator) {
                if let Some(tgt_pos) = position(successor.block)
                    && tgt_pos <= src_pos
                {
                    has_back_edge = true;
                    let slot = &mut max_latch[tgt_pos];
                    let src_u32 = src_pos as u32;
                    if *slot == u32::MAX || src_u32 > *slot {
                        *slot = src_u32;
                    }
                }
            }
        }
        if !has_back_edge {
            return Vec::new();
        }
        let mut diff = vec![0i32; block_count + 1];
        for (header, &latch) in max_latch.iter().enumerate() {
            if latch != u32::MAX {
                diff[header] += 1;
                diff[latch as usize + 1] -= 1;
            }
        }
        let max_block_id = (0..block_count)
            .map(|pos| body.blocks[pos].id.0 as usize)
            .max()
            .unwrap_or(0);
        let mut depths = vec![0u32; max_block_id + 1];
        let mut active = 0i32;
        for pos in 0..block_count {
            active += diff[pos];
            if active > 0 {
                depths[body.blocks[pos].id.0 as usize] = active as u32;
            }
        }
        return depths;
    }

    // Fallback when only `FunctionLiveRanges` is available: infer back-edges
    // from edge transfers and live-range edge connectors.
    let mut max_block_id: Option<usize> = None;
    let mut observe_back_edge = |source: SelectedBlockId, target: SelectedBlockId| {
        if target.0 <= source.0 {
            let hi = source.0 as usize;
            max_block_id = Some(max_block_id.map_or(hi, |prev| prev.max(hi)));
        }
    };
    for transfer in &ranges.edge_transfers {
        observe_back_edge(transfer.source, transfer.target);
    }
    for range in &ranges.virtual_registers {
        for connector in &range.edge_connectors {
            observe_back_edge(connector.source, connector.target);
        }
    }
    for unit in &ranges.architectural_units {
        for connector in &unit.edge_connectors {
            observe_back_edge(connector.source, connector.target);
        }
    }
    let Some(max_id) = max_block_id else {
        return Vec::new();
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
        for connector in &range.edge_connectors {
            record(connector.source, connector.target);
        }
    }
    for unit in &ranges.architectural_units {
        for connector in &unit.edge_connectors {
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
    depths
}

/// Computes per-register depth-weighted occurrence counts inside loop blocks.
/// Values live-through a loop with zero occurrences inside the loop score 0.
pub(super) fn compute_loop_uses(
    ranges: &FunctionLiveRanges,
    body: Option<&SelectedFunction>,
    max_reg_id: usize,
) -> Vec<u64> {
    let depths = compute_loop_block_depths(ranges, body);
    if depths.is_empty() {
        return Vec::new();
    }
    let mut loop_uses = vec![0u64; max_reg_id + 1];
    let block_domains = &ranges.block_domains;
    let domains_sorted = !block_domains.is_empty()
        && block_domains
            .windows(2)
            .all(|w| w[0].start <= w[1].start && w[0].end <= w[1].end);
    if domains_sorted {
        let mut loop_domains: Vec<(LiveRangePoint, LiveRangePoint, u64)> = Vec::new();
        for d in block_domains {
            let depth = depths.get(d.block.0 as usize).copied().unwrap_or(0);
            if depth > 0 {
                loop_domains.push((d.start, d.end, loop_depth_weight(depth)));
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
                for occ in &range.occurrences {
                    let point = occ.point;
                    let weight = if point >= min_loop && point < max_loop {
                        let cur = loop_domains[cursor];
                        if point >= cur.0 && point < cur.1 {
                            cur.2
                        } else {
                            let idx = if point >= cur.1 {
                                let next = cursor + 1;
                                if next < loop_domains.len()
                                    && point >= loop_domains[next].0
                                    && point < loop_domains[next].1
                                {
                                    next
                                } else {
                                    next + loop_domains[next..].partition_point(|d| d.1 <= point)
                                }
                            } else {
                                loop_domains[..cursor].partition_point(|d| d.1 <= point)
                            };
                            if idx < loop_domains.len() {
                                cursor = idx;
                                let d = loop_domains[idx];
                                if point >= d.0 && point < d.1 { d.2 } else { 0 }
                            } else {
                                0
                            }
                        }
                    } else if point < domain_min || point >= domain_max {
                        range
                            .fragments
                            .iter()
                            .find(|f| f.start <= point && point < f.end)
                            .and_then(|f| depths.get(f.block.0 as usize).copied())
                            .filter(|&depth| depth > 0)
                            .map_or(0, loop_depth_weight)
                    } else {
                        0
                    };
                    if weight > 0 {
                        let access_cost = match occ.access {
                            RegisterOperandAccess::UseDef => 2,
                            _ => 1,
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
                if let Some(d) = block_domains
                    .iter()
                    .find(|d| d.start <= point && point < d.end)
                {
                    return Some(d.block);
                }
                fragments
                    .iter()
                    .find(|f| f.start <= point && point < f.end)
                    .map(|f| f.block)
            };
        for range in &ranges.virtual_registers {
            let reg_idx = range.virtual_register.0 as usize;
            if reg_idx >= loop_uses.len() {
                continue;
            }
            let mut total = 0u64;
            for occ in &range.occurrences {
                if let Some(block) = block_for_point(occ.point, &range.fragments) {
                    let depth = depths.get(block.0 as usize).copied().unwrap_or(0);
                    if depth > 0 {
                        let access_cost = match occ.access {
                            RegisterOperandAccess::UseDef => 2,
                            _ => 1,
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

    pub(crate) fn with_function(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
    ) -> Self {
        Self::with_function_and_depths(ranges, body, None)
    }

    pub(crate) fn with_function_and_depths(
        ranges: &FunctionLiveRanges,
        body: Option<&SelectedFunction>,
        cached_depths: Option<&[u32]>,
    ) -> Self {
        let components =
            crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
        let max_reg_id = ranges
            .virtual_registers
            .iter()
            .map(|r| r.virtual_register.0 as usize)
            .chain(
                ranges
                    .interference
                    .iter()
                    .flat_map(|p| [p.lower.0 as usize, p.higher.0 as usize]),
            )
            .chain(
                ranges
                    .edge_transfers
                    .iter()
                    .flat_map(|t| [t.argument.0 as usize, t.parameter.0 as usize]),
            )
            .max()
            .unwrap_or(0);
        let mut counts = vec![0u32; max_reg_id + 1];
        for pair in &ranges.interference {
            counts[pair.lower.0 as usize] += 1;
            counts[pair.higher.0 as usize] += 1;
        }
        let mut neighbor_offsets = vec![0u32; max_reg_id + 2];
        for i in 0..=max_reg_id {
            neighbor_offsets[i + 1] = neighbor_offsets[i] + counts[i];
        }
        let mut cursors = neighbor_offsets.clone();
        let mut neighbor_targets =
            vec![VirtualRegisterId(0); neighbor_offsets[max_reg_id + 1] as usize];
        for pair in &ranges.interference {
            let l_idx = pair.lower.0 as usize;
            let h_idx = pair.higher.0 as usize;
            let lc = &mut cursors[l_idx];
            neighbor_targets[*lc as usize] = pair.higher;
            *lc += 1;
            let hc = &mut cursors[h_idx];
            neighbor_targets[*hc as usize] = pair.lower;
            *hc += 1;
        }
        for reg_idx in 0..=max_reg_id {
            let start = neighbor_offsets[reg_idx] as usize;
            let end = neighbor_offsets[reg_idx + 1] as usize;
            let slice = &mut neighbor_targets[start..end];
            if slice.len() > 1 && slice.windows(2).any(|w| w[0] > w[1]) {
                slice.sort_unstable();
            }
        }
        let depths = match cached_depths {
            Some(depths) => depths.to_vec(),
            None => compute_loop_block_depths(ranges, body),
        };
        let mut live_points = vec![0u64; max_reg_id + 1];
        let mut reg_to_range = if depths.is_empty() {
            Vec::new()
        } else {
            vec![u32::MAX; max_reg_id + 1]
        };
        for (range_idx, range) in ranges.virtual_registers.iter().enumerate() {
            let reg_idx = range.virtual_register.0 as usize;
            let points: u64 = range
                .fragments
                .iter()
                .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                .sum();
            live_points[reg_idx] = points;
            if !reg_to_range.is_empty() {
                reg_to_range[reg_idx] = range_idx as u32;
            }
        }
        let loop_use_index = LoopUseIndex::new(ranges, depths, max_reg_id, reg_to_range);
        Self {
            components,
            neighbor_offsets,
            neighbor_targets,
            live_points,
            loop_use_index,
        }
    }

    #[inline]
    pub(super) fn loop_uses_of(
        &self,
        ranges: &FunctionLiveRanges,
        register: VirtualRegisterId,
    ) -> u64 {
        self.loop_use_index.get(ranges, register)
    }

    #[inline]
    pub(super) fn register_neighbors(&self, register: VirtualRegisterId) -> &[VirtualRegisterId] {
        let idx = register.0 as usize;
        if idx + 1 >= self.neighbor_offsets.len() {
            return &[];
        }
        let start = self.neighbor_offsets[idx] as usize;
        let end = self.neighbor_offsets[idx + 1] as usize;
        &self.neighbor_targets[start..end]
    }
}
