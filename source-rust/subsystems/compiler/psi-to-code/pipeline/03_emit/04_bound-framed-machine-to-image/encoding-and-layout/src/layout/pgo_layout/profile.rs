// Empirical PGO edge-count profile (`optimization_core::PgoProfile`) and static loop/cold branch-weight analysis for `pgo_layout`.

use machine_code::{FunctionFragment, FunctionFragmentControlProvenance, ResolvedBranchEvidence};
pub(crate) use optimization_core::PgoProfile;
use selected_instructions::SelectedBlockId;
use semantic_vocabulary::MachineId;
use target_vocabulary::CallSiteOwner;

/// Static weight for loop back-edges and intra-loop hot body edges.
pub(crate) const WEIGHT_HOT: u64 = 100;
/// Static weight for ordinary warm edges.
pub(crate) const WEIGHT_WARM: u64 = 10;
/// Static weight for edges targeting cold blocks (traps, crashes, aborts, cleanups).
pub(crate) const WEIGHT_COLD: u64 = 1;

/// Typed adapter methods over shared `optimization_core::PgoProfile`.
pub(crate) trait PgoProfileExt {
    fn edge_count(
        &self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
    ) -> Option<u64>;

    #[cfg(test)]
    fn record_edge(
        &mut self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
        count: u64,
    );
}

impl PgoProfileExt for PgoProfile {
    #[inline]
    fn edge_count(
        &self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
    ) -> Option<u64> {
        self.edge_count_raw(machine.get(), source.0, destination.0)
    }

    #[cfg(test)]
    fn record_edge(
        &mut self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
        count: u64,
    ) {
        self.record_edge_raw(machine.get(), source.0, destination.0, count);
    }
}

/// Sorts key/value entries stably by key and keeps the last entry for any
/// duplicate key, matching `BTreeMap::insert` precedence without tree nodes.
fn finalize_sorted_last_wins<K: Ord, V>(entries: &mut Vec<(K, V)>) {
    if entries.len() <= 1 {
        return;
    }
    if !entries.is_sorted_by_key(|(key, _)| key) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    let mut write = 0usize;
    let entry_count = entries.len();
    for read in 0..entry_count {
        if read + 1 < entry_count && entries[read].0 == entries[read + 1].0 {
            continue;
        }
        if write != read {
            entries.swap(write, read);
        }
        write += 1;
    }
    entries.truncate(write);
}

/// Storage for resolved CFG edge weights.
///
/// When no empirical profile is active (`Static`), edge weights are computed in
/// O(1) directly from `is_cold` and `in_loop` without allocating, sorting, or
/// binary-searching a per-edge vector.
#[derive(Debug, Clone, Default)]
enum EdgeWeightTable {
    #[default]
    Empty,
    Static,
    Empirical(Vec<((u32, u32), u64)>),
}

/// Resolved per-block coldness and per-edge execution weights for one function.
#[derive(Debug, Clone, Default)]
pub(crate) struct FunctionBranchWeights {
    pub(crate) is_cold: Vec<bool>, // Indexed by block position; entry block (0) is never cold.
    pub(crate) in_loop: Vec<bool>, // Indexed by block position; true for natural loop headers and bodies.
    edge_weights: EdgeWeightTable, // `Static` avoids per-edge allocation when no empirical profile is active.
    // Recycled per-worker analysis scratch buffers (0 allocs in steady state).
    block_index: Vec<(SelectedBlockId, u32)>,
    succ_offsets: Vec<u32>,
    succ_targets: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_targets: Vec<u32>,
    dfs_state: Vec<u8>,
    back_edges: Vec<(u32, u32)>,
    dfs_stack: Vec<(u32, u32)>,
    loop_worklist: Vec<u32>,
}

impl FunctionBranchWeights {
    pub(super) fn buffer_bytes(&self) -> usize {
        let edges = match &self.edge_weights {
            EdgeWeightTable::Empty | EdgeWeightTable::Static => 0,
            EdgeWeightTable::Empirical(rows) => rows.capacity() * size_of::<((u32, u32), u64)>(),
        };
        edges
            + self.is_cold.capacity()
            + self.in_loop.capacity()
            + self.block_index.capacity() * size_of::<(SelectedBlockId, u32)>()
            + (self.succ_offsets.capacity()
                + self.succ_targets.capacity()
                + self.pred_offsets.capacity()
                + self.pred_targets.capacity()
                + self.loop_worklist.capacity())
                * size_of::<u32>()
            + self.dfs_state.capacity()
            + (self.back_edges.capacity() + self.dfs_stack.capacity()) * size_of::<(u32, u32)>()
    }
}

#[cfg(test)]
const MAX_SAMPLED_WEIGHT: u32 = 1_000_000;
#[cfg(test)]
const UNPROFILED_SAMPLED_WEIGHT: u32 = u32::MAX;
const EMPIRICAL_UNPROFILED: u8 = 0;
const EMPIRICAL_ZERO: u8 = 1;
const EMPIRICAL_NONZERO: u8 = 2;

impl FunctionBranchWeights {
    // Use sampled incoming counts where present. Keep the existing layout
    // priors for unprofiled blocks. Bound counts so aggregate cost fits u64.
    #[cfg(test)]
    pub(crate) fn frequencies(
        &self,
        fragment: &FunctionFragment,
        profile: &PgoProfile,
    ) -> Vec<u64> {
        let mut weights: Vec<_> = (0..fragment.blocks.len())
            .map(|block_index| {
                if self.is_cold[block_index] {
                    WEIGHT_COLD
                } else if self.in_loop[block_index] {
                    WEIGHT_HOT
                } else {
                    WEIGHT_WARM
                }
            })
            .collect();
        if !profile.is_empty()
            && let EdgeWeightTable::Empirical(edges) = &self.edge_weights
        {
            let mut sampled = vec![UNPROFILED_SAMPLED_WEIGHT; weights.len()];
            for &((source, destination), _) in edges {
                if let Some(sample_count) = profile.edge_count(
                    fragment.machine,
                    fragment.blocks[source as usize].block,
                    fragment.blocks[destination as usize].block,
                ) {
                    let add = sample_count.min(u64::from(MAX_SAMPLED_WEIGHT)) as u32;
                    let slot = &mut sampled[destination as usize];
                    *slot = if *slot == UNPROFILED_SAMPLED_WEIGHT {
                        add
                    } else {
                        slot.saturating_add(add).min(MAX_SAMPLED_WEIGHT)
                    };
                }
            }
            for (weight, count) in weights.iter_mut().zip(sampled) {
                if count != UNPROFILED_SAMPLED_WEIGHT {
                    *weight = u64::from(count);
                }
            }
        }
        weights
    }

    #[inline]
    pub(crate) fn edge_weight(&self, source: usize, destination: usize) -> u64 {
        match &self.edge_weights {
            EdgeWeightTable::Empty => WEIGHT_WARM,
            EdgeWeightTable::Static => {
                if source >= self.in_loop.len() || destination >= self.is_cold.len() {
                    return WEIGHT_WARM;
                }
                if self.is_cold[destination] {
                    WEIGHT_COLD
                } else if self.in_loop[source] && self.in_loop[destination] {
                    WEIGHT_HOT
                } else {
                    WEIGHT_WARM
                }
            }
            EdgeWeightTable::Empirical(edges) => {
                let (Ok(source), Ok(destination)) =
                    (u32::try_from(source), u32::try_from(destination))
                else {
                    return WEIGHT_WARM;
                };
                edges
                    .binary_search_by_key(&(source, destination), |&(edge, _)| edge)
                    .ok()
                    .map_or(WEIGHT_WARM, |position| edges[position].1)
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn analyze(fragment: &FunctionFragment, profile: &PgoProfile) -> Self {
        let mut weights = Self::default();
        weights.analyze_into(fragment, profile);
        weights
    }

    pub(crate) fn analyze_into(&mut self, fragment: &FunctionFragment, profile: &PgoProfile) {
        let count = fragment.blocks.len();
        self.is_cold.clear();
        self.is_cold.resize(count, false);
        self.in_loop.clear();
        self.in_loop.resize(count, false);
        if count == 0 || count >= u32::MAX as usize {
            self.edge_weights = EdgeWeightTable::Empty;
            return;
        }
        let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
        self.block_index.clear();
        if !blocks_sorted {
            self.block_index.extend(
                fragment
                    .blocks
                    .iter()
                    .enumerate()
                    .map(|(block_pos, block)| (block.block, block_pos as u32)),
            );
            self.block_index.sort_unstable_by_key(|(id, _)| *id);
        }
        let block_index = &self.block_index;
        let index_of = |id: SelectedBlockId| -> Option<u32> {
            if blocks_sorted {
                let direct = id.0 as usize;
                if fragment
                    .blocks
                    .get(direct)
                    .is_some_and(|block| block.block == id)
                {
                    return Some(direct as u32);
                }
                fragment
                    .blocks
                    .binary_search_by_key(&id, |block| block.block)
                    .ok()
                    .map(|position| position as u32)
            } else {
                block_index
                    .binary_search_by_key(&id, |(block_id, _)| *block_id)
                    .ok()
                    .map(|position| block_index[position].1)
            }
        };

        let succ_offsets = &mut self.succ_offsets;
        succ_offsets.clear();
        succ_offsets.reserve(count + 1);
        succ_offsets.push(0);
        let succ_targets = &mut self.succ_targets;
        succ_targets.clear();
        succ_targets.reserve(count.saturating_mul(2));
        let mut any_directly_cold = false;

        for (source, block) in fragment.blocks.iter().enumerate() {
            let mut terminated = false;
            for row in &block.instructions {
                if source > 0 && is_cold_control(&row.control) {
                    self.is_cold[source] = true;
                    any_directly_cold = true;
                }
                if is_exiting_control(&row.control) {
                    terminated = true;
                }
                if let Some(branch) = row.branch.as_deref() {
                    terminated = true;
                    match branch {
                        ResolvedBranchEvidence::Jump(jump) => {
                            if let Some(destination) = index_of(jump.target_block) {
                                succ_targets.push(destination);
                            }
                        }
                        ResolvedBranchEvidence::Conditional(cond) => {
                            if let Some(taken) = index_of(cond.when_taken_block) {
                                succ_targets.push(taken);
                            }
                            if let Some(fall) = index_of(cond.when_fallthrough_block) {
                                succ_targets.push(fall);
                            }
                        }
                    }
                }
            }
            if !terminated && source + 1 < count {
                succ_targets.push((source + 1) as u32);
            }
            let Ok(offset) = u32::try_from(succ_targets.len()) else {
                self.edge_weights = EdgeWeightTable::Empty;
                return;
            };
            succ_offsets.push(offset);
        }

        if succ_targets.is_empty() {
            self.edge_weights = EdgeWeightTable::Empty;
            return;
        }

        // Returning calls can be hot. Seed backward propagation only from
        // explicit cold controls, then consider optional loop arms below.
        let is_cold = &mut self.is_cold;
        let in_loop = &mut self.in_loop;
        let pred_offsets = &mut self.pred_offsets;
        let pred_targets = &mut self.pred_targets;
        let mut pred_csr_built = false;

        // O(B + E) Kahn-style backward cold propagation: a non-entry block whose every
        // successor is cold becomes cold as soon as its remaining warm-successor count hits 0.
        if any_directly_cold {
            build_predecessor_csr_into(
                count,
                succ_offsets,
                succ_targets,
                pred_offsets,
                pred_targets,
            );
            pred_csr_built = true;
            propagate_cold_blocks_worklist(
                count,
                succ_offsets,
                pred_offsets,
                pred_targets,
                is_cold,
            );
        }

        // Loop back-edge & natural loop-body detection via DFS from entry (block 0).
        let state = &mut self.dfs_state;
        state.clear();
        state.resize(count, 0u8); // 0 = unvisited, 1 = on stack, 2 = done
        let back_edges = &mut self.back_edges;
        back_edges.clear();
        {
            let stack = &mut self.dfs_stack;
            stack.clear();
            stack.push((0, succ_offsets[0]));
            state[0] = 1;
            while let Some((src_block, edge_cursor)) = stack.pop() {
                let end_cursor = succ_offsets[src_block as usize + 1];
                if edge_cursor < end_cursor {
                    stack.push((src_block, edge_cursor + 1));
                    let destination_block = succ_targets[edge_cursor as usize];
                    match state[destination_block as usize] {
                        0 => {
                            state[destination_block as usize] = 1;
                            stack.push((
                                destination_block,
                                succ_offsets[destination_block as usize],
                            ));
                        }
                        1 => {
                            back_edges.push((src_block, destination_block));
                        }
                        2 => {}
                        _ => unreachable!("invalid depth-first traversal state"),
                    }
                } else {
                    state[src_block as usize] = 2;
                }
            }
        }

        // Blocks unreachable from entry must not compete for hot joins.
        for (cold, &visit) in is_cold.iter_mut().zip(state.iter()) {
            *cold |= visit == 0;
        }

        if !back_edges.is_empty() {
            // Reuse flat CSR predecessors if already built for cold propagation, or build lazily.
            if !pred_csr_built {
                build_predecessor_csr_into(
                    count,
                    succ_offsets,
                    succ_targets,
                    pred_offsets,
                    pred_targets,
                );
            }

            let loop_worklist = &mut self.loop_worklist;
            loop_worklist.clear();
            for &(tail, header) in back_edges.iter() {
                in_loop[header as usize] = true;
                if !in_loop[tail as usize] {
                    in_loop[tail as usize] = true;
                    loop_worklist.clear();
                    loop_worklist.push(tail);
                    while let Some(curr) = loop_worklist.pop() {
                        let start = pred_offsets[curr as usize] as usize;
                        let end = pred_offsets[curr as usize + 1] as usize;
                        for &pred_block in &pred_targets[start..end] {
                            if !in_loop[pred_block as usize] && pred_block != header {
                                in_loop[pred_block as usize] = true;
                                loop_worklist.push(pred_block);
                            }
                        }
                    }
                }
            }
            if profile.is_empty() {
                mark_loop_side_paths(
                    fragment,
                    succ_offsets,
                    succ_targets,
                    pred_offsets,
                    in_loop,
                    is_cold,
                );
            }
        }

        // Assign edge weights (empirical profile overrides static priors).
        // When no empirical profile is active, `EdgeWeightTable::Static` resolves
        // every edge in O(1) directly from `is_cold` and `in_loop` without
        // allocating or sorting a per-edge vector.
        if profile.is_empty() {
            self.edge_weights = EdgeWeightTable::Static;
        } else {
            let mut edge_weights = match std::mem::take(&mut self.edge_weights) {
                EdgeWeightTable::Empirical(mut existing) => {
                    existing.clear();
                    existing
                }
                EdgeWeightTable::Empty | EdgeWeightTable::Static => {
                    Vec::with_capacity(succ_targets.len())
                }
            };
            let mut empirical_in_state = vec![EMPIRICAL_UNPROFILED; count];
            for source in 0..count {
                let source_id = fragment.blocks[source].block;
                let source_in_loop = in_loop[source];
                let start = succ_offsets[source] as usize;
                let end = succ_offsets[source + 1] as usize;
                for &destination in &succ_targets[start..end] {
                    let destination_index = destination as usize;
                    let destination_id = fragment.blocks[destination_index].block;
                    let weight = if let Some(emp) =
                        profile.edge_count(fragment.machine, source_id, destination_id)
                    {
                        if emp > 0 {
                            empirical_in_state[destination_index] = EMPIRICAL_NONZERO;
                        } else if empirical_in_state[destination_index] == EMPIRICAL_UNPROFILED {
                            empirical_in_state[destination_index] = EMPIRICAL_ZERO;
                        }
                        emp
                    } else if is_cold[destination_index] {
                        WEIGHT_COLD
                    } else if source_in_loop && in_loop[destination_index] {
                        WEIGHT_HOT
                    } else {
                        WEIGHT_WARM
                    };
                    edge_weights.push(((source as u32, destination), weight));
                }
            }

            // Empirical profile overrides static coldness when edge counts cover a branch.
            for blk in 1..count {
                match empirical_in_state[blk] {
                    EMPIRICAL_NONZERO => is_cold[blk] = false,
                    // Explicitly zero empirical count on a profiled block marks it cold.
                    EMPIRICAL_ZERO => is_cold[blk] = true,
                    EMPIRICAL_UNPROFILED => {}
                    _ => unreachable!("invalid empirical count state"),
                }
            }
            finalize_sorted_last_wins(&mut edge_weights);
            self.edge_weights = EdgeWeightTable::Empirical(edge_weights);
        }
    }
}

// A loop arm is optional when its sibling jumps directly to the join.
// For two nonempty arms, prefer the one without calls. Only follow private,
// straight-line blocks, so each block is scanned by at most one fork and
// shared code (including the latch) never becomes part of a cold arm.
fn mark_loop_side_paths(
    fragment: &FunctionFragment,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    pred_offsets: &[u32],
    in_loop: &[bool],
    is_cold: &mut [bool],
) {
    let successors = |block: usize| {
        &succ_targets[succ_offsets[block] as usize..succ_offsets[block + 1] as usize]
    };
    let trace = |mut block: usize| {
        let mut calls = false;
        let mut movable = false;
        while block != 0 && pred_offsets[block + 1] - pred_offsets[block] == 1 {
            let [next] = successors(block) else {
                return None;
            };
            let rows = &fragment.blocks[block].instructions;
            calls |= rows.iter().any(|row| {
                matches!(
                    row.control,
                    FunctionFragmentControlProvenance::InternalCall { .. }
                        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                )
            });
            // The last edge must be an explicit jump (possibly elided).
            // An implicit fallthrough cannot be detached from the join.
            movable = matches!(
                rows.last().and_then(|row| row.branch.as_deref()),
                Some(ResolvedBranchEvidence::Jump(_))
            );
            block = *next as usize;
        }
        Some((block, calls, movable))
    };
    for (source, &inside) in in_loop.iter().enumerate() {
        if !inside || is_cold[source] {
            continue;
        }
        let &[taken, fall] = successors(source) else {
            continue;
        };
        let (taken, fall) = (taken as usize, fall as usize);
        if is_cold[taken] || is_cold[fall] || !in_loop[taken] || !in_loop[fall] {
            continue;
        }
        let (Some((join, taken_calls, taken_movable)), Some((other, fall_calls, fall_movable))) =
            (trace(taken), trace(fall))
        else {
            continue;
        };
        if join != other || !in_loop[join] || join == source || is_cold[join] {
            continue;
        }
        let mut block = if taken_movable && (fall == join || (taken_calls && !fall_calls)) {
            taken
        } else if fall_movable && (taken == join || (fall_calls && !taken_calls)) {
            fall
        } else {
            continue;
        };
        while block != join {
            is_cold[block] = true;
            block = successors(block)[0] as usize;
        }
    }
}

#[cfg(test)]
fn build_predecessor_csr(
    count: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    let mut pred_offsets = Vec::new();
    let mut pred_targets = Vec::new();
    build_predecessor_csr_into(
        count,
        succ_offsets,
        succ_targets,
        &mut pred_offsets,
        &mut pred_targets,
    );
    (pred_offsets, pred_targets)
}

fn build_predecessor_csr_into(
    count: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    pred_offsets: &mut Vec<u32>,
    pred_targets: &mut Vec<u32>,
) {
    pred_offsets.clear();
    pred_offsets.resize(count + 1, 0u32);
    for &dst_block in succ_targets {
        pred_offsets[dst_block as usize] += 1;
    }
    let mut total = 0u32;
    for offset in &mut pred_offsets[..count] {
        total += *offset;
        *offset = total;
    }
    pred_offsets[count] = total;
    pred_targets.clear();
    pred_targets.resize(succ_targets.len(), 0u32);
    // Reverse in-place scatter restores `pred_offsets[0..=count]` to exact CSR
    // row starts while preserving ascending source order with zero cursor allocation.
    for source_block in (0..count).rev() {
        let start = succ_offsets[source_block] as usize;
        let end = succ_offsets[source_block + 1] as usize;
        for &dst_block in succ_targets[start..end].iter().rev() {
            let slot = pred_offsets[dst_block as usize] - 1;
            pred_offsets[dst_block as usize] = slot;
            pred_targets[slot as usize] = source_block as u32;
        }
    }
}

fn propagate_cold_blocks_worklist(
    count: usize,
    succ_offsets: &[u32],
    pred_offsets: &[u32],
    pred_targets: &[u32],
    is_cold: &mut [bool],
) {
    let mut remaining_warm_succs = vec![0u32; count];
    let mut worklist: Vec<u32> = Vec::new();
    for block in 0..count {
        remaining_warm_succs[block] = succ_offsets[block + 1] - succ_offsets[block];
        if is_cold[block] {
            worklist.push(block as u32);
        }
    }
    while let Some(cold_blk) = worklist.pop() {
        let start = pred_offsets[cold_blk as usize] as usize;
        let end = pred_offsets[cold_blk as usize + 1] as usize;
        for &pred_blk in &pred_targets[start..end] {
            let pred_index = pred_blk as usize;
            if remaining_warm_succs[pred_index] > 0 {
                remaining_warm_succs[pred_index] -= 1;
                if pred_index > 0 && !is_cold[pred_index] && remaining_warm_succs[pred_index] == 0 {
                    is_cold[pred_index] = true;
                    worklist.push(pred_blk);
                }
            }
        }
    }
}

fn is_cold_control(control: &FunctionFragmentControlProvenance) -> bool {
    matches!(
        control,
        FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                owner: CallSiteOwner::InvokeNoNormal(_) | CallSiteOwner::CleanupAction { .. },
                ..
            }
    )
}

pub(super) fn is_exiting_control(control: &FunctionFragmentControlProvenance) -> bool {
    matches!(
        control,
        FunctionFragmentControlProvenance::Return { .. }
            | FunctionFragmentControlProvenance::TailCall { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                owner: CallSiteOwner::InvokeNoNormal(_),
                ..
            }
    )
}

#[cfg(test)]
mod cold_worklist_tests {
    use super::{build_predecessor_csr, propagate_cold_blocks_worklist};

    #[test]
    fn cold_worklist_propagates_through_chains_and_diamonds_preserving_entry() {
        // B0 (entry) -> {B1, B2}
        // B1 (warm diamond into cold): -> {B3, B4}
        // B2 (mixed): -> {B4, B5(warm exit)}
        // B3 -> B4
        // B4 (directly cold trap)
        // B5 (warm return)
        let succ_offsets: [u32; 7] = [0, 2, 4, 6, 7, 7, 7];
        let succ_targets: [u32; 7] = [1, 2, 3, 4, 4, 5, 4];
        let (pred_offsets, pred_targets) = build_predecessor_csr(6, &succ_offsets, &succ_targets);
        let mut is_cold = [false, false, false, false, true, false];
        propagate_cold_blocks_worklist(
            6,
            &succ_offsets,
            &pred_offsets,
            &pred_targets,
            &mut is_cold,
        );
        assert_eq!(is_cold, [false, true, false, true, true, false]);

        // Even if every successor of entry B0 becomes cold, B0 itself must stay warm.
        let succ_offsets_entry: [u32; 4] = [0, 1, 2, 2];
        let succ_targets_entry: [u32; 2] = [1, 2];
        let (p_off, p_tgt) = build_predecessor_csr(3, &succ_offsets_entry, &succ_targets_entry);
        let mut entry_cold = [false, false, true];
        propagate_cold_blocks_worklist(3, &succ_offsets_entry, &p_off, &p_tgt, &mut entry_cold);
        assert_eq!(entry_cold, [false, true, true]);
    }

    #[test]
    fn inplace_predecessor_csr_preserves_ascending_order_and_profile_parser_checks_arity() {
        // B0 -> {B2, B3}, B1 -> {B2}, B2 -> {B3, B1}, B3 -> {}
        let succ_offsets: [u32; 5] = [0, 2, 3, 5, 5];
        let succ_targets: [u32; 5] = [2, 3, 2, 3, 1];
        let (pred_offsets, pred_targets) = build_predecessor_csr(4, &succ_offsets, &succ_targets);
        assert_eq!(pred_offsets, vec![0, 0, 1, 3, 5]);
        assert_eq!(
            &pred_targets[pred_offsets[0] as usize..pred_offsets[1] as usize],
            &[]
        );
        assert_eq!(
            &pred_targets[pred_offsets[1] as usize..pred_offsets[2] as usize],
            &[2]
        );
        assert_eq!(
            &pred_targets[pred_offsets[2] as usize..pred_offsets[3] as usize],
            &[0, 1]
        );
        assert_eq!(
            &pred_targets[pred_offsets[3] as usize..pred_offsets[4] as usize],
            &[0, 2]
        );

        use super::PgoProfileExt;
        let parsed = super::PgoProfile::parse("10 0, 2 500\n10 2 3 250\n").unwrap();
        assert_eq!(
            parsed.edge_count(
                semantic_vocabulary::MachineId::new(10).unwrap(),
                selected_instructions::SelectedBlockId(0),
                selected_instructions::SelectedBlockId(2),
            ),
            Some(500)
        );
        assert!(super::PgoProfile::parse("10 0 2\n").is_err());
        assert!(super::PgoProfile::parse("10 0 2 500 999\n").is_err());
    }
}
