// Dominator tree construction (Euler-tour O(1) dominance) and loop register pressure liveness.

use super::*;

#[inline]
fn bit_set(bits: &mut [u64], idx: usize) {
    bits[idx / 64] |= 1u64 << (idx % 64);
}

#[inline]
fn bit_clear(bits: &mut [u64], idx: usize) {
    bits[idx / 64] &= !(1u64 << (idx % 64));
}

#[inline]
fn bit_test(bits: &[u64], idx: usize) -> bool {
    (bits[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bit_count(bits: &[u64]) -> usize {
    bits.iter().map(|w| w.count_ones() as usize).sum()
}

pub(super) fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    block_index_by_id: &StampMap<usize>,
    target: SelectedBlockId,
) -> Option<usize> {
    if !blocks_sorted {
        return block_index_by_id.get(target.0).copied();
    }
    let direct = target.0 as usize;
    if blocks.get(direct).is_some_and(|block| block.id == target) {
        return Some(direct);
    }
    let mut low = 0usize;
    let mut high = blocks.len();
    while low < high {
        let mid = low + (high - low) / 2;
        match blocks[mid].id.cmp(&target) {
            std::cmp::Ordering::Less => low = mid + 1,
            std::cmp::Ordering::Greater => high = mid,
            std::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

#[derive(Default)]
pub(super) struct PressureScratch {
    exit_seen: ScratchArena<bool>,
    active_blocks: ScratchArena<usize>,
    worklist: ScratchArena<usize>,
    block_to_local: ScratchArena<usize>,
    block_params: ScratchArena<u64>,
    use_sets: ScratchArena<u64>,
    def_sets: ScratchArena<u64>,
    edge_out_uses: ScratchArena<u64>,
    live_in: ScratchArena<u64>,
    live_out: ScratchArena<u64>,
    live: ScratchArena<u64>,
    live_snapshots: ScratchArena<u64>,
    hoisted_mask: ScratchArena<u64>,
    snapshot_words: usize,
    current_peak: usize,

    local_vreg_ord: StampMap<usize>,
    solver: PressureWorklist,
}

pub(super) struct LoopPressureInputs<'a> {
    pub(super) in_loop: &'a [bool],
    pub(super) ordered: &'a [usize],
    pub(super) succs: &'a FlatBlockGraph<'a>,
    pub(super) blocks_sorted: bool,
    pub(super) block_index_by_id: &'a StampMap<usize>,
    pub(super) class_vreg_ordinal: &'a StampMap<usize>,
    pub(super) num_class_vregs: usize,
    pub(super) block_params_csr: Option<(&'a [usize], &'a [VirtualRegisterId])>,
}

impl PressureScratch {
    /// Computes the exact peak number of simultaneously live `class_vregs` virtual
    /// registers across all instructions in `ordered` using flat dense bitsets.
    /// Backward liveness is solved over `ordered` together with all blocks
    /// reachable from loop exits so each exit edge carries only the registers
    /// actually live along that exit path (never unioning disjoint exits).
    pub(super) fn compute_loop_peak_class_live(
        &mut self,
        function: &SelectedFunction,
        inputs: LoopPressureInputs<'_>,
    ) -> usize {
        self.compute_loop_peak_class_live_inner(function, inputs, false)
    }

    /// Computes loop peak liveness and retains compact per-instruction live bitset
    /// snapshots so subsequent `peak_with_hoisted_vreg` queries compute the exact
    /// incremental peak without double-counting registers already live at peak.
    pub(super) fn prepare_loop_class_pressure_tracker(
        &mut self,
        function: &SelectedFunction,
        inputs: LoopPressureInputs<'_>,
    ) -> usize {
        self.compute_loop_peak_class_live_inner(function, inputs, true)
    }

    #[inline]
    pub(super) fn current_peak(&self) -> usize {
        self.current_peak
    }

    /// Exact new loop peak register pressure if `candidate` is hoisted to the
    /// preheader (and thus live across every instruction in the loop).
    pub(super) fn peak_with_hoisted_vreg(&self, candidate: VirtualRegisterId) -> usize {
        if self.snapshot_words == 0 {
            return 0;
        }
        let Some(&ordinal) = self.local_vreg_ord.get(candidate.0) else {
            return self.current_peak.saturating_add(1);
        };
        let hoisted = self.hoisted_mask.as_slice();
        if bit_test(hoisted, ordinal) {
            return self.current_peak;
        }
        let words = self.snapshot_words;
        let candidate_word = ordinal / 64;
        let candidate_bit = 1u64 << (ordinal % 64);
        let mut max_peak = 0usize;
        for snapshot in self.live_snapshots.as_slice().chunks_exact(words) {
            let mut count = 0usize;
            for word_index in 0..words {
                let mut combined = snapshot[word_index] | hoisted[word_index];
                if word_index == candidate_word {
                    combined |= candidate_bit;
                }
                count += combined.count_ones() as usize;
            }
            if count > max_peak {
                max_peak = count;
            }
        }
        max_peak
    }

    /// Records `candidate` as hoisted to the preheader and updates `current_peak`.
    pub(super) fn commit_hoisted_vreg(&mut self, candidate: VirtualRegisterId) {
        if self.snapshot_words == 0 {
            return;
        }
        let new_peak = self.peak_with_hoisted_vreg(candidate);
        if let Some(&ordinal) = self.local_vreg_ord.get(candidate.0) {
            let hoisted = self.hoisted_mask.retained();
            bit_set(hoisted, ordinal);
        }
        self.current_peak = new_peak;
    }

    fn compute_loop_peak_class_live_inner(
        &mut self,
        function: &SelectedFunction,
        inputs: LoopPressureInputs<'_>,
        record_snapshots: bool,
    ) -> usize {
        let scratch = self;
        if record_snapshots {
            scratch.snapshot_words = 0;
            scratch.current_peak = 0;
            scratch.live_snapshots.reset();
            scratch.hoisted_mask.reset();
        }
        let LoopPressureInputs {
            in_loop,
            ordered,
            succs,
            blocks_sorted,
            block_index_by_id,
            class_vreg_ordinal,
            num_class_vregs,
            block_params_csr,
        } = inputs;
        if num_class_vregs == 0 || ordered.is_empty() {
            return 0;
        }

        let num_blocks = function.blocks.len();

        // Collect every outside-loop block reachable from loop exits, then solve
        // backward liveness over `active_blocks = ordered ++ exit_reachable`.
        let exit_seen = scratch.exit_seen.filled(num_blocks, false);
        let active_blocks = scratch.active_blocks.reset();
        active_blocks.reserve(ordered.len());
        active_blocks.extend_from_slice(ordered);
        let worklist = scratch.worklist.reset();
        for &b in ordered {
            for &s in succs.neighbors(b) {
                if !in_loop[s] && !exit_seen[s] {
                    exit_seen[s] = true;
                    active_blocks.push(s);
                    worklist.push(s);
                }
            }
        }
        while let Some(u) = worklist.pop() {
            for &v in succs.neighbors(u) {
                if !in_loop[v] && !exit_seen[v] {
                    exit_seen[v] = true;
                    active_blocks.push(v);
                    worklist.push(v);
                }
            }
        }

        let active_count = active_blocks.len();
        let block_to_local = scratch.block_to_local.filled(num_blocks, usize::MAX);
        for (loc, &b) in active_blocks.iter().enumerate() {
            block_to_local[b] = loc;
        }

        // Assign compact local ordinals only to class vregs actually referenced in
        // `active_blocks` (instructions, terminators, or outgoing edge args). Any
        // vreg absent from `active_blocks` cannot be live or defined in `ordered`.
        let local_vreg_ord = &mut scratch.local_vreg_ord;
        local_vreg_ord.clear();
        let mut num_local_vregs = 0usize;
        let mut intern_local = |vreg: VirtualRegisterId| {
            if class_vreg_ordinal.contains_key(vreg.0) && !local_vreg_ord.contains_key(vreg.0) {
                local_vreg_ord.insert(vreg.0, num_local_vregs);
                num_local_vregs += 1;
            }
        };
        for &b in active_blocks.iter() {
            let block = &function.blocks[b];
            for instruction in &block.instructions {
                for op in &instruction.operands {
                    intern_local(op.virtual_register);
                }
            }
            for op in &terminator_instruction(&block.terminator).operands {
                intern_local(op.virtual_register);
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        intern_local(reg);
                    }
                });
            }
        }

        if num_local_vregs == 0 {
            return 0;
        }

        let words = num_local_vregs.div_ceil(64);
        let table_words = active_count * words;
        let block_params = scratch.block_params.filled(table_words, 0u64);
        if let Some((offsets, params)) = block_params_csr {
            for (loc, &b) in active_blocks.iter().enumerate() {
                let start = offsets[b];
                let end = offsets[b + 1];
                for &param_vreg in &params[start..end] {
                    if let Some(&ord) = local_vreg_ord.get(param_vreg.0) {
                        bit_set(&mut block_params[loc * words..(loc + 1) * words], ord);
                    }
                }
            }
        } else {
            for virtual_register in &function.virtual_registers {
                if let Some(&ord) = local_vreg_ord.get(virtual_register.id.0)
                    && let VirtualRegisterOrigin::BlockParameter { block, .. } =
                        virtual_register.origin
                    && let Some(b_idx) =
                        lookup_block_pos(&function.blocks, blocks_sorted, block_index_by_id, block)
                    && block_to_local[b_idx] != usize::MAX
                {
                    let loc = block_to_local[b_idx];
                    bit_set(&mut block_params[loc * words..(loc + 1) * words], ord);
                }
            }
        }

        let use_sets = scratch.use_sets.filled(table_words, 0u64);
        let def_sets = scratch.def_sets.filled(table_words, 0u64);
        let edge_out_uses = scratch.edge_out_uses.filled(table_words, 0u64);

        for (loc, &b) in active_blocks.iter().enumerate() {
            let block = &function.blocks[b];
            let range = loc * words..(loc + 1) * words;
            def_sets[range.clone()].copy_from_slice(&block_params[range.clone()]);
            let def_row = &mut def_sets[range.clone()];
            let use_row = &mut use_sets[range.clone()];
            let edge_row = &mut edge_out_uses[range];
            for instruction in &block.instructions {
                for op in &instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                        && !bit_test(def_row, ord)
                    {
                        bit_set(use_row, ord);
                    }
                }
                for op in &instruction.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    {
                        bit_set(def_row, ord);
                    }
                }
            }
            for op in &terminator_instruction(&block.terminator).operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    && !bit_test(def_row, ord)
                {
                    bit_set(use_row, ord);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) && let Some(&ord) = local_vreg_ord.get(reg.0)
                    {
                        bit_set(edge_row, ord);
                        if !bit_test(def_row, ord) {
                            bit_set(use_row, ord);
                        }
                    }
                });
            }
        }

        let live_in = scratch.live_in.filled(table_words, 0u64);
        let live_out = scratch.live_out.filled(table_words, 0u64);
        solve_loop_pressure_liveness_worklist(
            active_count,
            words,
            LocalBlockGraph {
                ordered: active_blocks,
                block_to_local,
                succs,
            },
            LivenessBitsets {
                block_params,
                edge_out_uses,
                use_sets,
                def_sets,
            },
            live_in,
            live_out,
            &mut scratch.solver,
        );

        let mut peak = 0usize;
        let live = scratch.live.filled(words, 0u64);
        let live_snapshots = scratch.live_snapshots.reset();
        let push_snapshot = |snapshots: &mut Vec<u64>, current_live: &[u64]| {
            if !snapshots.ends_with(current_live) {
                snapshots.extend_from_slice(current_live);
            }
        };
        for (loc, &b) in ordered.iter().enumerate() {
            let block = &function.blocks[b];
            live.copy_from_slice(&live_out[loc * words..(loc + 1) * words]);
            for op in &terminator_instruction(&block.terminator).operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                {
                    bit_set(live, ord);
                }
            }
            peak = peak.max(bit_count(live));
            if record_snapshots {
                push_snapshot(live_snapshots, live);
            }
            for instruction in block.instructions.iter().rev() {
                for op in &instruction.operands {
                    if matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    {
                        bit_set(live, ord);
                    }
                }
                peak = peak.max(bit_count(live));
                if record_snapshots {
                    push_snapshot(live_snapshots, live);
                }
                for op in &instruction.operands {
                    if matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    {
                        bit_clear(live, ord);
                    }
                }
                for op in &instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    {
                        bit_set(live, ord);
                    }
                }
                peak = peak.max(bit_count(live));
                if record_snapshots {
                    push_snapshot(live_snapshots, live);
                }
            }
        }
        if record_snapshots {
            scratch.hoisted_mask.filled(words, 0u64);
            scratch.snapshot_words = words;
            scratch.current_peak = peak;
        }
        peak
    }
}

/// O(B)-space Euler-tour dominator tree storing `(dom_tin, dom_tout)` intervals
/// for every reachable block (`None` for unreachable blocks).
pub(super) struct Dominators {
    intervals: StampMap<(u32, u32)>,
}

impl Dominators {
    #[inline]
    pub(super) fn is_reachable(&self, block: usize) -> bool {
        u32::try_from(block)
            .ok()
            .is_some_and(|block_id| self.intervals.contains_key(block_id))
    }

    #[inline]
    pub(super) fn dominates(&self, a: usize, b: usize) -> bool {
        let (Ok(a_id), Ok(b_id)) = (u32::try_from(a), u32::try_from(b)) else {
            return false;
        };
        let (Some(&(a_in, a_out)), Some(&(b_in, b_out))) =
            (self.intervals.get(a_id), self.intervals.get(b_id))
        else {
            return false;
        };
        a_in <= b_in && b_out <= a_out
    }
}

/// Borrowed flat CSR adjacency view for CFG blocks.
#[derive(Clone, Copy)]
pub(super) struct FlatBlockGraph<'a> {
    pub(super) offsets: &'a [usize],
    pub(super) targets: &'a [usize],
}

impl<'a> FlatBlockGraph<'a> {
    #[inline]
    pub(super) fn neighbors(&self, block: usize) -> &'a [usize] {
        let start = self.offsets[block];
        let end = self.offsets[block + 1];
        &self.targets[start..end]
    }
}

#[derive(Default)]
pub(super) struct DominatorScratch {
    visited: ScratchArena<bool>,
    stack: ScratchArena<(usize, bool)>,
    idom: ScratchArena<usize>,
    child_counts: ScratchArena<u32>,
    child_offsets: ScratchArena<u32>,
    child_targets: ScratchArena<usize>,
    dom_tin: ScratchArena<u32>,
    euler_stack: ScratchArena<(usize, usize)>,
}

pub(super) fn compute_dominators_if_cyclic(
    num_blocks: usize,
    entry_index: usize,
    predecessors: &FlatBlockGraph<'_>,
    successors: &FlatBlockGraph<'_>,
) -> Option<Dominators> {
    let mut scratch = DominatorScratch::default();
    let mut rpo = Vec::new();
    let mut rpo_pos = Vec::new();
    if !has_backedge_rpo(
        num_blocks,
        entry_index,
        successors,
        &mut rpo,
        &mut rpo_pos,
        &mut scratch,
    ) {
        return None;
    }
    compute_dominators_from_rpo(
        num_blocks,
        entry_index,
        predecessors,
        &rpo,
        &rpo_pos,
        &mut scratch,
    )
}

/// Computes DFS reverse postorder into `rpo` and `rpo_pos`, returning `true` iff
/// the reachable CFG contains a backedge `u -> v` with `rpo_pos[v] <= rpo_pos[u]`.
pub(super) fn has_backedge_rpo(
    num_blocks: usize,
    entry_index: usize,
    successors: &FlatBlockGraph<'_>,
    rpo: &mut Vec<usize>,
    rpo_pos: &mut Vec<usize>,
    scratch: &mut DominatorScratch,
) -> bool {
    if num_blocks == 0 || entry_index >= num_blocks {
        rpo.clear();
        rpo_pos.clear();
        return false;
    }
    let visited = scratch.visited.filled(num_blocks, false);
    rpo.clear();
    let stack = scratch.stack.reset();
    stack.reserve(num_blocks.min(64));
    stack.push((entry_index, false));
    while let Some((u, expanded)) = stack.pop() {
        if expanded {
            rpo.push(u);
            continue;
        }
        if visited[u] {
            continue;
        }
        visited[u] = true;
        stack.push((u, true));
        for &v in successors.neighbors(u) {
            if !visited[v] {
                stack.push((v, false));
            }
        }
    }
    rpo.reverse();

    rpo_pos.clear();
    rpo_pos.resize(num_blocks, usize::MAX);
    for (pos, &block) in rpo.iter().enumerate() {
        rpo_pos[block] = pos;
    }
    rpo.iter().any(|&u| {
        let u_pos = rpo_pos[u];
        successors
            .neighbors(u)
            .iter()
            .any(|&v| visited[v] && rpo_pos[v] <= u_pos)
    })
}

pub(super) fn compute_dominators_from_rpo(
    num_blocks: usize,
    entry_index: usize,
    predecessors: &FlatBlockGraph<'_>,
    rpo: &[usize],
    rpo_pos: &[usize],
    scratch: &mut DominatorScratch,
) -> Option<Dominators> {
    if rpo.len() <= 1 {
        let mut intervals = StampMap::with_capacity(num_blocks);
        intervals.prepare_len(num_blocks);
        intervals.insert(entry_index as u32, (1, 1));
        return Some(Dominators { intervals });
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let idom = scratch.idom.filled(num_blocks, usize::MAX);
    idom[entry_index] = entry_index;
    let intersect = |mut a: usize, mut b: usize, idom: &[usize]| -> usize {
        while a != b {
            while rpo_pos[a] > rpo_pos[b] {
                a = idom[a];
            }
            while rpo_pos[b] > rpo_pos[a] {
                b = idom[b];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let mut new_idom = usize::MAX;
            for &p in predecessors.neighbors(b) {
                if idom[p] != usize::MAX {
                    new_idom = if new_idom == usize::MAX {
                        p
                    } else {
                        intersect(p, new_idom, idom)
                    };
                }
            }
            if new_idom != usize::MAX && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    // Flat CSR dominator-tree children + iterative Euler tour for O(1) dominance queries.
    let child_counts = scratch.child_counts.filled(num_blocks, 0u32);
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_index && dom != usize::MAX {
            child_counts[dom] += 1;
        }
    }
    let child_offsets = scratch.child_offsets.filled(num_blocks + 1, 0u32);
    for block_index in 0..num_blocks {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..num_blocks]);
    let child_targets = scratch
        .child_targets
        .filled(child_offsets[num_blocks] as usize, 0usize);
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_index && dom != usize::MAX {
            let write_pos = child_counts[dom] as usize;
            child_targets[write_pos] = block_index;
            child_counts[dom] += 1;
        }
    }

    let dom_tin = scratch.dom_tin.filled(num_blocks, 0u32);
    let mut intervals = StampMap::with_capacity(num_blocks);
    intervals.prepare_len(num_blocks);
    let mut timer = 0u32;
    let euler_stack = scratch.euler_stack.reset();
    euler_stack.reserve(num_blocks.min(64));
    euler_stack.push((entry_index, 0));
    while let Some((node, next_child)) = euler_stack.pop() {
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = child_offsets[node] as usize;
        let child_end = child_offsets[node + 1] as usize;
        if child_start + next_child < child_end {
            euler_stack.push((node, next_child + 1));
            euler_stack.push((child_targets[child_start + next_child], 0));
        } else {
            intervals.insert(node as u32, (dom_tin[node], timer));
        }
    }
    Some(Dominators { intervals })
}

#[inline]
pub(super) fn dominates(doms: &Dominators, a: usize, b: usize) -> bool {
    doms.dominates(a, b)
}

#[derive(Clone, Copy)]
pub(super) struct LocalBlockGraph<'a> {
    pub(super) ordered: &'a [usize],
    pub(super) block_to_local: &'a [usize],
    pub(super) succs: &'a FlatBlockGraph<'a>,
}

#[derive(Clone, Copy)]
pub(super) struct LivenessBitsets<'a> {
    pub(super) block_params: &'a [u64],
    pub(super) edge_out_uses: &'a [u64],
    pub(super) use_sets: &'a [u64],
    pub(super) def_sets: &'a [u64],
}

#[derive(Default)]
pub(super) struct PressureWorklist {
    local_succ_offsets: ScratchArena<usize>,
    local_succ_targets: ScratchArena<usize>,
    local_pred_counts: ScratchArena<usize>,
    local_pred_offsets: ScratchArena<usize>,
    local_pred_targets: ScratchArena<usize>,
    scratch_out: ScratchArena<u64>,
    worklist: ScratchArena<usize>,
    in_worklist: ScratchArena<bool>,
}

pub(super) fn solve_loop_pressure_liveness_worklist(
    local_count: usize,
    words_per_block: usize,
    graph: LocalBlockGraph<'_>,
    sets: LivenessBitsets<'_>,
    live_in: &mut [u64],
    live_out: &mut [u64],
    scratch: &mut PressureWorklist,
) {
    let LocalBlockGraph {
        ordered,
        block_to_local,
        succs,
    } = graph;
    let LivenessBitsets {
        block_params,
        edge_out_uses,
        use_sets,
        def_sets,
    } = sets;
    if local_count == 0 || words_per_block == 0 {
        return;
    }
    let local_succ_offsets = scratch.local_succ_offsets.reset();
    local_succ_offsets.reserve(local_count + 1);
    let local_succ_targets = scratch.local_succ_targets.reset();
    let local_pred_counts = scratch.local_pred_counts.filled(local_count, 0usize);
    for &block_index in ordered {
        local_succ_offsets.push(local_succ_targets.len());
        for &succ_block in succs.neighbors(block_index) {
            let succ_local = block_to_local[succ_block];
            if succ_local != usize::MAX {
                local_succ_targets.push(succ_local);
                local_pred_counts[succ_local] += 1;
            }
        }
    }
    local_succ_offsets.push(local_succ_targets.len());

    let local_pred_offsets = scratch.local_pred_offsets.reset();
    local_pred_offsets.reserve(local_count + 1);
    let mut running_offset = 0usize;
    for &count in local_pred_counts.iter() {
        local_pred_offsets.push(running_offset);
        running_offset += count;
    }
    local_pred_offsets.push(running_offset);
    let local_pred_targets = scratch.local_pred_targets.filled(running_offset, 0usize);
    let write_cursors = local_pred_counts;
    write_cursors.copy_from_slice(&local_pred_offsets[..local_count]);
    for local_block in 0..local_count {
        for &succ_local in &local_succ_targets
            [local_succ_offsets[local_block]..local_succ_offsets[local_block + 1]]
        {
            let cursor = write_cursors[succ_local];
            local_pred_targets[cursor] = local_block;
            write_cursors[succ_local] = cursor + 1;
        }
    }

    let scratch_out = scratch.scratch_out.filled(words_per_block, 0u64);
    // Seed 0..local_count so LIFO pops visit reverse order first.
    let worklist = scratch.worklist.reset();
    worklist.extend(0..local_count);
    let in_worklist = scratch.in_worklist.filled(local_count, true);
    while let Some(local_block) = worklist.pop() {
        in_worklist[local_block] = false;
        scratch_out.fill(0);
        for &succ_local in &local_succ_targets
            [local_succ_offsets[local_block]..local_succ_offsets[local_block + 1]]
        {
            let succ_base = succ_local * words_per_block;
            for word_index in 0..words_per_block {
                scratch_out[word_index] |=
                    live_in[succ_base + word_index] & !block_params[succ_base + word_index];
            }
        }
        let local_base = local_block * words_per_block;
        for word_index in 0..words_per_block {
            scratch_out[word_index] |= edge_out_uses[local_base + word_index];
        }
        live_out[local_base..local_base + words_per_block].copy_from_slice(scratch_out);

        let mut live_in_changed = false;
        for word_index in 0..words_per_block {
            let next_in = use_sets[local_base + word_index]
                | (scratch_out[word_index] & !def_sets[local_base + word_index]);
            if next_in != live_in[local_base + word_index] {
                live_in[local_base + word_index] = next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &pred_local in &local_pred_targets
                [local_pred_offsets[local_block]..local_pred_offsets[local_block + 1]]
            {
                if !in_worklist[pred_local] {
                    in_worklist[pred_local] = true;
                    worklist.push(pred_local);
                }
            }
        }
    }
}
