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
    exit_seen: Vec<bool>,
    active_blocks: Vec<usize>,
    worklist: Vec<usize>,
    block_to_local: Vec<usize>,
    local_vreg_ord: StampMap<usize>,
    block_params: Vec<u64>,
    use_sets: Vec<u64>,
    def_sets: Vec<u64>,
    edge_out_uses: Vec<u64>,
    live_in: Vec<u64>,
    live_out: Vec<u64>,
    live: Vec<u64>,
    local_succ_offsets: Vec<usize>,
    local_succ_targets: Vec<usize>,
    local_pred_counts: Vec<usize>,
    local_pred_offsets: Vec<usize>,
    local_pred_targets: Vec<usize>,
    write_cursors: Vec<usize>,
    scratch_out: Vec<u64>,
    liveness_worklist: Vec<usize>,
    in_worklist: Vec<bool>,
}

/// Computes the exact peak number of simultaneously live `class_vregs` virtual
/// registers across all instructions in `ordered` using flat dense bitsets.
/// Backward liveness is solved over `ordered` together with all blocks
/// reachable from loop exits so each exit edge carries only the registers
/// actually live along that exit path (never unioning disjoint exits).
#[allow(clippy::too_many_arguments)]
pub(super) fn compute_loop_peak_class_live_with_scratch(
    function: &SelectedFunction,
    _header: usize,
    in_loop: &[bool],
    ordered: &[usize],
    _doms: &Dominators,
    succs: &FlatBlockGraph,
    blocks_sorted: bool,
    block_index_by_id: &StampMap<usize>,
    class_vreg_ordinal: &StampMap<usize>,
    num_class_vregs: usize,
    // Optional CSR of `BlockParameter` vregs per block index (avoids scanning all
    // function virtual registers for every loop).
    block_params_csr: Option<(&[usize], &[VirtualRegisterId])>,
    scratch: &mut PressureScratch,
) -> usize {
    if num_class_vregs == 0 || ordered.is_empty() {
        return 0;
    }

    let num_blocks = function.blocks.len();

    // Collect every outside-loop block reachable from loop exits, then solve
    // backward liveness over `active_blocks = ordered ++ exit_reachable`.
    if scratch.exit_seen.len() < num_blocks {
        scratch.exit_seen.resize(num_blocks, false);
    }
    if scratch.block_to_local.len() < num_blocks {
        scratch.block_to_local.resize(num_blocks, usize::MAX);
    }
    let exit_seen = &mut scratch.exit_seen;
    let active_blocks = &mut scratch.active_blocks;
    active_blocks.clear();
    active_blocks.extend_from_slice(ordered);
    let worklist = &mut scratch.worklist;
    worklist.clear();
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
    let block_to_local = &mut scratch.block_to_local;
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
        for inst in &block.instructions {
            for op in &inst.operands {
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
        for &b in active_blocks.iter() {
            exit_seen[b] = false;
            block_to_local[b] = usize::MAX;
        }
        return 0;
    }

    let words = num_local_vregs.div_ceil(64);
    let table_words = active_count * words;
    let block_params = &mut scratch.block_params;
    block_params.clear();
    block_params.resize(table_words, 0u64);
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
        for r in &function.virtual_registers {
            if let Some(&ord) = local_vreg_ord.get(r.id.0)
                && let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
                && let Some(b_idx) =
                    lookup_block_pos(&function.blocks, blocks_sorted, block_index_by_id, block)
                && block_to_local[b_idx] != usize::MAX
            {
                let loc = block_to_local[b_idx];
                bit_set(&mut block_params[loc * words..(loc + 1) * words], ord);
            }
        }
    }

    let use_sets = &mut scratch.use_sets;
    let def_sets = &mut scratch.def_sets;
    let edge_out_uses = &mut scratch.edge_out_uses;
    use_sets.clear();
    use_sets.resize(table_words, 0u64);
    def_sets.clear();
    def_sets.resize(table_words, 0u64);
    edge_out_uses.clear();
    edge_out_uses.resize(table_words, 0u64);

    for (loc, &b) in active_blocks.iter().enumerate() {
        let block = &function.blocks[b];
        let range = loc * words..(loc + 1) * words;
        def_sets[range.clone()].copy_from_slice(&block_params[range.clone()]);
        let def_row = &mut def_sets[range.clone()];
        let use_row = &mut use_sets[range.clone()];
        let edge_row = &mut edge_out_uses[range];
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                    && !bit_test(def_row, ord)
                {
                    bit_set(use_row, ord);
                }
            }
            for op in &inst.operands {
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

    let live_in = &mut scratch.live_in;
    let live_out = &mut scratch.live_out;
    live_in.clear();
    live_in.resize(table_words, 0u64);
    live_out.clear();
    live_out.resize(table_words, 0u64);
    solve_loop_pressure_liveness_worklist_with_scratch(
        active_count,
        words,
        active_blocks,
        block_to_local,
        succs,
        block_params,
        edge_out_uses,
        use_sets,
        def_sets,
        live_in,
        live_out,
        &mut scratch.local_succ_offsets,
        &mut scratch.local_succ_targets,
        &mut scratch.local_pred_counts,
        &mut scratch.local_pred_offsets,
        &mut scratch.local_pred_targets,
        &mut scratch.write_cursors,
        &mut scratch.scratch_out,
        &mut scratch.liveness_worklist,
        &mut scratch.in_worklist,
    );

    let mut peak = 0usize;
    let live = &mut scratch.live;
    live.clear();
    live.resize(words, 0u64);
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
        for inst in block.instructions.iter().rev() {
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                {
                    bit_set(live, ord);
                }
            }
            peak = peak.max(bit_count(live));
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                {
                    bit_clear(live, ord);
                }
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = local_vreg_ord.get(op.virtual_register.0)
                {
                    bit_set(live, ord);
                }
            }
            peak = peak.max(bit_count(live));
        }
    }
    for &b in active_blocks.iter() {
        exit_seen[b] = false;
        block_to_local[b] = usize::MAX;
    }
    peak
}

/// O(B)-space Euler-tour dominator tree (`dom_tin[b] == 0` for unreachable blocks).
pub(super) struct Dominators {
    dom_tin: Vec<u32>,
    dom_tout: Vec<u32>,
}

impl Dominators {
    #[inline]
    pub(super) fn is_reachable(&self, block: usize) -> bool {
        self.dom_tin.get(block).copied().unwrap_or(0) != 0
    }

    #[inline]
    pub(super) fn dominates(&self, a: usize, b: usize) -> bool {
        if a >= self.dom_tin.len() || b >= self.dom_tin.len() {
            return false;
        }
        let a_in = self.dom_tin[a];
        let b_in = self.dom_tin[b];
        a_in != 0 && b_in != 0 && a_in <= b_in && self.dom_tout[b] <= self.dom_tout[a]
    }
}

/// Flat CSR adjacency lists for CFG blocks (2 Vecs instead of `num_blocks` heap Vecs).
pub(super) struct FlatBlockGraph {
    pub(super) offsets: Vec<usize>,
    pub(super) targets: Vec<usize>,
}

impl FlatBlockGraph {
    #[inline]
    pub(super) fn neighbors(&self, block: usize) -> &[usize] {
        let start = self.offsets[block];
        let end = self.offsets[block + 1];
        &self.targets[start..end]
    }
}

#[derive(Default)]
pub(super) struct DominatorScratch {
    visited: Vec<bool>,
    pub(super) rpo: Vec<usize>,
    stack: Vec<(usize, bool)>,
    pub(super) rpo_pos: Vec<usize>,
}

pub(super) fn compute_dominators_if_cyclic(
    num_blocks: usize,
    entry_idx: usize,
    preds: &FlatBlockGraph,
    succs: &FlatBlockGraph,
) -> Option<Dominators> {
    let mut scratch = DominatorScratch::default();
    compute_dominators_if_cyclic_with_scratch(num_blocks, entry_idx, preds, succs, &mut scratch)
}

/// Computes O(B)-space Cooper-Harvey-Kennedy immediate dominators and Euler-tour
/// `(dom_tin, dom_tout)` intervals, returning `None` immediately when DFS reverse
/// postorder proves the reachable CFG is acyclic (no backedge `u -> v` with
/// `rpo_pos[v] <= rpo_pos[u]`).
pub(super) fn compute_dominators_if_cyclic_with_scratch(
    num_blocks: usize,
    entry_idx: usize,
    preds: &FlatBlockGraph,
    succs: &FlatBlockGraph,
    scratch: &mut DominatorScratch,
) -> Option<Dominators> {
    if !has_backedge_rpo_with_scratch(num_blocks, entry_idx, succs, scratch) {
        return None;
    }
    compute_dominators_from_rpo(num_blocks, entry_idx, preds, &scratch.rpo, &scratch.rpo_pos)
}

pub(super) fn has_backedge_rpo_with_scratch(
    num_blocks: usize,
    entry_idx: usize,
    succs: &FlatBlockGraph,
    scratch: &mut DominatorScratch,
) -> bool {
    if num_blocks == 0 || entry_idx >= num_blocks {
        return false;
    }
    let visited = &mut scratch.visited;
    visited.clear();
    visited.resize(num_blocks, false);
    let rpo = &mut scratch.rpo;
    rpo.clear();
    let stack = &mut scratch.stack;
    stack.clear();
    stack.push((entry_idx, false));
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
        for &v in succs.neighbors(u) {
            if !visited[v] {
                stack.push((v, false));
            }
        }
    }
    rpo.reverse();

    let rpo_pos = &mut scratch.rpo_pos;
    rpo_pos.clear();
    rpo_pos.resize(num_blocks, usize::MAX);
    for (pos, &block) in rpo.iter().enumerate() {
        rpo_pos[block] = pos;
    }
    rpo.iter().any(|&u| {
        let u_pos = rpo_pos[u];
        succs
            .neighbors(u)
            .iter()
            .any(|&v| visited[v] && rpo_pos[v] <= u_pos)
    })
}

pub(super) fn compute_dominators_from_rpo(
    num_blocks: usize,
    entry_idx: usize,
    preds: &FlatBlockGraph,
    rpo: &[usize],
    rpo_pos: &[usize],
) -> Option<Dominators> {
    if rpo.len() <= 1 {
        let mut dom_tin = vec![0u32; num_blocks];
        let mut dom_tout = vec![0u32; num_blocks];
        dom_tin[entry_idx] = 1;
        dom_tout[entry_idx] = 1;
        return Some(Dominators { dom_tin, dom_tout });
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let mut idom = vec![usize::MAX; num_blocks];
    idom[entry_idx] = entry_idx;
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
            for &p in preds.neighbors(b) {
                if idom[p] != usize::MAX {
                    new_idom = if new_idom == usize::MAX {
                        p
                    } else {
                        intersect(p, new_idom, &idom)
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
    let mut child_counts = vec![0u32; num_blocks];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != usize::MAX {
            child_counts[dom] += 1;
        }
    }
    let mut child_offsets = vec![0u32; num_blocks + 1];
    for block_index in 0..num_blocks {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..num_blocks]);
    let mut child_targets = vec![0usize; child_offsets[num_blocks] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != usize::MAX {
            let write_pos = child_counts[dom] as usize;
            child_targets[write_pos] = block_index;
            child_counts[dom] += 1;
        }
    }

    let mut dom_tin = vec![0u32; num_blocks];
    let mut dom_tout = vec![0u32; num_blocks];
    let mut timer = 0u32;
    let mut euler_stack: Vec<(usize, usize)> = Vec::with_capacity(num_blocks.min(64));
    euler_stack.push((entry_idx, 0));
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
            dom_tout[node] = timer;
        }
    }
    Some(Dominators { dom_tin, dom_tout })
}

#[inline]
pub(super) fn dominates(doms: &Dominators, a: usize, b: usize) -> bool {
    doms.dominates(a, b)
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn solve_loop_pressure_liveness_worklist(
    local_count: usize,
    words_per_block: usize,
    ordered: &[usize],
    block_to_local: &[usize],
    succs: &FlatBlockGraph,
    block_params: &[u64],
    edge_out_uses: &[u64],
    use_sets: &[u64],
    def_sets: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
) {
    let mut local_succ_offsets = Vec::new();
    let mut local_succ_targets = Vec::new();
    let mut local_pred_counts = Vec::new();
    let mut local_pred_offsets = Vec::new();
    let mut local_pred_targets = Vec::new();
    let mut write_cursors = Vec::new();
    let mut scratch_out = Vec::new();
    let mut worklist = Vec::new();
    let mut in_worklist = Vec::new();
    solve_loop_pressure_liveness_worklist_with_scratch(
        local_count,
        words_per_block,
        ordered,
        block_to_local,
        succs,
        block_params,
        edge_out_uses,
        use_sets,
        def_sets,
        live_in,
        live_out,
        &mut local_succ_offsets,
        &mut local_succ_targets,
        &mut local_pred_counts,
        &mut local_pred_offsets,
        &mut local_pred_targets,
        &mut write_cursors,
        &mut scratch_out,
        &mut worklist,
        &mut in_worklist,
    );
}

#[allow(clippy::too_many_arguments)]
fn solve_loop_pressure_liveness_worklist_with_scratch(
    local_count: usize,
    words_per_block: usize,
    ordered: &[usize],
    block_to_local: &[usize],
    succs: &FlatBlockGraph,
    block_params: &[u64],
    edge_out_uses: &[u64],
    use_sets: &[u64],
    def_sets: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
    local_succ_offsets: &mut Vec<usize>,
    local_succ_targets: &mut Vec<usize>,
    local_pred_counts: &mut Vec<usize>,
    local_pred_offsets: &mut Vec<usize>,
    local_pred_targets: &mut Vec<usize>,
    write_cursors: &mut Vec<usize>,
    scratch_out: &mut Vec<u64>,
    worklist: &mut Vec<usize>,
    in_worklist: &mut Vec<bool>,
) {
    if local_count == 0 || words_per_block == 0 {
        return;
    }
    local_succ_offsets.clear();
    local_succ_offsets.reserve(local_count + 1);
    local_succ_targets.clear();
    local_pred_counts.clear();
    local_pred_counts.resize(local_count, 0usize);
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

    local_pred_offsets.clear();
    local_pred_offsets.reserve(local_count + 1);
    let mut running_offset = 0usize;
    for &count in local_pred_counts.iter() {
        local_pred_offsets.push(running_offset);
        running_offset += count;
    }
    local_pred_offsets.push(running_offset);
    local_pred_targets.clear();
    local_pred_targets.resize(running_offset, 0usize);
    write_cursors.clear();
    write_cursors.extend_from_slice(&local_pred_offsets[..local_count]);
    for local_block in 0..local_count {
        for &succ_local in &local_succ_targets
            [local_succ_offsets[local_block]..local_succ_offsets[local_block + 1]]
        {
            let cursor = write_cursors[succ_local];
            local_pred_targets[cursor] = local_block;
            write_cursors[succ_local] = cursor + 1;
        }
    }

    scratch_out.clear();
    scratch_out.resize(words_per_block, 0u64);
    // Seed 0..local_count so LIFO pops visit reverse order first.
    worklist.clear();
    worklist.extend(0..local_count);
    in_worklist.clear();
    in_worklist.resize(local_count, true);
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
