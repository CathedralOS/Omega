use super::*;

const MAX_HOISTED_PER_LOOP: usize = 16;

fn is_licm_hoistable_kind(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::PackedMaterializeZero
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::PackedToGpr64
            | SelectedInstructionKind::PackedHighToGpr64
            | SelectedInstructionKind::Float64ToVector128
            | SelectedInstructionKind::Vector128ToFloat64
            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | SelectedInstructionKind::PackedFromGpr64Pair
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::Float32ToBits
            | SelectedInstructionKind::Float64ToBits
            | SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::AddressOffset { .. }
    )
}

/// Computes block dominator bitsets (`doms[b]` has bit `d` set iff `d` dominates `b`).
fn compute_dominators(
    num_blocks: usize,
    entry_idx: usize,
    preds: &[Vec<usize>],
    succs: &[Vec<usize>],
) -> Vec<Vec<u64>> {
    let words = num_blocks.div_ceil(64);
    let all_ones_tail = if num_blocks.is_multiple_of(64) {
        u64::MAX
    } else {
        (1u64 << (num_blocks % 64)) - 1
    };

    // Reverse postorder from entry_idx for fast convergence.
    let mut visited = vec![false; num_blocks];
    let mut rpo = Vec::with_capacity(num_blocks);
    let mut stack: Vec<(usize, bool)> = vec![(entry_idx, false)];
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
        for &v in &succs[u] {
            if !visited[v] {
                stack.push((v, false));
            }
        }
    }
    rpo.reverse();

    let mut doms: Vec<Vec<u64>> = (0..num_blocks)
        .map(|b| {
            if b == entry_idx {
                let mut v = vec![0u64; words];
                v[entry_idx / 64] |= 1u64 << (entry_idx % 64);
                v
            } else {
                let mut v = vec![u64::MAX; words];
                if let Some(last) = v.last_mut() {
                    *last = all_ones_tail;
                }
                v
            }
        })
        .collect();

    loop {
        let mut changed = false;
        for &b in &rpo {
            if b == entry_idx {
                continue;
            }
            let reachable_preds: Vec<usize> =
                preds[b].iter().copied().filter(|&p| visited[p]).collect();
            if reachable_preds.is_empty() {
                continue;
            }
            let mut new_dom = doms[reachable_preds[0]].clone();
            for &p in &reachable_preds[1..] {
                for (w, &pw) in new_dom.iter_mut().zip(&doms[p]) {
                    *w &= pw;
                }
            }
            new_dom[b / 64] |= 1u64 << (b % 64);
            if new_dom != doms[b] {
                doms[b] = new_dom;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    doms
}

#[inline]
fn dominates(doms: &[Vec<u64>], a: usize, b: usize) -> bool {
    (doms[b][a / 64] & (1u64 << (a % 64))) != 0
}

/// Stage 06 Loop-Invariant Code Motion (LICM):
/// Hoists pure, non-trapping constant materializations and bit-transfers
/// (`MaterializeI64`, `BitsToFloat32/64`, `PackedMaterializeZero`, `FrameAddress`,
/// `AddressOffset`) out of call-free natural loops into their unique `Jump` preheader.
/// Preserves `blocks_and_calls_unchanged` and exact `provenance` accounting.
pub(super) fn hoist_loop_invariants(
    function: &mut SelectedFunction,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    let num_blocks = function.blocks.len();
    if num_blocks < 2 {
        return false;
    }

    let block_index_by_id: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let Some(&entry_idx) = block_index_by_id.get(&function.entry_block) else {
        return false;
    };

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    for (u, block) in function.blocks.iter().enumerate() {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&v) = block_index_by_id.get(&succ.block) {
                succs[u].push(v);
                preds[v].push(u);
            }
        }
    }

    let doms = compute_dominators(num_blocks, entry_idx, &preds, &succs);

    // Collect natural loops keyed by header block index.
    let mut loops_by_header: Vec<(usize, HashSet<usize>)> = Vec::new();
    for h in 0..num_blocks {
        let back_sources: Vec<usize> = preds[h]
            .iter()
            .copied()
            .filter(|&p| dominates(&doms, h, p))
            .collect();
        if back_sources.is_empty() {
            continue;
        }
        let mut body: HashSet<usize> = HashSet::new();
        body.insert(h);
        let mut worklist = back_sources;
        while let Some(u) = worklist.pop() {
            if body.insert(u) {
                for &p in &preds[u] {
                    if !body.contains(&p) {
                        worklist.push(p);
                    }
                }
            }
        }
        loops_by_header.push((h, body));
    }
    if loops_by_header.is_empty() {
        return false;
    }

    // Track single-def virtual registers across the entire function.
    let mut def_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.entry(op.virtual_register).or_insert(0) += 1;
                }
            }
        }
    }
    // BlockParameters are also defs inside their defining block.
    let mut param_block: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(&b_idx) = block_index_by_id.get(&block)
        {
            param_block.insert(r.id, b_idx);
        }
    }

    // Stage 07 assigns every edge-transfer argument/parameter and every tied pair
    // into one `SameHomeComponent` and rejects if any two members interfere.
    // Never hoist an instruction whose defined register belongs to a
    // `SameHomeComponent`, because hoisting extends its live range across the
    // loop and can make it overlap its target block parameter or tied partner.
    let mut protected_same_home_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if let Some(tied_op) = op.tied_to {
                    protected_same_home_vregs.insert(op.virtual_register);
                    if let Some(used_op) = inst.operand(tied_op) {
                        protected_same_home_vregs.insert(used_op.virtual_register);
                    }
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Parameter) {
                    protected_same_home_vregs.insert(register);
                }
            });
        }
    }

    let mut total_changed = false;

    for (header, loop_blocks) in loops_by_header {
        // Require a unique non-loop predecessor `preheader` that unconditionally jumps to `header`.
        let outside_preds: Vec<usize> = preds[header]
            .iter()
            .copied()
            .filter(|p| !loop_blocks.contains(p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader = outside_preds[0];
        if succs[preheader].len() != 1
            || !matches!(
                function.blocks[preheader].terminator,
                SelectedTerminator::Jump { .. }
            )
        {
            continue;
        }

        // Skip loops containing calls so hoisting does not extend live ranges across call boundaries.
        let has_call = loop_blocks.iter().any(|&b| {
            function.blocks[b]
                .instructions
                .iter()
                .any(|inst| is_call_like_inst(&inst.kind))
        });
        if has_call {
            continue;
        }

        // Collect all vregs defined inside `loop_blocks`.
        let mut loop_defs: HashSet<VirtualRegisterId> = HashSet::new();
        for &b in &loop_blocks {
            for inst in &function.blocks[b].instructions {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        loop_defs.insert(op.virtual_register);
                    }
                }
            }
        }
        for (&vreg, &b) in &param_block {
            if loop_blocks.contains(&b) {
                loop_defs.insert(vreg);
            }
        }

        let mut hoisted_count = 0usize;
        let mut ordered_blocks: Vec<usize> = loop_blocks.iter().copied().collect();
        ordered_blocks.sort_unstable();

        loop {
            if hoisted_count >= MAX_HOISTED_PER_LOOP {
                break;
            }
            let mut hoisted_any = false;
            for &b in &ordered_blocks {
                if hoisted_count >= MAX_HOISTED_PER_LOOP {
                    break;
                }
                let can_transfer_to_term = !matches!(
                    function.blocks[b].terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                ) && !terminator_successors(
                    &function.blocks[b].terminator,
                )
                .iter()
                .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
                let mut keep = Vec::with_capacity(function.blocks[b].instructions.len());
                let mut to_hoist = Vec::new();
                let mut left_provs = Vec::new();
                for mut inst in std::mem::take(&mut function.blocks[b].instructions) {
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_to_term
                            && inst.provenance.edges.is_empty()
                            && inst.provenance.obligations.is_empty());
                    let can_hoist = hoisted_count < MAX_HOISTED_PER_LOOP
                        && is_licm_hoistable_kind(&inst.kind)
                        && prov_ok
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.clobbers.is_empty()
                        && inst
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !multi_def_vregs.contains(&o.virtual_register)
                                    && !protected_same_home_vregs.contains(&o.virtual_register)
                                    && def_counts.get(&o.virtual_register).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => !loop_defs.contains(&o.virtual_register),
                            RegisterOperandAccess::UseDef => false,
                        });
                    if can_hoist {
                        for op in &inst.operands {
                            if op.access == RegisterOperandAccess::Def {
                                loop_defs.remove(&op.virtual_register);
                            }
                        }
                        if !is_pure_provenance(&inst.provenance) {
                            left_provs.push(std::mem::take(&mut inst.provenance));
                        }
                        to_hoist.push(inst);
                        hoisted_count += 1;
                        hoisted_any = true;
                        total_changed = true;
                    } else {
                        keep.push(inst);
                    }
                }
                function.blocks[b].instructions = keep;
                if !left_provs.is_empty() {
                    let tp = cleanup::term_prov_mut(&mut function.blocks[b].terminator);
                    for p in left_provs {
                        cleanup::merge_provenance_into(tp, p);
                    }
                }
                if !to_hoist.is_empty() {
                    function.blocks[preheader].instructions.extend(to_hoist);
                }
            }
            if !hoisted_any {
                break;
            }
        }
    }

    total_changed
}
