// Plans call-boundary live-range retention and call-free natural-loop preheader reload hoisting for `runtime_spill`.

use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlockId, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};

use super::super::{BlockDominance, StorageDefinition, StoragePosition, slot};

#[derive(Clone)]
pub(crate) struct HoistedLoopReload {
    pub preheader_block: usize, // Dominated call-free preheader where one reload is emitted at end-of-block.
    pub member_blocks: Vec<usize>, // Sorted natural-loop blocks whose unpinned uses read the hoisted reload.
}

pub(crate) struct CallBoundaryPlan {
    pub retained_end_of_block: Vec<bool>, // Empty when unused; otherwise indexed by block for retained unpinned end-of-block uses.
    pub hoisted_loop_reloads: Vec<HoistedLoopReload>,
}

impl CallBoundaryPlan {
    pub(crate) fn empty() -> Self {
        Self {
            retained_end_of_block: Vec::new(),
            hoisted_loop_reloads: Vec::new(),
        }
    }
}

#[inline]
fn is_call_or_heavy_clobber(inst: &SelectedInstruction) -> bool {
    inst.kind.call_target().is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
        || inst.clobbers.len() >= 4
}

fn is_spill_slot_reload_def(function: &SelectedFunction, victim: &VirtualRegister) -> bool {
    let def_id = match victim.origin {
        VirtualRegisterOrigin::InstructionResult { instruction, .. }
        | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. } => instruction,
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => return false,
    };
    let Some(block_idx) = function.blocks.instruction_block(def_id) else {
        return false;
    };
    let Some(inst_idx) = function
        .blocks
        .instruction_index_in_block(block_idx, def_id)
    else {
        return false;
    };
    let Some(inst) = function.blocks[block_idx].instructions.get(inst_idx) else {
        return false;
    };
    matches!(
        inst.kind,
        SelectedInstructionKind::Load64Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::LoadFloat64Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad128Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad256Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad512Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        }
    )
}

fn block_has_fixed_or_structural_end_use(
    block: &selected_instructions::SelectedBlock,
    register: VirtualRegisterId,
) -> bool {
    let term = terminator_instruction(&block.terminator);
    if term.operands.iter().any(|op| {
        op.virtual_register == register
            && op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_some()
    }) {
        return true;
    }
    for succ in terminator_successors(&block.terminator) {
        if let Some(case) = &succ.structural_case
            && (matches!(
                case.source,
                selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                    if pointer == register
            ) || case.payloads.iter().any(|p| {
                matches!(
                    p.transport,
                    selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } if argument == register
                )
            }))
        {
            return true;
        }
        if succ.structural_bindings.iter().any(|b| match b.transport {
            selected_instructions::SelectedStructuralTransport::ScalarReference {
                base, ..
            }
            | selected_instructions::SelectedStructuralTransport::Address { base, .. } => {
                base == selected_instructions::SelectedAddressBase::Register(register)
            }
            selected_instructions::SelectedStructuralTransport::WholeValue { argument, .. } => {
                argument == register
            }
            _ => false,
        }) {
            return true;
        }
    }
    false
}

fn block_has_unpinned_end_use(
    block: &selected_instructions::SelectedBlock,
    register: VirtualRegisterId,
) -> bool {
    let term = terminator_instruction(&block.terminator);
    if term.operands.iter().any(|op| {
        op.virtual_register == register
            && op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_none()
    }) {
        return true;
    }
    for succ in terminator_successors(&block.terminator) {
        if succ.bindings.iter().any(|b| {
            matches!(
                b.transport,
                SelectedValueTransport::Registers { argument, .. } if argument == register
            )
        }) {
            return true;
        }
    }
    false
}

pub(super) fn plan_call_boundary_and_loop_hoists(
    function: &SelectedFunction,
    register: VirtualRegisterId,
    victim: &VirtualRegister,
    definitions: &[StorageDefinition],
    definition_anchors: &[u32],
    dedicated_tie_uses: &super::SparseBlockLists<(usize, u16)>,
    dominance: &BlockDominance,
    use_positions: &mut [slot::BlockUsePositions],
    retained_uses: &mut Vec<(SelectedInstructionId, u16)>,
    pressure_block: Option<SelectedBlockId>,
) -> CallBoundaryPlan {
    let block_count = function.blocks.len();
    if block_count == 0 || definitions.len() != 1 || is_spill_slot_reload_def(function, victim) {
        return CallBoundaryPlan::empty();
    }
    let def = &definitions[0];
    let def_block = def.block_index;
    let (def_start_idx, def_is_fixed) = match (
        def.position,
        super::decode_definition_anchor(definition_anchors[0]),
    ) {
        (StoragePosition::AfterInstruction(_), Some(idx)) => {
            let def_inst = &function.blocks[def_block].instructions[idx];
            let fixed = def_inst.operands.iter().any(|op| {
                op.virtual_register == register
                    && op.access != RegisterOperandAccess::Use
                    && op.fixed_view.is_some()
            });
            (idx + 1, fixed)
        }
        (StoragePosition::BlockStart, _) => (0, victim.entry_fixed_view.is_some()),
        _ => return CallBoundaryPlan::empty(),
    };

    const NO_CLOBBER: u32 = u32::MAX;
    let mut first_clobber: Vec<u32> = vec![NO_CLOBBER; block_count];
    let mut block_has_clobber: Vec<bool> = vec![false; block_count];
    let mut any_clobber = false;
    for (b, block) in function.blocks.iter().enumerate() {
        for (idx, inst) in block.instructions.iter().enumerate() {
            if is_call_or_heavy_clobber(inst) {
                first_clobber[b] = u32::try_from(idx)
                    .ok()
                    .filter(|&slot| slot != NO_CLOBBER)
                    .expect("instruction index fits in u32");
                block_has_clobber[b] = true;
                any_clobber = true;
                break;
            }
        }
        if !block_has_clobber[b]
            && is_call_or_heavy_clobber(terminator_instruction(&block.terminator))
        {
            block_has_clobber[b] = true;
            any_clobber = true;
        }
    }

    if block_count == 1 && !any_clobber {
        return CallBoundaryPlan::empty();
    }

    // Build flat CSR successor, predecessor, and natural-loop latch counts (4 Vecs total).
    let position = |id: SelectedBlockId| -> Option<usize> {
        if function
            .blocks
            .get(id.0 as usize)
            .is_some_and(|block| block.id == id)
        {
            Some(id.0 as usize)
        } else {
            function.block_index(id)
        }
    };
    let mut succ_offsets = Vec::with_capacity(block_count + 1);
    let mut succ_targets = Vec::with_capacity(block_count.saturating_mul(2));
    let mut pred_counts = vec![0usize; block_count];
    let mut latch_counts = vec![0usize; block_count];
    let mut total_backedges = 0usize;
    for (src, block) in function.blocks.iter().enumerate() {
        let edge_start = succ_targets.len();
        succ_offsets.push(edge_start);
        for succ in terminator_successors(&block.terminator) {
            if let Some(tgt) = position(succ.block)
                && !succ_targets[edge_start..].contains(&tgt)
            {
                succ_targets.push(tgt);
                pred_counts[tgt] += 1;
                if dominance.dominates(tgt, src) {
                    latch_counts[tgt] += 1;
                    total_backedges += 1;
                }
            }
        }
    }
    succ_offsets.push(succ_targets.len());

    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut pred_cursor = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(pred_cursor);
        pred_cursor += count;
    }
    pred_offsets.push(pred_cursor);
    let mut pred_targets = vec![0usize; pred_cursor];
    let mut pred_write = pred_offsets[..block_count].to_vec();
    for src in 0..block_count {
        for &tgt in &succ_targets[succ_offsets[src]..succ_offsets[src + 1]] {
            let slot = pred_write[tgt];
            pred_targets[slot] = src;
            pred_write[tgt] = slot + 1;
        }
    }
    let succs_of = |block_idx: usize| -> &[usize] {
        &succ_targets[succ_offsets[block_idx]..succ_offsets[block_idx + 1]]
    };
    let preds_of = |block_idx: usize| -> &[usize] {
        &pred_targets[pred_offsets[block_idx]..pred_offsets[block_idx + 1]]
    };

    // First clobber at or after `def_start_idx` in `def_block`.
    let def_block_first_clobber = function.blocks[def_block].instructions[def_start_idx..]
        .iter()
        .position(is_call_or_heavy_clobber)
        .map(|rel| def_start_idx + rel);
    let def_block_has_clobber_after_def = def_block_first_clobber.is_some()
        || is_call_or_heavy_clobber(terminator_instruction(
            &function.blocks[def_block].terminator,
        ));

    // Count total remaining reloaded uses (instruction sites + end_of_block sites).
    let count_reloaded_sites = |positions: &[slot::BlockUsePositions]| -> usize {
        positions
            .iter()
            .map(|p| {
                p.unpinned.len() + p.pinned.len() + p.dedicated.len() + usize::from(p.end_of_block)
            })
            .sum()
    };

    let mut retained_end_of_block: Vec<bool> = Vec::new();

    // --- Part A: Call-Boundary Split (Case 1) ---
    // Retain uses of `register` in strictly call-free blocks reachable from
    // `(def_block, def_start_idx)` without passing through any call/heavy-clobber,
    // whenever `register` actually has at least one post-clobber reloaded use.
    if any_clobber && !def_is_fixed && victim.entry_fixed_view.is_none() {
        let mut call_free_entry = vec![false; block_count];
        let mut via_clobber_entry = vec![false; block_count];
        let mut queue: Vec<usize> = Vec::new();

        if !def_block_has_clobber_after_def {
            for &succ in succs_of(def_block) {
                if !call_free_entry[succ] {
                    call_free_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let b = queue[head];
            head += 1;
            if !block_has_clobber[b] {
                for &succ in succs_of(b) {
                    if !call_free_entry[succ] {
                        call_free_entry[succ] = true;
                        queue.push(succ);
                    }
                }
            }
        }

        // Seed `via_clobber_entry` with successors of any reachable clobber.
        queue.clear();
        if def_block_has_clobber_after_def {
            for &succ in succs_of(def_block) {
                if !via_clobber_entry[succ] {
                    via_clobber_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }
        for b in 0..block_count {
            if call_free_entry[b] && block_has_clobber[b] {
                for &succ in succs_of(b) {
                    if !via_clobber_entry[succ] {
                        via_clobber_entry[succ] = true;
                        queue.push(succ);
                    }
                }
            }
        }
        head = 0;
        while head < queue.len() {
            let b = queue[head];
            head += 1;
            for &succ in succs_of(b) {
                if !via_clobber_entry[succ] {
                    via_clobber_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }

        // Check whether at least one reloaded use lies AFTER a clobber (so
        // retaining strictly call-free uses strictly eliminates call-crossing).
        let mut has_post_clobber_use = false;
        for (b, pos) in use_positions.iter().enumerate() {
            let has_any = !pos.unpinned.is_empty()
                || !pos.pinned.is_empty()
                || !pos.dedicated.is_empty()
                || pos.end_of_block;
            if !has_any {
                continue;
            }
            if b == def_block {
                if let Some(clobber_idx) = def_block_first_clobber
                    && (pos.unpinned.iter().any(|&i| i > clobber_idx)
                        || pos.pinned.iter().any(|&i| i > clobber_idx)
                        || pos.dedicated.iter().any(|&i| i > clobber_idx)
                        || pos.end_of_block)
                {
                    has_post_clobber_use = true;
                    break;
                }
                if def_block_has_clobber_after_def && pos.end_of_block {
                    has_post_clobber_use = true;
                    break;
                }
            } else if via_clobber_entry[b] {
                has_post_clobber_use = true;
                break;
            } else if call_free_entry[b] && first_clobber[b] != NO_CLOBBER {
                let clobber_idx = first_clobber[b] as usize;
                if pos.unpinned.iter().any(|&i| i > clobber_idx)
                    || pos.pinned.iter().any(|&i| i > clobber_idx)
                    || pos.dedicated.iter().any(|&i| i > clobber_idx)
                    || pos.end_of_block
                {
                    has_post_clobber_use = true;
                    break;
                }
            }
        }

        if has_post_clobber_use {
            let mut remaining = count_reloaded_sites(use_positions);
            let mut retained_indices = Vec::new();
            let mut ops: Vec<u16> = Vec::new();
            for b in 0..block_count {
                let (limit_idx, can_retain_end) = if b == def_block {
                    (
                        def_block_first_clobber.unwrap_or(usize::MAX),
                        !def_block_has_clobber_after_def,
                    )
                } else if call_free_entry[b] && !via_clobber_entry[b] {
                    (
                        if first_clobber[b] != NO_CLOBBER {
                            first_clobber[b] as usize
                        } else {
                            usize::MAX
                        },
                        !block_has_clobber[b],
                    )
                } else {
                    continue;
                };
                if remaining <= 1 {
                    break;
                }
                let block = &function.blocks[b];
                let dedicated = dedicated_tie_uses.block_slice(b);
                retained_indices.clear();
                for &inst_idx in &use_positions[b].unpinned {
                    if remaining <= 1 {
                        break;
                    }
                    if b == def_block && inst_idx < def_start_idx {
                        continue;
                    }
                    if inst_idx >= limit_idx {
                        break;
                    }
                    let inst = &block.instructions[inst_idx];
                    let mut all_ok = true;
                    ops.clear();
                    for op in &inst.operands {
                        if op.virtual_register != register
                            || !matches!(
                                op.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            )
                        {
                            continue;
                        }
                        if op.fixed_view.is_some()
                            || op.access == RegisterOperandAccess::UseDef
                            || dedicated.binary_search(&(inst_idx, op.operand)).is_ok()
                        {
                            all_ok = false;
                            break;
                        }
                        ops.push(op.operand);
                    }
                    if all_ok && !ops.is_empty() {
                        for &op_idx in &ops {
                            retained_uses.push((inst.id, op_idx));
                        }
                        retained_indices.push(inst_idx);
                        remaining -= 1;
                    }
                }
                if !retained_indices.is_empty() {
                    let mut cursor = 0;
                    use_positions[b].unpinned.retain(|&val| {
                        while cursor < retained_indices.len() && retained_indices[cursor] < val {
                            cursor += 1;
                        }
                        retained_indices.get(cursor).copied() != Some(val)
                    });
                }
                if can_retain_end
                    && remaining > 1
                    && use_positions[b].end_of_block
                    && block_has_unpinned_end_use(block, register)
                    && !block_has_fixed_or_structural_end_use(block, register)
                {
                    if retained_end_of_block.is_empty() {
                        retained_end_of_block.resize(block_count, false);
                    }
                    retained_end_of_block[b] = true;
                    use_positions[b].end_of_block = false;
                    remaining -= 1;
                }
            }
        }
    }
    if retained_uses.len() > 1 && !retained_uses.windows(2).all(|pair| pair[0] < pair[1]) {
        retained_uses.sort_unstable();
        retained_uses.dedup();
    }

    // --- Part B: Call-Free Natural-Loop Preheader Reload Hoisting (Case 2) ---
    // Fast exit for acyclic functions (zero natural-loop backedges).
    if total_backedges == 0 {
        return CallBoundaryPlan {
            retained_end_of_block,
            hoisted_loop_reloads: Vec::new(),
        };
    }

    // Build flat CSR latches per header (2 Vecs total instead of `block_count` heap Vecs).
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
        for &header in succs_of(latch) {
            if dominance.dominates(header, latch) {
                let slot = latch_write[header];
                latch_sources[slot] = latch;
                latch_write[header] = slot + 1;
            }
        }
    }

    // Compute per-block natural-loop nesting depth so we never hoist a reload
    // into a preheader at equal or greater loop nesting depth (e.g. a sibling
    // loop whose exit feeds this loop).
    let mut block_loop_depth = vec![0u32; block_count];
    let mut seen_stamp = vec![0u32; block_count];
    let mut stamp = 0u32;
    let mut stack: Vec<usize> = Vec::new();
    for header in 0..block_count {
        let latches = &latch_sources[latch_offsets[header]..latch_offsets[header + 1]];
        if latches.is_empty() {
            continue;
        }
        stamp += 1;
        seen_stamp[header] = stamp;
        block_loop_depth[header] += 1;
        for &latch in latches {
            if seen_stamp[latch] != stamp {
                seen_stamp[latch] = stamp;
                block_loop_depth[latch] += 1;
                stack.push(latch);
            }
        }
        while let Some(node) = stack.pop() {
            for &pred in preds_of(node) {
                if seen_stamp[pred] != stamp {
                    seen_stamp[pred] = stamp;
                    block_loop_depth[pred] += 1;
                    stack.push(pred);
                }
            }
        }
    }

    let mut candidate_loops: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut non_loop_preds: Vec<usize> = Vec::new();
    let mut walk_stamp_vec: Vec<u32> = Vec::new();
    let mut walk_stamp = 0u32;
    for header in 0..block_count {
        let latches = &latch_sources[latch_offsets[header]..latch_offsets[header + 1]];
        if latches.is_empty() || block_has_clobber[header] || header == def_block {
            continue;
        }
        stamp += 1;
        seen_stamp[header] = stamp;
        let mut members = vec![header];
        let mut loop_valid = true;
        for &latch in latches {
            if latch == def_block || block_has_clobber[latch] || !dominance.dominates(header, latch)
            {
                loop_valid = false;
                break;
            }
            if seen_stamp[latch] != stamp {
                seen_stamp[latch] = stamp;
                stack.push(latch);
            }
        }
        while loop_valid && let Some(node) = stack.pop() {
            members.push(node);
            for &pred in preds_of(node) {
                if seen_stamp[pred] != stamp {
                    if pred == def_block
                        || block_has_clobber[pred]
                        || !dominance.dominates(header, pred)
                    {
                        loop_valid = false;
                        break;
                    }
                    seen_stamp[pred] = stamp;
                    stack.push(pred);
                }
            }
        }
        stack.clear();
        // Hoisting a reload across the failed definition recreates the
        // interference that this spill was selected to remove.
        if !loop_valid
            || pressure_block.is_some_and(|block| {
                members
                    .iter()
                    .any(|&member| function.blocks[member].id == block)
            })
        {
            continue;
        }
        // Find a valid call-free hoisting preheader for `header`:
        // - If `header` has a unique non-loop predecessor `P`, use `P`.
        // - If `header` has multiple non-loop predecessors, use `idom(header)`
        //   when every intermediate block on paths from `idom(header)` to
        //   `header`'s non-loop predecessors is call-free (so the hoisted reload
        //   at the end of `idom(header)` never crosses a call before entering `L`).
        non_loop_preds.clear();
        for &pred in preds_of(header) {
            if seen_stamp[pred] != stamp {
                non_loop_preds.push(pred);
            }
        }
        if non_loop_preds.is_empty() {
            continue;
        }
        let preheader = if non_loop_preds.len() == 1 {
            let p = non_loop_preds[0];
            if !dominance.dominates(def_block, p) {
                continue;
            }
            p
        } else {
            // Find immediate dominator of `header` (deepest strict dominator).
            let mut idom: Option<usize> = None;
            for (d, &seen) in seen_stamp.iter().enumerate() {
                if d == header || seen == stamp || !dominance.dominates(d, header) {
                    continue;
                }
                if idom.is_none_or(|cur| dominance.dominates(cur, d)) {
                    idom = Some(d);
                }
            }
            let Some(idom) = idom else {
                continue;
            };
            if !dominance.dominates(def_block, idom) {
                continue;
            }
            // Verify every intermediate block between `idom` (exclusive) and
            // `non_loop_preds` (inclusive) is call-free using reused stamp table.
            if walk_stamp_vec.is_empty() {
                walk_stamp_vec.resize(block_count, 0);
            }
            walk_stamp += 1;
            stack.extend_from_slice(&non_loop_preds);
            let mut path_call_free = true;
            while let Some(b) = stack.pop() {
                if b == idom || walk_stamp_vec[b] == walk_stamp {
                    continue;
                }
                walk_stamp_vec[b] = walk_stamp;
                if block_has_clobber[b] || !dominance.dominates(idom, b) {
                    path_call_free = false;
                    break;
                }
                for &p in preds_of(b) {
                    if p != idom && walk_stamp_vec[p] != walk_stamp {
                        stack.push(p);
                    }
                }
            }
            stack.clear();
            if !path_call_free {
                continue;
            }
            idom
        };
        if block_loop_depth[preheader] >= block_loop_depth[header]
            || is_call_or_heavy_clobber(terminator_instruction(
                &function.blocks[preheader].terminator,
            ))
        {
            continue;
        }
        // Verify at least one hoistable reloaded use exists inside `members`.
        let has_hoistable_use = members.iter().any(|&b| {
            !use_positions[b].unpinned.is_empty()
                || (use_positions[b].end_of_block
                    && block_has_unpinned_end_use(&function.blocks[b], register)
                    && !block_has_fixed_or_structural_end_use(&function.blocks[b], register))
        });
        if !has_hoistable_use {
            continue;
        }
        members.sort_unstable();
        candidate_loops.push((preheader, members));
    }

    if candidate_loops.is_empty() {
        return CallBoundaryPlan {
            retained_end_of_block,
            hoisted_loop_reloads: Vec::new(),
        };
    }

    // Prefer outermost (largest) call-free loops first so nested call-free loops
    // hoist all the way to the outermost call-free loop's preheader.
    candidate_loops.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));

    let mut claimed = vec![false; block_count];
    let mut is_hoist_preheader = vec![false; block_count];
    let mut hoisted_loop_reloads: Vec<HoistedLoopReload> = Vec::new();
    for (preheader, members) in candidate_loops {
        if claimed[preheader] || members.iter().any(|&b| claimed[b]) {
            continue;
        }
        // Re-check that at least one hoistable use remains in `members`.
        let mut hoisted_any = false;
        for &b in &members {
            if !use_positions[b].unpinned.is_empty() {
                use_positions[b].unpinned.clear();
                hoisted_any = true;
            }
            if !is_hoist_preheader[b]
                && use_positions[b].end_of_block
                && block_has_unpinned_end_use(&function.blocks[b], register)
                && !block_has_fixed_or_structural_end_use(&function.blocks[b], register)
            {
                use_positions[b].end_of_block = false;
                hoisted_any = true;
            }
        }
        if !hoisted_any {
            continue;
        }
        for &b in &members {
            claimed[b] = true;
        }
        // Mark `preheader` as reading the spill slot at end-of-block so
        // `slot::assign` and `unit_effects` account for the hoisted reload.
        use_positions[preheader].end_of_block = true;
        is_hoist_preheader[preheader] = true;
        hoisted_loop_reloads.push(HoistedLoopReload {
            preheader_block: preheader,
            member_blocks: members,
        });
    }

    CallBoundaryPlan {
        retained_end_of_block,
        hoisted_loop_reloads,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType};
    use std::sync::Arc;

    #[test]
    fn loop_hoist_rejects_preheader_with_clobbering_terminator() {
        let machine = MachineId::new(1).unwrap();
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let gpr = register_model::RegisterClassId(0);
        let victim_reg = VirtualRegisterId(0);
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: register_model::RegisterConstraintKey::instruction(1),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            class: gpr,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let succ = |block: u32, edge: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block + 1)).unwrap(),
            psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let victim = VirtualRegister {
            id: victim_reg,
            class: gpr,
            scalar_type: i64_ty,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        };
        let mut b1_term = mk_inst(11, SelectedInstructionKind::Jump, Vec::new());
        b1_term.clobbers = (vec![
            register_model::RegisterUnitId(0),
            register_model::RegisterUnitId(1),
            register_model::RegisterUnitId(2),
            register_model::RegisterUnitId(3),
        ])
        .into();
        // B0 (defines r0) -> B1 (preheader with clobbering terminator) -> B2 (self-loop reading r0) -> B3 (return).
        let clobbering_preheader_fn = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![victim.clone()],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 99, RegisterOperandAccess::Use),
                            op(1, 0, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
                        successor: succ(1, 1),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: b1_term,
                        successor: succ(2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        1,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 0, RegisterOperandAccess::Use),
                            op(1, 1, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![op(0, 1, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: succ(2, 4),
                        when_zero: succ(3, 5),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(13, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(6).unwrap(),
                    },
                },
            ]),
        };

        let dominance = BlockDominance::of_function(0, &clobbering_preheader_fn).unwrap();
        let definitions = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(0)),
            register: victim_reg,
        }];
        let definition_anchors = vec![super::super::encode_definition_anchor(Some(0)).unwrap()];
        let dedicated_tie_uses = super::super::SparseBlockLists::empty();
        let mut use_positions = vec![
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions {
                unpinned: vec![0],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
            },
            slot::BlockUsePositions::default(),
        ];
        let mut retained_uses = Vec::new();
        let plan = plan_call_boundary_and_loop_hoists(
            &clobbering_preheader_fn,
            victim_reg,
            &victim,
            &definitions,
            &definition_anchors,
            &dedicated_tie_uses,
            &dominance,
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert!(
            plan.hoisted_loop_reloads.is_empty(),
            "must not hoist reload before a clobbering preheader terminator"
        );
        assert_eq!(use_positions[2].unpinned, vec![0]);

        // Control: clearing the terminator clobbers allows hoisting into preheader B1.
        let mut clean_blocks: Vec<SelectedBlock> =
            clobbering_preheader_fn.blocks.iter().cloned().collect();
        clean_blocks[1].terminator = SelectedTerminator::Jump {
            instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
            successor: succ(2, 3),
        };
        let mut clean_fn = clobbering_preheader_fn;
        clean_fn.blocks = SelectedBlocks::from(clean_blocks);
        // Pressure inside the loop must leave the reload at its use.
        let pressured = plan_call_boundary_and_loop_hoists(
            &clean_fn,
            victim_reg,
            &victim,
            &definitions,
            &definition_anchors,
            &dedicated_tie_uses,
            &dominance,
            &mut use_positions,
            &mut retained_uses,
            Some(SelectedBlockId(2)),
        );
        assert!(pressured.hoisted_loop_reloads.is_empty());
        assert_eq!(use_positions[2].unpinned, vec![0]);
        assert!(!use_positions[1].end_of_block);

        let clean_plan = plan_call_boundary_and_loop_hoists(
            &clean_fn,
            victim_reg,
            &victim,
            &definitions,
            &definition_anchors,
            &dedicated_tie_uses,
            &dominance,
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert_eq!(clean_plan.hoisted_loop_reloads.len(), 1);
        assert_eq!(clean_plan.hoisted_loop_reloads[0].preheader_block, 1);
        assert!(use_positions[1].end_of_block);
    }
}
