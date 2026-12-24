// Backward byte-level dead local store elimination and entry zero-init removal.

use crate::selected_rewrites::vector_promotion::cleanup::*;

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn collect_const_u64_into(
    function: &SelectedFunction,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    table: &mut StampMap<usize>,
) {
    table.clear();
    table.prepare_len(function.virtual_registers.len());
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && let v = inst.operands[0].virtual_register
                && !is_multi_def(v)
                && let Some(val) = integer_value_to_u64(value)
                && let Ok(len) = usize::try_from(val)
            {
                table.insert(v.0, len);
            }
        }
    }
}

#[inline]
fn bitset_set_range(words: &mut [u64], start: usize, end: usize) {
    if start >= end {
        return;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        words[first_word] |= first_mask & last_mask;
    } else {
        words[first_word] |= first_mask;
        words[first_word + 1..last_word].fill(!0u64);
        words[last_word] |= last_mask;
    }
}

#[inline]
fn bitset_clear_range(words: &mut [u64], start: usize, end: usize) {
    if start >= end {
        return;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        words[first_word] &= !(first_mask & last_mask);
    } else {
        words[first_word] &= !first_mask;
        words[first_word + 1..last_word].fill(0u64);
        words[last_word] &= !last_mask;
    }
}

#[inline]
fn bitset_any_in_range(words: &[u64], start: usize, end: usize) -> bool {
    if start >= end {
        return false;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        (words[first_word] & first_mask & last_mask) != 0
    } else {
        (words[first_word] & first_mask) != 0
            || words[first_word + 1..last_word].iter().any(|&w| w != 0)
            || (words[last_word] & last_mask) != 0
    }
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn is_obligation_memory_role(
    role: &SelectedMemoryAccessRole,
) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
    )
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn can_transfer_work_between(
    insts: &[SelectedInstruction],
    src_pos: usize,
    dst_pos: usize,
) -> bool {
    if src_pos == dst_pos {
        return true;
    }
    let range = if src_pos < dst_pos {
        (src_pos + 1)..dst_pos
    } else {
        dst_pos..src_pos
    };
    for mid in &insts[range] {
        if mid.kind.is_call_or_barrier()
            || mid.kind.effect().may_trap
            || mid.provenance.has_any_obligations()
        {
            return false;
        }
    }
    true
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion::cleanup) struct DseScratch {
    active_slot_index: SlotMap<usize>,
    candidate_slots: Vec<(LocalStorageSlotId, usize)>,
    slot_has_store: Vec<bool>,
    slot_endpoints_flat: Vec<(usize, usize)>,
    flat_endpoints: Vec<usize>,
    slot_base: SlotMap<CompressedSlotLayout>,
    succ_offsets: Vec<usize>,
    succ_targets: Vec<usize>,
    id_to_idx: StampMap<usize>,
}

#[derive(Clone, Copy)]
struct CompressedSlotLayout {
    bit_base: usize,
    bit_len: usize,
    byte_size: usize,
    endpoints_start: usize,
    endpoints_len: usize,
}

#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn eliminate_dead_local_stores_cfg(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    local_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
) -> bool {
    let mut scratch = DseScratch::default();
    eliminate_dead_local_stores_cfg_with_scratch(
        function,
        slot_sizes,
        local_slots,
        frame_slot_ptr,
        structural_edge_read_slots,
        const_u64,
        protected_origin_insts,
        &mut scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::selected_rewrites::vector_promotion::cleanup) fn eliminate_dead_local_stores_cfg_with_scratch(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    local_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
    dse_scratch: &mut DseScratch,
) -> bool {
    if local_slots.is_empty() || function.blocks.is_empty() {
        return false;
    }
    let slot_ptr = |v: VirtualRegisterId| frame_slot_ptr.get(v.0).copied();
    let const_len = |v: VirtualRegisterId| const_u64.get(v.0).copied();
    let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains(id.0);

    let active_slot_index = &mut dse_scratch.active_slot_index;
    active_slot_index.clear();
    let candidate_slots = &mut dse_scratch.candidate_slots;
    candidate_slots.clear();
    for &s in local_slots {
        let sz = slot_sizes.get(&s).copied().unwrap_or(0);
        if sz > 0 {
            let idx = candidate_slots.len();
            active_slot_index.insert(s, idx);
            candidate_slots.push((s, sz));
        }
    }
    if candidate_slots.is_empty() {
        return false;
    }
    let slot_has_store = &mut dse_scratch.slot_has_store;
    slot_has_store.clear();
    slot_has_store.resize(candidate_slots.len(), false);
    let slot_endpoints_flat = &mut dse_scratch.slot_endpoints_flat;
    slot_endpoints_flat.clear();
    let mut record_interval = |slot_idx: usize, lo: usize, hi: usize| {
        slot_endpoints_flat.push((slot_idx, lo));
        slot_endpoints_flat.push((slot_idx, hi));
    };
    let mut any_store_candidate = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if inst.kind == SelectedInstructionKind::ZeroBytes && inst.operands.len() == 3 {
                if let Some((FrameStorageSlotId::Local(s), off)) =
                    slot_ptr(inst.operands[0].virtual_register)
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                    && let Some(len) = const_len(inst.operands[1].virtual_register)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let start = off as usize;
                    if len > 0 && start.checked_add(len).is_some_and(|end| end <= sz) {
                        slot_has_store[slot_idx] = true;
                        any_store_candidate = true;
                        record_interval(slot_idx, start, start + len);
                    }
                }
                continue;
            }
            if let Some((slot, writes, byte_offset, width)) = direct_frame_access(&inst.kind) {
                if let FrameStorageSlotId::Local(s) = slot
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let off = byte_offset as usize;
                    if let Some(end) = off.checked_add(width)
                        && end <= sz
                    {
                        if writes {
                            slot_has_store[slot_idx] = true;
                            any_store_candidate = true;
                        }
                        record_interval(slot_idx, off, end);
                    }
                }
                continue;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .first()
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    if let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                        && let Some(end) = total_off.checked_add(width)
                        && end <= sz
                    {
                        if writes {
                            slot_has_store[slot_idx] = true;
                            any_store_candidate = true;
                        }
                        record_interval(slot_idx, total_off, end);
                    }
                }
                continue;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .get(spec.in_count)
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let total_off = off as usize;
                    let w = spec.out_bytes as usize;
                    if let Some(end) = total_off.checked_add(w)
                        && end <= sz
                    {
                        record_interval(slot_idx, total_off, end);
                    }
                }
                for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                    if let Some((FrameStorageSlotId::Local(s), off)) = inst
                        .operands
                        .get(i)
                        .and_then(|o| slot_ptr(o.virtual_register))
                        && let Some(&slot_idx) = active_slot_index.get(&s)
                    {
                        let sz = candidate_slots[slot_idx].1;
                        let total_off = off as usize;
                        let w = width as usize;
                        if let Some(end) = total_off.checked_add(w)
                            && end <= sz
                        {
                            record_interval(slot_idx, total_off, end);
                        }
                    }
                }
            }
        }
    }
    if !any_store_candidate {
        return false;
    }

    for (slot_idx, &(_, sz)) in candidate_slots.iter().enumerate() {
        if slot_has_store[slot_idx] {
            slot_endpoints_flat.push((slot_idx, 0));
            slot_endpoints_flat.push((slot_idx, sz));
        }
    }
    slot_endpoints_flat.sort_unstable();
    slot_endpoints_flat.dedup();

    let slot_base = &mut dse_scratch.slot_base;
    slot_base.clear();
    let flat_endpoints = &mut dse_scratch.flat_endpoints;
    flat_endpoints.clear();
    let mut total_bits = 0usize;
    let mut cursor = 0usize;
    while cursor < slot_endpoints_flat.len() {
        let slot_idx = slot_endpoints_flat[cursor].0;
        let endpoints_start = flat_endpoints.len();
        while cursor < slot_endpoints_flat.len() && slot_endpoints_flat[cursor].0 == slot_idx {
            flat_endpoints.push(slot_endpoints_flat[cursor].1);
            cursor += 1;
        }
        if !slot_has_store[slot_idx] {
            flat_endpoints.truncate(endpoints_start);
            continue;
        }
        let (s, sz) = candidate_slots[slot_idx];
        let endpoints_len = flat_endpoints.len() - endpoints_start;
        let bit_len = endpoints_len.saturating_sub(1);
        if bit_len == 0 {
            flat_endpoints.truncate(endpoints_start);
            continue;
        }
        slot_base.insert(
            s,
            CompressedSlotLayout {
                bit_base: total_bits,
                bit_len,
                byte_size: sz,
                endpoints_start,
                endpoints_len,
            },
        );
        total_bits += bit_len;
    }
    if total_bits == 0 {
        return false;
    }

    let bit_range_for = |layout: CompressedSlotLayout, lo: usize, hi: usize| -> (usize, usize) {
        if lo == 0 && hi == layout.byte_size {
            return (layout.bit_base, layout.bit_base + layout.bit_len);
        }
        let eps =
            &flat_endpoints[layout.endpoints_start..layout.endpoints_start + layout.endpoints_len];
        let lo_idx = eps
            .binary_search(&lo)
            .expect("recorded interval start endpoint");
        let hi_idx = eps
            .binary_search(&hi)
            .expect("recorded interval end endpoint");
        (layout.bit_base + lo_idx, layout.bit_base + hi_idx)
    };

    let n = function.blocks.len();
    let words = total_bits.div_ceil(64);
    let succ_offsets = &mut dse_scratch.succ_offsets;
    succ_offsets.clear();
    let succ_targets = &mut dse_scratch.succ_targets;
    succ_targets.clear();
    if n == 1 {
        let single_id = function.blocks[0].id;
        succ_offsets.push(0);
        for e in terminator_successors(&function.blocks[0].terminator) {
            if e.block == single_id {
                succ_targets.push(0);
            }
        }
        succ_offsets.push(succ_targets.len());
    } else {
        let id_to_idx = &mut dse_scratch.id_to_idx;
        id_to_idx.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            id_to_idx.insert(b.id.0, i);
        }
        // Flat CSR successor indices (2 Vecs instead of `n` heap Vecs).
        for b in &function.blocks {
            succ_offsets.push(succ_targets.len());
            for e in terminator_successors(&b.terminator) {
                if let Some(&target) = id_to_idx.get(e.block.0) {
                    succ_targets.push(target);
                }
            }
        }
        succ_offsets.push(succ_targets.len());
    }

    let zero_bytes_range =
        |inst: &SelectedInstruction| -> Option<(LocalStorageSlotId, usize, usize)> {
            if inst.kind != SelectedInstructionKind::ZeroBytes || inst.operands.len() != 3 {
                return None;
            }
            let (FrameStorageSlotId::Local(s), off) = slot_ptr(inst.operands[0].virtual_register)?
            else {
                return None;
            };
            let layout = *slot_base.get(&s)?;
            let len = const_len(inst.operands[1].virtual_register)?;
            let start = off as usize;
            (len > 0
                && start
                    .checked_add(len)
                    .is_some_and(|end| end <= layout.byte_size))
            .then_some((s, start, len))
        };

    // Applies an instruction's backward byte effect to `gen` and optionally
    // `not_kill` (`Some` during one-time per-block summarization; `None` during
    // the final per-block dead-store walk over `cur`).
    let apply_inst_backward_bits =
        |inst: &SelectedInstruction, gen_bits: &mut [u64], mut not_kill: Option<&mut [u64]>| {
            let mut apply_bit_range = |bit_lo: usize, bit_hi: usize, is_live: bool| {
                if is_live {
                    bitset_set_range(gen_bits, bit_lo, bit_hi);
                } else {
                    bitset_clear_range(gen_bits, bit_lo, bit_hi);
                }
                if let Some(nk) = not_kill.as_deref_mut() {
                    bitset_clear_range(nk, bit_lo, bit_hi);
                }
            };
            if let Some((s, off, len)) = zero_bytes_range(inst) {
                let layout = slot_base[&s];
                let (bit_lo, bit_hi) = bit_range_for(layout, off, off + len);
                apply_bit_range(bit_lo, bit_hi, false);
                return;
            }
            if let Some((slot, writes, byte_offset, width)) = direct_frame_access(&inst.kind) {
                if let FrameStorageSlotId::Local(s) = slot
                    && let Some(&layout) = slot_base.get(&s)
                {
                    let off = byte_offset as usize;
                    if let Some(end) = off.checked_add(width)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, off, end);
                        apply_bit_range(bit_lo, bit_hi, !writes);
                    } else {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                return;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .first()
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&layout) = slot_base.get(&s)
                {
                    if let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                        && let Some(end) = total_off.checked_add(width)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                        apply_bit_range(bit_lo, bit_hi, !writes);
                    } else {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                for op in inst.operands.iter().skip(1) {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some((FrameStorageSlotId::Local(s), _)) =
                            slot_ptr(op.virtual_register)
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                return;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .get(spec.in_count)
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&layout) = slot_base.get(&s)
                {
                    let total_off = off as usize;
                    let w = spec.out_bytes as usize;
                    if let Some(end) = total_off.checked_add(w)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                        apply_bit_range(bit_lo, bit_hi, false);
                    }
                }
                for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                    if let Some((FrameStorageSlotId::Local(s), off)) = inst
                        .operands
                        .get(i)
                        .and_then(|o| slot_ptr(o.virtual_register))
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        let total_off = off as usize;
                        let w = width as usize;
                        if let Some(end) = total_off.checked_add(w)
                            && end <= layout.byte_size
                        {
                            let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                            apply_bit_range(bit_lo, bit_hi, true);
                        } else {
                            apply_bit_range(
                                layout.bit_base,
                                layout.bit_base + layout.bit_len,
                                true,
                            );
                        }
                    }
                }
                return;
            }
            if !matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
            ) {
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some((FrameStorageSlotId::Local(s), _)) =
                            slot_ptr(op.virtual_register)
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
            }
        };

    let mut live_out = vec![0u64; n * words];
    let mut cur = vec![0u64; words];

    if n == 1 && succ_targets.is_empty() {
        if let Some(read_slots) = structural_edge_read_slots.get(&0) {
            for s in read_slots {
                if let Some(&layout) = slot_base.get(s) {
                    bitset_set_range(
                        &mut live_out,
                        layout.bit_base,
                        layout.bit_base + layout.bit_len,
                    );
                }
            }
        }
    } else {
        // Summarize each block's gen/not-kill bitsets once before the CFG fixpoint.
        let mut block_gen = vec![0u64; n * words];
        let mut block_not_kill = vec![!0u64; n * words];
        let mut block_edge_reads = vec![0u64; n * words];
        for b_idx in 0..n {
            let range = b_idx * words..(b_idx + 1) * words;
            if let Some(read_slots) = structural_edge_read_slots.get(&b_idx) {
                let edge_row = &mut block_edge_reads[range.clone()];
                for s in read_slots {
                    if let Some(&layout) = slot_base.get(s) {
                        bitset_set_range(
                            edge_row,
                            layout.bit_base,
                            layout.bit_base + layout.bit_len,
                        );
                    }
                }
            }
            let gen_row = &mut block_gen[range.clone()];
            let nk_row = &mut block_not_kill[range];
            for inst in function.blocks[b_idx].instructions.iter().rev() {
                apply_inst_backward_bits(inst, gen_row, Some(nk_row));
            }
        }

        let mut live_in = vec![0u64; n * words];
        solve_dead_store_liveness_worklist(
            n,
            words,
            succ_offsets,
            succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
        );
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut obligation_mem_insts = StampSet::new();
    for access in &function.memory_accesses {
        if is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction.0);
        }
    }
    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_ops(function)
    };
    let mut any_removed = false;
    let mut removed: Vec<bool> = Vec::new();
    for b_idx in 0..n {
        if has_settlements && settled_blocks.contains(function.blocks[b_idx].id.0) {
            continue;
        }
        let can_transfer_to_term = !matches!(
            function.blocks[b_idx].terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&function.blocks[b_idx].terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let can_transfer_edges_to_term = can_transfer_to_term
            && matches!(
                function.blocks[b_idx].origin,
                SelectedBlockOrigin::EdgeTransfer { .. }
            )
            && matches!(
                function.blocks[b_idx].terminator,
                SelectedTerminator::Jump { .. }
            );
        let host_pos = if can_transfer_to_term {
            None
        } else {
            function.blocks[b_idx]
                .instructions
                .iter()
                .rposition(|inst| {
                    is_provenance_transfer_host(inst)
                        && inst.kind != SelectedInstructionKind::ZeroBytes
                        && !matches!(
                            direct_frame_access(&inst.kind),
                            Some((FrameStorageSlotId::Local(_), true, ..))
                        )
                        && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                })
        };
        let can_transfer_work = can_transfer_to_term || host_pos.is_some();
        let target_work_claim_ok = if can_transfer_to_term {
            terminator_instruction(&function.blocks[b_idx].terminator)
                .provenance
                .work_settles_only_claimed_sites()
        } else if let Some(h_pos) = host_pos {
            function.blocks[b_idx].instructions[h_pos]
                .provenance
                .work_settles_only_claimed_sites()
        } else {
            false
        };
        let insts = &mut function.blocks[b_idx].instructions;
        let dst_pos = if can_transfer_to_term {
            insts.len()
        } else {
            host_pos.unwrap_or(insts.len())
        };
        cur.copy_from_slice(&live_out[b_idx * words..(b_idx + 1) * words]);
        removed.clear();
        removed.resize(insts.len(), false);

        for (idx, inst) in insts.iter().enumerate().rev() {
            let write_loc = match direct_frame_access(&inst.kind) {
                Some((FrameStorageSlotId::Local(s), true, byte_offset, width))
                    if slot_base.contains_key(&s) =>
                {
                    Some((s, byte_offset as usize, width))
                }
                _ => {
                    if let Some((s, off, len)) = zero_bytes_range(inst) {
                        Some((s, off, len))
                    } else if let Some((true, byte_offset, width)) = pointer_access(&inst.kind)
                        && let Some((FrameStorageSlotId::Local(s), off)) = inst
                            .operands
                            .first()
                            .and_then(|o| slot_ptr(o.virtual_register))
                        && slot_base.contains_key(&s)
                        && let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                    {
                        Some((s, total_off, width))
                    } else {
                        None
                    }
                }
            };
            if let Some((s, off, width)) = write_loc {
                let layout = slot_base[&s];
                if let Some(end) = off.checked_add(width)
                    && end <= layout.byte_size
                {
                    let (bit_lo, bit_hi) = bit_range_for(layout, off, end);
                    let work_ok = inst.provenance.work.is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(insts, idx, dst_pos));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && (inst.provenance.edges.is_empty() || can_transfer_edges_to_term));
                    if !bitset_any_in_range(&cur, bit_lo, bit_hi)
                        && prov_ok
                        && inst.implicit_defs.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, &protected_foreign_ops)
                    {
                        removed[idx] = true;
                        continue;
                    }
                }
            }
            apply_inst_backward_bits(inst, &mut cur, None);
        }

        if removed.iter().any(|&r| r) {
            any_removed = true;
            let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
            let mut keep = Vec::with_capacity(insts.len());
            for (idx, inst) in std::mem::take(insts).into_iter().enumerate() {
                if removed[idx] {
                    if !is_pure_provenance(&inst.provenance) {
                        transferred_provs.push(inst.provenance);
                    }
                } else {
                    keep.push(inst);
                }
            }
            *insts = keep;
            if !transferred_provs.is_empty() {
                if can_transfer_to_term {
                    let tp = term_prov_mut(&mut function.blocks[b_idx].terminator);
                    merge_transfers(tp, transferred_provs);
                } else if let Some(host) = insts
                    .iter_mut()
                    .rev()
                    .find(|inst| is_provenance_transfer_host(inst))
                {
                    merge_transfers(&mut host.provenance, transferred_provs);
                }
            }
        }
    }
    any_removed
}

fn intervals_cover_range(intervals: &[(usize, usize)], start: usize, end: usize) -> bool {
    if start >= end || intervals.is_empty() {
        return false;
    }
    // Allocation-free frontier expansion for small interval sets (backported from cleanup.omg).
    if intervals.len() <= 16 {
        let mut covered = start;
        loop {
            let mut next_covered = covered;
            for &(lo, hi) in intervals {
                if lo <= next_covered && hi > next_covered {
                    next_covered = hi;
                    if next_covered >= end {
                        return true;
                    }
                }
            }
            if next_covered == covered {
                return false;
            }
            covered = next_covered;
        }
    }
    let mut clipped: Vec<(usize, usize)> = intervals
        .iter()
        .filter_map(|&(lo, hi)| {
            if hi <= start || lo >= end {
                None
            } else {
                Some((lo.max(start), hi.min(end)))
            }
        })
        .collect();
    if clipped.is_empty() {
        return false;
    }
    if !clipped.is_sorted() {
        clipped.sort_unstable();
    }
    let mut covered = start;
    for (lo, hi) in clipped {
        if lo > covered {
            return false;
        }
        covered = covered.max(hi);
        if covered >= end {
            return true;
        }
    }
    covered >= end
}

/// Sound, conservative entry-block dead-store elision for local structural/inlined
/// slots (including slots that later escape to a call or return): before a slot's
/// address first escapes in a predecessor-free entry block and before any intervening
/// read, call, or barrier, any store (`ZeroBytes`, `PackedStore128`, `Store`,
/// `Store64`, `PackedStore128Frame`, etc.) whose entire byte range is unconditionally
/// overwritten by subsequent stores in the same entry block is dead and removed.
pub(in crate::selected_rewrites::vector_promotion) fn eliminate_entry_block_dead_zero_init(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
) -> bool {
    if slot_sizes.is_empty() {
        return false;
    }
    let slot_ptr = |v: VirtualRegisterId| frame_slot_ptr.get(v.0).copied();
    let const_len = |v: VirtualRegisterId| const_u64.get(v.0).copied();
    let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains(id.0);
    let Some(entry_idx) = function
        .blocks
        .iter()
        .position(|b| b.id == function.entry_block)
    else {
        return false;
    };
    let entry_id = function.entry_block;
    let entry_block = &function.blocks[entry_idx];
    if entry_block.instructions.is_empty()
        || function
            .boundary_settlements
            .iter()
            .any(|s| s.block == entry_id)
    {
        return false;
    }
    // Fast entry-block pre-check: this pass can only delete a write in the
    // entry block that is overwritten by a later write in the same entry block
    // to the same `Structural` or `Inlined` local slot. If the entry block does
    // not even contain at least two candidate writes to such slots, skip all
    // whole-function scans and `memory_accesses` indexing.
    let local_slot_of = |slot: FrameStorageSlotId| match slot {
        FrameStorageSlotId::Local(s) => Some(s),
        FrameStorageSlotId::ActivationBase
        | FrameStorageSlotId::Incoming { .. }
        | FrameStorageSlotId::Outgoing(_) => None,
    };
    let mut entry_candidate_writes = 0usize;
    for inst in &entry_block.instructions {
        let local_slot = if inst.kind == SelectedInstructionKind::ZeroBytes
            && inst.operands.len() == 3
        {
            slot_ptr(inst.operands[0].virtual_register).and_then(|(slot, _)| local_slot_of(slot))
        } else if inst.kind == SelectedInstructionKind::CopyBytes && inst.operands.len() == 5 {
            slot_ptr(inst.operands[1].virtual_register).and_then(|(slot, _)| local_slot_of(slot))
        } else if let Some((FrameStorageSlotId::Local(s), true, _, _)) =
            direct_frame_access(&inst.kind)
        {
            Some(s)
        } else if pointer_access(&inst.kind).is_some_and(|(writes, _, _)| writes) {
            inst.operands
                .first()
                .and_then(|o| slot_ptr(o.virtual_register))
                .and_then(|(slot, _)| local_slot_of(slot))
        } else {
            None
        };
        if let Some(s) = local_slot
            && matches!(
                s,
                LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
            )
            && slot_sizes.get(&s).copied().unwrap_or(0) > 0
        {
            entry_candidate_writes += 1;
            if entry_candidate_writes >= 2 {
                break;
            }
        }
    }
    if entry_candidate_writes < 2 {
        return false;
    }
    let entry_has_preds = function.blocks.iter().any(|b| {
        terminator_successors(&b.terminator)
            .into_iter()
            .any(|e| e.block == entry_id)
    });
    if entry_has_preds {
        return false;
    }

    let mut forbidden_slots: FlatSet<LocalStorageSlotId> = FlatSet::new();
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            forbidden_slots.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
        }
    }
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            for r in [register, vreg.id] {
                if let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(r) {
                    forbidden_slots.insert(s);
                }
            }
        }
    }
    // Reject slots that have any malformed/multi-def `FrameAddress` derivation.
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s),
                ..
            } = inst.kind
                && (inst.operands.len() != 1
                    || is_multi_def(inst.operands[0].virtual_register)
                    || slot_ptr(inst.operands[0].virtual_register).is_none())
            {
                forbidden_slots.insert(s);
            }
        }
    }

    let entry_block = &function.blocks[entry_idx];
    let inst_count = entry_block.instructions.len();
    let is_candidate_slot = |s: LocalStorageSlotId| -> bool {
        matches!(
            s,
            LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
        ) && !forbidden_slots.contains(&s)
            && slot_sizes.get(&s).copied().unwrap_or(0) > 0
    };

    let mut entry_inst_ids = StampSet::new();
    for inst in &entry_block.instructions {
        entry_inst_ids.insert(inst.id.0);
    }
    let mut obligation_mem_insts = StampSet::new();
    let mut entry_local_access_slots: FlatMap<SelectedInstructionId, Vec<LocalStorageSlotId>> =
        FlatMap::new();
    for access in &function.memory_accesses {
        if !entry_inst_ids.contains(access.instruction.0) {
            continue;
        }
        if is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction.0);
        }
        if let SelectedMemoryAccessRole::ReadLocal { slot }
        | SelectedMemoryAccessRole::WriteLocal { slot } = access.role
        {
            entry_local_access_slots
                .entry(access.instruction)
                .or_default()
                .push(slot);
        }
    }
    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_ops(function)
    };

    // Forward scan in the entry block to find each slot's earliest escape point.
    let mut first_escape: SlotMap<usize> = SlotMap::new();
    for (i_pos, inst) in entry_block.instructions.iter().enumerate() {
        let mut is_recognized_entry_access = matches!(
            inst.kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(_),
                ..
            }
        );
        if let Some((FrameStorageSlotId::Local(s), _, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            let in_bounds = slot_sizes.get(&s).copied().is_some_and(|sz| {
                (byte_offset as usize)
                    .checked_add(width)
                    .is_some_and(|end| end <= sz)
            });
            if in_bounds {
                is_recognized_entry_access = true;
            } else {
                first_escape.entry(s).or_insert(i_pos);
            }
        } else if let Some(s) = inst.kind.local_slot()
            && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        {
            first_escape.entry(s).or_insert(i_pos);
        }
        let is_tracked_addr_copy = matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
        ) && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
            && inst.operands[0].tied_to.is_none()
            && inst.operands[1].tied_to.is_none()
            && !inst.operands[0].early_clobber
            && !inst.operands[1].early_clobber
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && slot_ptr(inst.operands[1].virtual_register).is_some();
        let is_safe_copy_bytes = inst.kind == SelectedInstructionKind::CopyBytes
            && inst.operands.len() == 5
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Use;
        let is_safe_zero_bytes = inst.kind == SelectedInstructionKind::ZeroBytes
            && inst.operands.len() == 3
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Def
            && !inst.operands.iter().any(|op| op.early_clobber)
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && slot_ptr(inst.operands[0].virtual_register).is_some_and(|(slot, off)| {
                let FrameStorageSlotId::Local(s) = slot else {
                    return false;
                };
                const_len(inst.operands[1].virtual_register).is_some_and(|len| {
                    len > 0
                        && (off as usize)
                            .checked_add(len)
                            .is_some_and(|end| end <= slot_sizes.get(&s).copied().unwrap_or(0))
                })
            });
        let is_safe_ptr_access = pointer_access(&inst.kind).is_some_and(|(writes, off, width)| {
            let expected_op1 = if writes {
                RegisterOperandAccess::Use
            } else {
                RegisterOperandAccess::Def
            };
            inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == expected_op1
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && slot_ptr(inst.operands[0].virtual_register).is_some_and(|(slot, base_off)| {
                    let FrameStorageSlotId::Local(s) = slot else {
                        return false;
                    };
                    (base_off as usize)
                        .checked_add(off as usize)
                        .and_then(|start| start.checked_add(width))
                        .is_some_and(|end| end <= slot_sizes.get(&s).copied().unwrap_or(0))
                })
        });
        if is_safe_copy_bytes || is_safe_zero_bytes || is_safe_ptr_access {
            is_recognized_entry_access = true;
        }
        if !is_recognized_entry_access && let Some(slots) = entry_local_access_slots.get(&inst.id) {
            for &s in slots {
                first_escape.entry(s).or_insert(i_pos);
            }
        }
        for (op_pos, op) in inst.operands.iter().enumerate() {
            if matches!(op.access, RegisterOperandAccess::Def) {
                continue;
            }
            let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(op.virtual_register) else {
                continue;
            };
            let safe_pos = if is_tracked_addr_copy {
                op_pos == 0
            } else if is_safe_copy_bytes {
                op_pos == 0 || op_pos == 1
            } else {
                (is_safe_zero_bytes || is_safe_ptr_access) && op_pos == 0
            };
            if !safe_pos {
                first_escape.entry(s).or_insert(i_pos);
            }
        }
    }

    let can_transfer_to_term = !matches!(
        entry_block.terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
    ) && !terminator_successors(&entry_block.terminator)
        .iter()
        .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
    let host_pos = if can_transfer_to_term {
        None
    } else {
        entry_block.instructions.iter().position(|inst| {
            is_provenance_transfer_host(inst)
                && matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        })
    };
    let can_transfer_work = can_transfer_to_term || host_pos.is_some();
    let dst_pos = if can_transfer_to_term {
        inst_count
    } else {
        host_pos.unwrap_or(inst_count)
    };
    let target_work_claim_ok = if can_transfer_to_term {
        terminator_instruction(&entry_block.terminator)
            .provenance
            .work_settles_only_claimed_sites()
    } else if let Some(h_pos) = host_pos {
        entry_block.instructions[h_pos]
            .provenance
            .work_settles_only_claimed_sites()
    } else {
        false
    };

    let mut overwritten: SlotMap<Vec<(usize, usize)>> = SlotMap::new();
    let mut removed = vec![false; inst_count];

    for (i_pos, inst) in entry_block.instructions.iter().enumerate().rev() {
        if inst.kind.effect().call_or_barrier {
            overwritten.clear();
            continue;
        }
        if inst.kind == SelectedInstructionKind::CopyBytes
            && inst.operands.len() == 5
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Use
        {
            let src_slot = slot_ptr(inst.operands[0].virtual_register);
            let dst_slot = slot_ptr(inst.operands[1].virtual_register);
            if let Some((FrameStorageSlotId::Local(s_src), _)) = src_slot {
                overwritten.remove(&s_src);
            }
            if let Some((FrameStorageSlotId::Local(s_dst), dst_off)) = dst_slot
                && src_slot.map(|(slot, _)| slot) != Some(FrameStorageSlotId::Local(s_dst))
                && is_candidate_slot(s_dst)
                && i_pos < first_escape.get(&s_dst).copied().unwrap_or(inst_count)
                && let Some(len) = const_len(inst.operands[2].virtual_register)
                && len > 0
                && let Some(end) = (dst_off as usize).checked_add(len)
                && end <= slot_sizes[&s_dst]
            {
                overwritten
                    .entry(s_dst)
                    .or_default()
                    .push((dst_off as usize, end));
            }
            continue;
        }

        // Direct frame access (read or write).
        if let Some((FrameStorageSlotId::Local(s), writes, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            if is_candidate_slot(s) && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count) {
                let start = byte_offset as usize;
                let end = start.saturating_add(width);
                if end <= slot_sizes[&s] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&s) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else {
                        let covered = overwritten
                            .get(&s)
                            .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                        let work_ok = inst.provenance.work.is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    dst_pos,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, &protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.entry(s).or_default().push((start, end));
                    }
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Pointer-based load/store access.
        if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
            if let Some((FrameStorageSlotId::Local(s), off)) = inst
                .operands
                .first()
                .and_then(|o| slot_ptr(o.virtual_register))
                && is_candidate_slot(s)
                && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count)
            {
                let start = (off as usize).saturating_add(byte_offset as usize);
                let end = start.saturating_add(width);
                if end <= slot_sizes[&s] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&s) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else {
                        let covered = overwritten
                            .get(&s)
                            .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                        let work_ok = inst.provenance.work.is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    dst_pos,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, &protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.entry(s).or_default().push((start, end));
                    }
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Constant-size `ZeroBytes`.
        if inst.kind == SelectedInstructionKind::ZeroBytes && inst.operands.len() == 3 {
            if let Some((FrameStorageSlotId::Local(s), off)) =
                slot_ptr(inst.operands[0].virtual_register)
                && is_candidate_slot(s)
                && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count)
            {
                if let Some(len) = const_len(inst.operands[1].virtual_register)
                    && len > 0
                    && let Some(end) = (off as usize).checked_add(len)
                    && end <= slot_sizes[&s]
                {
                    let start = off as usize;
                    let covered = overwritten
                        .get(&s)
                        .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                    let work_ok = inst.provenance.work.is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(
                                &entry_block.instructions,
                                i_pos,
                                dst_pos,
                            ));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.edges.is_empty());
                    if covered
                        && prov_ok
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, &protected_foreign_ops)
                    {
                        removed[i_pos] = true;
                        continue;
                    }
                    overwritten.entry(s).or_default().push((start, end));
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Any other instruction touching a local pointer conservatively clears that slot
        // unless it is a tracked address copy or FrameAddress.
        let is_tracked_addr_copy = matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
        ) && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && slot_ptr(inst.operands[1].virtual_register).is_some();
        if !is_tracked_addr_copy
            && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(op.virtual_register)
                {
                    overwritten.remove(&s);
                }
            }
        }
    }

    if !removed.iter().any(|&r| r) {
        return false;
    }

    let insts = &mut function.blocks[entry_idx].instructions;
    let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
    let mut keep = Vec::with_capacity(insts.len());
    for (idx, inst) in std::mem::take(insts).into_iter().enumerate() {
        if removed[idx] {
            if !is_pure_provenance(&inst.provenance) {
                transferred_provs.push(inst.provenance);
            }
        } else {
            keep.push(inst);
        }
    }
    *insts = keep;
    if !transferred_provs.is_empty() {
        if can_transfer_to_term {
            let tp = term_prov_mut(&mut function.blocks[entry_idx].terminator);
            merge_transfers(tp, transferred_provs);
        } else if let Some(host) = insts
            .iter_mut()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }))
        {
            merge_transfers(&mut host.provenance, transferred_provs);
        }
    }
    true
}
