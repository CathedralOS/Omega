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
                && let register = inst.operands[0].virtual_register
                && !is_multi_def(register)
                && let Some(constant_value) = integer_value_to_u64(value.into_integer_value())
                && let Ok(len) = usize::try_from(constant_value)
            {
                table.insert(register.0, len);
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
            || words[first_word + 1..last_word]
                .iter()
                .any(|&word| word != 0)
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
    instructions: &[SelectedInstruction],
    source_position: usize,
    destination_position: usize,
) -> bool {
    if source_position == destination_position {
        return true;
    }
    let range = if source_position < destination_position {
        (source_position + 1)..destination_position
    } else {
        destination_position..source_position
    };
    for mid in &instructions[range] {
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
    forbidden_slots: FlatSet<LocalStorageSlotId>,
    entry_inst_ids: StampSet,
    entry_local_access_slots: ScratchRows<SelectedInstructionId, LocalStorageSlotId>,
    first_escape: SlotMap<usize>,
    overwritten: ScratchRows<LocalStorageSlotId, (usize, usize)>,
    clipped: ScratchArena<(usize, usize)>,
    candidate_slots: ScratchArena<CompressedSlotLayout>,
    effects: ScratchArena<SlotEffect>,
    block_effects: ScratchArena<BlockEffects>,
    slot_has_store: ScratchArena<bool>,
    slot_endpoints_flat: ScratchArena<(usize, usize)>,
    succ_offsets: ScratchArena<usize>,
    succ_targets: ScratchArena<usize>,
    removed: ScratchArena<bool>,
    transferred_provs: ScratchArena<SelectedInstructionProvenance>,
    protected_foreign_ops: ScratchArena<semantic_vocabulary::OperationId>,
    protected_foreign_return_insts: ScratchArena<SelectedInstructionId>,
    live_in: ScratchArena<u64>,
    live_out: ScratchArena<u64>,
    block_gen: ScratchArena<u64>,
    block_not_kill: ScratchArena<u64>,
    block_edge_reads: ScratchArena<u64>,
    current_bits: ScratchArena<u64>,

    settled_blocks: StampSet,
    obligation_mem_insts: StampSet,
    worklist: analysis::liveness::DeadStoreWorklist,
    active_slot_index: SlotMap<usize>,
    id_to_idx: StampMap<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotAccess {
    Read,
    Write,
    RemovableWrite,
}

#[derive(Clone, Copy)]
struct SlotEffect {
    slot: usize,
    instruction: usize,
    // Byte endpoints during discovery, compressed bit endpoints after layout.
    start: usize,
    end: usize,
    access: SlotAccess,
}

impl SlotEffect {
    fn apply(&self, live: &mut [u64]) {
        match self.access {
            SlotAccess::Read => bitset_set_range(live, self.start, self.end),
            SlotAccess::Write | SlotAccess::RemovableWrite => {
                bitset_clear_range(live, self.start, self.end);
            }
        }
    }
}

struct BlockEffects {
    start: usize,
    end: usize,
    has_store: bool,
}

#[derive(Clone, Copy, Default)]
struct CompressedSlotLayout {
    bit_base: usize,
    bit_len: usize,
    byte_size: usize,
    endpoints_start: usize,
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) struct DseFacts<'a> {
    pub(in crate::selected_rewrites::vector_promotion::cleanup) slot_sizes: &'a SlotMap<usize>,
    pub(in crate::selected_rewrites::vector_promotion::cleanup) local_slots:
        &'a FlatSet<LocalStorageSlotId>,
    pub(in crate::selected_rewrites::vector_promotion::cleanup) frame_slot_ptr:
        &'a StampMap<(FrameStorageSlotId, u32)>,
    pub(in crate::selected_rewrites::vector_promotion::cleanup) structural_edge_read_slots:
        &'a FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    pub(in crate::selected_rewrites::vector_promotion::cleanup) const_u64: &'a StampMap<usize>,
    pub(in crate::selected_rewrites::vector_promotion::cleanup) protected_origin_insts:
        &'a StampMap<usize>,
}

#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn eliminate_dead_local_stores_cfg(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    local_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampMap<usize>,
) -> bool {
    DseScratch::default().eliminate_dead_local_stores(
        function,
        DseFacts {
            slot_sizes,
            local_slots,
            frame_slot_ptr,
            structural_edge_read_slots,
            const_u64,
            protected_origin_insts,
        },
    )
}

impl DseScratch {
    pub(in crate::selected_rewrites::vector_promotion::cleanup) fn eliminate_dead_local_stores(
        &mut self,
        function: &mut SelectedFunction,
        facts: DseFacts<'_>,
    ) -> bool {
        let dse_scratch = self;
        let DseFacts {
            slot_sizes,
            local_slots,
            frame_slot_ptr,
            structural_edge_read_slots,
            const_u64,
            protected_origin_insts,
        } = facts;
        if local_slots.is_empty() || function.blocks.is_empty() {
            return false;
        }
        let slot_ptr = |register: VirtualRegisterId| frame_slot_ptr.get(register.0).copied();
        let const_len = |register: VirtualRegisterId| const_u64.get(register.0).copied();
        let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains_key(id.0);

        let active_slot_index = &mut dse_scratch.active_slot_index;
        active_slot_index.clear();
        let candidate_slots = dse_scratch.candidate_slots.reset();
        for &slot in local_slots {
            let slot_size = slot_sizes.get(&slot).copied().unwrap_or(0);
            if slot_size > 0 {
                let slot_index = candidate_slots.len();
                active_slot_index.insert(slot, slot_index);
                candidate_slots.push(CompressedSlotLayout {
                    byte_size: slot_size,
                    ..CompressedSlotLayout::default()
                });
            }
        }
        if candidate_slots.is_empty() {
            return false;
        }
        let slot_has_store = dse_scratch
            .slot_has_store
            .filled(candidate_slots.len(), false);
        let slot_endpoints_flat = dse_scratch.slot_endpoints_flat.reset();
        let effects = dse_scratch.effects.reset();
        let block_effects = dse_scratch.block_effects.reset();
        let local_index = |slot| match slot {
            FrameStorageSlotId::Local(local) => active_slot_index.get(&local).copied(),
            FrameStorageSlotId::Incoming { .. }
            | FrameStorageSlotId::Outgoing(_)
            | FrameStorageSlotId::ActivationBase => None,
        };
        let pointer = |operand: &SelectedOperand| {
            let (slot, offset) = slot_ptr(operand.virtual_register)?;
            Some((local_index(slot)?, offset as usize))
        };
        let interval = |slot: usize, start: usize, width: usize| {
            let end = start.checked_add(width)?;
            (end <= candidate_slots[slot].byte_size).then_some((start, end))
        };

        // Record effects in backward execution order, including the order
        // within one instruction: kill its output before reading its inputs.
        for block in &function.blocks {
            let start = effects.len();
            let mut has_store = false;
            for (instruction, inst) in block.instructions.iter().enumerate().rev() {
                let mut record =
                    |slot: usize, range: Option<(usize, usize)>, access: SlotAccess| {
                        let size = candidate_slots[slot].byte_size;
                        // An unknown access conservatively observes the whole slot.
                        let (start, end, access) = match range {
                            Some((start, end)) => (start, end, access),
                            None => (0, size, SlotAccess::Read),
                        };
                        if access == SlotAccess::RemovableWrite {
                            has_store = true;
                            slot_has_store[slot] = true;
                        }
                        if start != 0 && start != size {
                            slot_endpoints_flat.push((slot, start));
                        }
                        if end != 0 && end != size {
                            slot_endpoints_flat.push((slot, end));
                        }
                        effects.push(SlotEffect {
                            slot,
                            instruction,
                            start,
                            end,
                            access,
                        });
                    };
                if inst.kind == SelectedInstructionKind::ZeroBytes
                    && inst.operands.len() == 3
                    && let Some((slot, offset)) = pointer(&inst.operands[0])
                    && let Some(len) = const_len(inst.operands[1].virtual_register)
                    && len != 0
                    && let Some(range) = interval(slot, offset, len)
                {
                    record(slot, Some(range), SlotAccess::RemovableWrite);
                    continue;
                }
                if let Some((slot, writes, offset, width)) = direct_frame_access(&inst.kind) {
                    if let Some(slot) = local_index(slot) {
                        let access = if writes {
                            SlotAccess::RemovableWrite
                        } else {
                            SlotAccess::Read
                        };
                        record(slot, interval(slot, offset as usize, width), access);
                    }
                    continue;
                }
                let first_input = if let Some((writes, offset, width)) = pointer_access(&inst.kind)
                {
                    if let Some((slot, base)) = inst.operands.first().and_then(pointer) {
                        let range = base
                            .checked_add(offset as usize)
                            .and_then(|start| interval(slot, start, width));
                        let access = if !writes {
                            SlotAccess::Read
                        } else if is_streaming_store(&inst.kind) {
                            SlotAccess::Write
                        } else {
                            SlotAccess::RemovableWrite
                        };
                        record(slot, range, access);
                    }
                    1
                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                    // A packed output never makes this instruction removable.
                    // Without an exact range it cannot kill any live bytes.
                    if let Some((slot, offset)) = inst.operands.get(spec.in_count).and_then(pointer)
                        && let Some(range) = interval(slot, offset, spec.out_bytes as usize)
                    {
                        record(slot, Some(range), SlotAccess::Write);
                    }
                    for (operand, &width) in inst
                        .operands
                        .iter()
                        .zip(spec.in_widths.iter().take(spec.in_count))
                    {
                        if let Some((slot, offset)) = pointer(operand) {
                            record(
                                slot,
                                interval(slot, offset, width as usize),
                                SlotAccess::Read,
                            );
                        }
                    }
                    continue;
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                        | SelectedInstructionKind::FrameAddress { .. }
                ) {
                    continue;
                } else {
                    0
                };
                // Additional pointer-valued inputs (and nonconstant zeroing)
                // can observe the entire slot even if a primary write is known.
                for operand in inst.operands.iter().skip(first_input) {
                    if operand.access.reads()
                        && let Some((slot, _)) = pointer(operand)
                    {
                        record(slot, None, SlotAccess::Read);
                    }
                }
            }
            block_effects.push(BlockEffects {
                start,
                end: effects.len(),
                has_store,
            });
        }
        if !block_effects.iter().any(|block| block.has_store) {
            return false;
        }

        for (slot, layout) in candidate_slots.iter().enumerate() {
            if slot_has_store[slot] {
                slot_endpoints_flat.push((slot, 0));
                slot_endpoints_flat.push((slot, layout.byte_size));
            }
        }
        slot_endpoints_flat.sort_unstable();
        slot_endpoints_flat.dedup();

        let mut total_bits = 0usize;
        let mut endpoints_start = 0;
        for endpoints in slot_endpoints_flat.chunk_by(|left, right| left.0 == right.0) {
            let slot = endpoints[0].0;
            if slot_has_store[slot] {
                // Every candidate has distinct endpoints at zero and byte_size.
                let layout = &mut candidate_slots[slot];
                layout.endpoints_start = endpoints_start;
                layout.bit_base = total_bits;
                layout.bit_len = endpoints.len() - 1;
                total_bits += layout.bit_len;
            }
            endpoints_start += endpoints.len();
        }

        let bit_range_for =
            |layout: CompressedSlotLayout, lower: usize, upper: usize| -> (usize, usize) {
                if lower == 0 && upper == layout.byte_size {
                    return (layout.bit_base, layout.bit_base + layout.bit_len);
                }
                let endpoints = &slot_endpoints_flat
                    [layout.endpoints_start..=layout.endpoints_start + layout.bit_len];
                let lo_idx = endpoints
                    .binary_search_by_key(&lower, |&(_, offset)| offset)
                    .expect("recorded interval start endpoint");
                let hi_idx = endpoints
                    .binary_search_by_key(&upper, |&(_, offset)| offset)
                    .expect("recorded interval end endpoint");
                (layout.bit_base + lo_idx, layout.bit_base + hi_idx)
            };

        let block_count = function.blocks.len();
        let words = total_bits.div_ceil(64);
        let succ_offsets = dse_scratch.succ_offsets.reset();
        succ_offsets.reserve(block_count + 1);
        let succ_targets = dse_scratch.succ_targets.reset();
        if block_count == 1 {
            let single_id = function.blocks[0].id;
            succ_offsets.push(0);
            for edge in terminator_successors(&function.blocks[0].terminator) {
                if edge.block == single_id {
                    succ_targets.push(0);
                }
            }
            succ_offsets.push(succ_targets.len());
        } else {
            let id_to_index = &mut dse_scratch.id_to_idx;
            id_to_index.clear();
            for (block_index, block) in function.blocks.iter().enumerate() {
                id_to_index.insert(block.id.0, block_index);
            }
            // Flat CSR successor indices (2 Vecs instead of `n` heap Vecs).
            for block in &function.blocks {
                succ_offsets.push(succ_targets.len());
                for edge in terminator_successors(&block.terminator) {
                    if let Some(&target) = id_to_index.get(edge.block.0) {
                        succ_targets.push(target);
                    }
                }
            }
            succ_offsets.push(succ_targets.len());
        }

        // Compact away slots with no removable writes. All subsequent walks
        // use the same compressed ranges, without repeating address analysis.
        let mut kept = 0;
        for block in block_effects.iter_mut() {
            let input = block.start..block.end;
            block.start = kept;
            for index in input {
                let mut effect = effects[index];
                let layout = candidate_slots[effect.slot];
                if layout.bit_len == 0 {
                    continue;
                }
                (effect.start, effect.end) = bit_range_for(layout, effect.start, effect.end);
                effects[kept] = effect;
                kept += 1;
            }
            block.end = kept;
        }
        effects.truncate(kept);

        let mark_edge_reads = |block: usize, bits: &mut [u64]| {
            if let Some(read_slots) = structural_edge_read_slots.get(&block) {
                for slot in read_slots {
                    if let Some(&index) = active_slot_index.get(slot) {
                        let layout = candidate_slots[index];
                        bitset_set_range(bits, layout.bit_base, layout.bit_base + layout.bit_len);
                    }
                }
            }
        };
        let live_out = dse_scratch.live_out.filled(block_count * words, 0u64);
        let current_bits = dse_scratch.current_bits.filled(words, 0u64);

        if block_count == 1 && succ_targets.is_empty() {
            mark_edge_reads(0, live_out);
        } else {
            // Summarize each block's gen/not-kill bitsets once before the CFG fixpoint.
            let block_gen = dse_scratch.block_gen.filled(block_count * words, 0u64);
            let block_not_kill = dse_scratch
                .block_not_kill
                .filled(block_count * words, !0u64);
            let block_edge_reads = dse_scratch
                .block_edge_reads
                .filled(block_count * words, 0u64);
            for (block_index, block) in block_effects.iter().enumerate() {
                let range = block_index * words..(block_index + 1) * words;
                mark_edge_reads(block_index, &mut block_edge_reads[range.clone()]);
                let gen_row = &mut block_gen[range.clone()];
                let not_kill = &mut block_not_kill[range];
                for effect in &effects[block.start..block.end] {
                    effect.apply(gen_row);
                    bitset_clear_range(not_kill, effect.start, effect.end);
                }
            }

            let live_in = dse_scratch.live_in.filled(block_count * words, 0u64);
            solve_dead_store_liveness_worklist(
                block_count,
                words,
                succ_offsets,
                succ_targets,
                block_edge_reads,
                block_gen,
                block_not_kill,
                live_in,
                live_out,
                current_bits,
                &mut dse_scratch.worklist,
            );
        }

        let settled_blocks = &mut dse_scratch.settled_blocks;
        let has_settlements = collect_settled_blocks_into(function, settled_blocks);
        let obligation_mem_insts = &mut dse_scratch.obligation_mem_insts;
        obligation_mem_insts.clear();
        for access in &function.memory_accesses {
            if is_obligation_memory_role(&access.role) {
                obligation_mem_insts.insert(access.instruction.0);
            }
        }
        let protected_foreign_ops = dse_scratch.protected_foreign_ops.reset();
        let protected_foreign_return_insts = dse_scratch.protected_foreign_return_insts.reset();
        if !function.normalized_foreign_calls.is_empty() {
            collect_protected_foreign_ops_into(function, protected_foreign_ops);
            collect_foreign_transport_into(function, protected_foreign_return_insts);
        }
        let mut any_removed = false;
        let removed = dse_scratch.removed.reset();
        for (b_idx, block) in block_effects.iter().enumerate() {
            if !block.has_store
                || (has_settlements && settled_blocks.contains(function.blocks[b_idx].id.0))
            {
                continue;
            }
            let can_transfer_to_term =
                !matches!(
                    function.blocks[b_idx].terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                ) && !terminator_successors(&function.blocks[b_idx].terminator)
                    .iter()
                    .any(|successor| {
                        matches!(
                            successor.role,
                            SelectedSuccessorRole::OperationContinuation { .. }
                        )
                    });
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
                        is_provenance_transfer_host(
                            inst,
                            protected_foreign_ops,
                            protected_foreign_return_insts,
                        ) && inst.kind != SelectedInstructionKind::ZeroBytes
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
            let instructions = &function.blocks[b_idx].instructions;
            let destination_position = if can_transfer_to_term {
                instructions.len()
            } else {
                host_pos.unwrap_or(instructions.len())
            };
            current_bits.copy_from_slice(&live_out[b_idx * words..(b_idx + 1) * words]);
            removed.clear();
            let mut last_removed = None;
            for effect in &effects[block.start..block.end] {
                let instruction_index = effect.instruction;
                // A removed pointer store also loses all its pointer-valued
                // input reads. Those immediately follow the write in this list.
                if last_removed == Some(instruction_index) {
                    continue;
                }
                if effect.access == SlotAccess::RemovableWrite
                    && !bitset_any_in_range(current_bits, effect.start, effect.end)
                {
                    let inst = &instructions[instruction_index];
                    let work_ok = inst.provenance.work_slice().is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(
                                instructions,
                                instruction_index,
                                destination_position,
                            ));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && (inst.provenance.edges_slice().is_empty()
                                || can_transfer_edges_to_term));
                    if prov_ok
                        && inst.implicit_defs.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        if removed.is_empty() {
                            removed.resize(instructions.len(), false);
                        }
                        removed[instruction_index] = true;
                        last_removed = Some(instruction_index);
                        continue;
                    }
                }
                effect.apply(current_bits);
            }

            if !removed.is_empty() {
                any_removed = true;
                let instructions = &mut function.blocks[b_idx].instructions;
                let transferred_provs = dse_scratch.transferred_provs.reset();
                retain_live_instructions(instructions, removed, transferred_provs);
                if !transferred_provs.is_empty() {
                    if can_transfer_to_term {
                        let tp = term_prov_mut(&mut function.blocks[b_idx].terminator);
                        merge_transfers(tp, transferred_provs.drain(..));
                    } else if let Some(host) = instructions.iter_mut().rev().find(|inst| {
                        is_provenance_transfer_host(
                            inst,
                            protected_foreign_ops,
                            protected_foreign_return_insts,
                        )
                    }) {
                        merge_transfers(&mut host.provenance, transferred_provs.drain(..));
                    }
                }
            }
        }
        any_removed
    }
}

fn retain_live_instructions(
    instructions: &mut Vec<SelectedInstruction>,
    removed: &[bool],
    transferred_provs: &mut Vec<SelectedInstructionProvenance>,
) {
    debug_assert_eq!(instructions.len(), removed.len());
    let mut decisions = removed.iter();
    instructions.retain_mut(|instruction| {
        let remove = *decisions
            .next()
            .expect("removal decision for every instruction");
        if remove && !is_pure_provenance(&instruction.provenance) {
            transferred_provs.push(std::mem::take(&mut instruction.provenance));
        }
        !remove
    });
}

fn intervals_cover_range(
    clipped: &mut ScratchArena<(usize, usize)>,
    intervals: &[(usize, usize)],
    start: usize,
    end: usize,
) -> bool {
    if start >= end || intervals.is_empty() {
        return false;
    }
    // Allocation-free frontier expansion for small interval sets (backported from cleanup.omg).
    if intervals.len() <= 16 {
        let mut covered = start;
        loop {
            let mut next_covered = covered;
            for &(lower, upper) in intervals {
                if lower <= next_covered && upper > next_covered {
                    next_covered = upper;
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
    let clipped = clipped.reset();
    clipped.extend(intervals.iter().filter_map(|&(lower, upper)| {
        if upper <= start || lower >= end {
            None
        } else {
            Some((lower.max(start), upper.min(end)))
        }
    }));
    if clipped.is_empty() {
        return false;
    }
    if !clipped.is_sorted() {
        clipped.sort_unstable();
    }
    let mut covered = start;
    for &(lower, upper) in clipped.iter() {
        if lower > covered {
            return false;
        }
        covered = covered.max(upper);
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
pub(in crate::selected_rewrites::vector_promotion::cleanup) fn eliminate_entry_block_dead_zero_init(
    scratch: &mut DseScratch,
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    frame_slot_pointer: &StampMap<(FrameStorageSlotId, u32)>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampMap<usize>,
) -> bool {
    if slot_sizes.is_empty() {
        return false;
    }
    let slot_ptr = |register: VirtualRegisterId| frame_slot_pointer.get(register.0).copied();
    let const_len = |register: VirtualRegisterId| const_u64.get(register.0).copied();
    let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains_key(id.0);
    let Some(entry_idx) = function
        .blocks
        .iter()
        .position(|block| block.id == function.entry_block)
    else {
        return false;
    };
    let entry_id = function.entry_block;
    let entry_block = &function.blocks[entry_idx];
    if entry_block.instructions.is_empty()
        || function
            .boundary_settlements
            .iter()
            .any(|settlement| settlement.block == entry_id)
    {
        return false;
    }
    // Fast entry-block pre-check: this pass can only delete a write in the
    // entry block that is overwritten by a later write in the same entry block
    // to the same `Structural` or `Inlined` local slot. If the entry block does
    // not even contain at least two candidate writes to such slots, skip all
    // whole-function scans and `memory_accesses` indexing.
    let local_slot_of = |slot: FrameStorageSlotId| match slot {
        FrameStorageSlotId::Local(slot) => Some(slot),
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
        } else if let Some((FrameStorageSlotId::Local(slot), true, _, _)) =
            direct_frame_access(&inst.kind)
        {
            Some(slot)
        } else if pointer_access(&inst.kind).is_some_and(|(writes, _, _)| writes)
            && !is_streaming_store(&inst.kind)
        {
            inst.operands
                .first()
                .and_then(|operand| slot_ptr(operand.virtual_register))
                .and_then(|(slot, _)| local_slot_of(slot))
        } else {
            None
        };
        if let Some(slot) = local_slot
            && matches!(
                slot,
                LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
            )
            && slot_sizes.get(&slot).copied().unwrap_or(0) > 0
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
    let entry_has_preds = function.blocks.iter().any(|block| {
        terminator_successors(&block.terminator)
            .into_iter()
            .any(|edge| edge.block == entry_id)
    });
    if entry_has_preds {
        return false;
    }

    let forbidden_slots = &mut scratch.forbidden_slots;
    forbidden_slots.clear();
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
    for virtual_register in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = virtual_register.origin {
            for register in [register, virtual_register.id] {
                if let Some((FrameStorageSlotId::Local(slot), _)) = slot_ptr(register) {
                    forbidden_slots.insert(slot);
                }
            }
        }
    }
    // Reject slots that have any malformed/multi-def `FrameAddress` derivation.
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: packed_slot, ..
            } = inst.kind
                && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                && (inst.operands.len() != 1
                    || is_multi_def(inst.operands[0].virtual_register)
                    || slot_ptr(inst.operands[0].virtual_register).is_none())
            {
                forbidden_slots.insert(slot);
            }
        }
    }

    let entry_block = &function.blocks[entry_idx];
    let instruction_count = entry_block.instructions.len();
    let is_candidate_slot = |slot: LocalStorageSlotId| -> bool {
        matches!(
            slot,
            LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
        ) && !forbidden_slots.contains(&slot)
            && slot_sizes.get(&slot).copied().unwrap_or(0) > 0
    };

    let entry_inst_ids = &mut scratch.entry_inst_ids;
    entry_inst_ids.clear();
    for inst in &entry_block.instructions {
        entry_inst_ids.insert(inst.id.0);
    }
    let obligation_mem_insts = &mut scratch.obligation_mem_insts;
    obligation_mem_insts.clear();
    let entry_local_access_slots = &mut scratch.entry_local_access_slots;
    entry_local_access_slots.clear();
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
            entry_local_access_slots.row(access.instruction).push(slot);
        }
    }
    let protected_foreign_ops = scratch.protected_foreign_ops.reset();
    let protected_foreign_return_insts = scratch.protected_foreign_return_insts.reset();
    if !function.normalized_foreign_calls.is_empty() {
        collect_protected_foreign_ops_into(function, protected_foreign_ops);
        collect_foreign_transport_into(function, protected_foreign_return_insts);
    }

    // Forward scan in the entry block to find each slot's earliest escape point.
    let first_escape = &mut scratch.first_escape;
    first_escape.clear();
    for (i_pos, inst) in entry_block.instructions.iter().enumerate() {
        let mut is_recognized_entry_access = matches!(
            inst.kind,
            SelectedInstructionKind::FrameAddress {
                slot,
                ..
            } if matches!(slot.expand(),FrameStorageSlotId::Local(_))
        );
        if let Some((FrameStorageSlotId::Local(slot), _, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            let in_bounds = slot_sizes.get(&slot).copied().is_some_and(|slot_size| {
                (byte_offset as usize)
                    .checked_add(width)
                    .is_some_and(|end| end <= slot_size)
            });
            if in_bounds {
                is_recognized_entry_access = true;
            } else {
                first_escape.entry(slot).or_insert(i_pos);
            }
        } else if let Some(slot) = inst.kind.local_slot()
            && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        {
            first_escape.entry(slot).or_insert(i_pos);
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
            && !inst.operands.iter().any(|operand| operand.early_clobber)
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && slot_ptr(inst.operands[0].virtual_register).is_some_and(|(slot, slot_offset)| {
                let FrameStorageSlotId::Local(local_slot) = slot else {
                    return false;
                };
                const_len(inst.operands[1].virtual_register).is_some_and(|len| {
                    len > 0
                        && (slot_offset as usize).checked_add(len).is_some_and(|end| {
                            end <= slot_sizes.get(&local_slot).copied().unwrap_or(0)
                        })
                })
            });
        let is_safe_ptr_access = !is_streaming_store(&inst.kind)
            && pointer_access(&inst.kind).is_some_and(|(writes, access_offset, width)| {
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
                    && slot_ptr(inst.operands[0].virtual_register).is_some_and(
                        |(slot, base_off)| {
                            let FrameStorageSlotId::Local(local_slot) = slot else {
                                return false;
                            };
                            (base_off as usize)
                                .checked_add(access_offset as usize)
                                .and_then(|start| start.checked_add(width))
                                .is_some_and(|end| {
                                    end <= slot_sizes.get(&local_slot).copied().unwrap_or(0)
                                })
                        },
                    )
            });
        if is_safe_copy_bytes || is_safe_zero_bytes || is_safe_ptr_access {
            is_recognized_entry_access = true;
        }
        if !is_recognized_entry_access && let Some(slots) = entry_local_access_slots.get(&inst.id) {
            for &local_slot in slots {
                first_escape.entry(local_slot).or_insert(i_pos);
            }
        }
        for (op_pos, operand) in inst.operands.iter().enumerate() {
            if matches!(operand.access, RegisterOperandAccess::Def) {
                continue;
            }
            let Some((FrameStorageSlotId::Local(local_slot), _)) =
                slot_ptr(operand.virtual_register)
            else {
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
                first_escape.entry(local_slot).or_insert(i_pos);
            }
        }
    }

    let can_transfer_to_term = !matches!(
        entry_block.terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
    ) && !terminator_successors(&entry_block.terminator).iter().any(
        |successor| {
            matches!(
                successor.role,
                SelectedSuccessorRole::OperationContinuation { .. }
            )
        },
    );
    let host_pos = if can_transfer_to_term {
        None
    } else {
        entry_block.instructions.iter().position(|inst| {
            is_provenance_transfer_host(inst, protected_foreign_ops, protected_foreign_return_insts)
                && matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        })
    };
    let can_transfer_work = can_transfer_to_term || host_pos.is_some();
    let destination_position = if can_transfer_to_term {
        instruction_count
    } else {
        host_pos.unwrap_or(instruction_count)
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

    let overwritten = &mut scratch.overwritten;
    overwritten.clear();
    let removed = scratch.removed.filled(instruction_count, false);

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
            let source_slot = slot_ptr(inst.operands[0].virtual_register);
            let destination_slot = slot_ptr(inst.operands[1].virtual_register);
            if let Some((FrameStorageSlotId::Local(s_src), _)) = source_slot {
                overwritten.clear_row(&s_src);
            }
            if let Some((FrameStorageSlotId::Local(s_dst), dst_off)) = destination_slot
                && source_slot.map(|(slot, _)| slot) != Some(FrameStorageSlotId::Local(s_dst))
                && is_candidate_slot(s_dst)
                && i_pos
                    < first_escape
                        .get(&s_dst)
                        .copied()
                        .unwrap_or(instruction_count)
                && let Some(len) = const_len(inst.operands[2].virtual_register)
                && len > 0
                && let Some(end) = (dst_off as usize).checked_add(len)
                && end <= slot_sizes[&s_dst]
            {
                overwritten.row(s_dst).push((dst_off as usize, end));
            }
            continue;
        }

        // Direct frame access (read or write).
        if let Some((FrameStorageSlotId::Local(slot), writes, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            if is_candidate_slot(slot)
                && i_pos
                    < first_escape
                        .get(&slot)
                        .copied()
                        .unwrap_or(instruction_count)
            {
                let start = byte_offset as usize;
                let end = start.saturating_add(width);
                if end <= slot_sizes[&slot] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&slot) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else {
                        let covered = overwritten.get(&slot).is_some_and(|ranges| {
                            intervals_cover_range(&mut scratch.clipped, ranges, start, end)
                        });
                        let work_ok = inst.provenance.work_slice().is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    destination_position,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges_slice().is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.row(slot).push((start, end));
                    }
                } else {
                    overwritten.clear_row(&slot);
                }
            }
            continue;
        }

        // Pointer-based load/store access.
        if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
            if let Some((FrameStorageSlotId::Local(slot), slot_offset)) = inst
                .operands
                .first()
                .and_then(|operand| slot_ptr(operand.virtual_register))
                && is_candidate_slot(slot)
                && i_pos
                    < first_escape
                        .get(&slot)
                        .copied()
                        .unwrap_or(instruction_count)
            {
                let start = (slot_offset as usize).saturating_add(byte_offset as usize);
                let end = start.saturating_add(width);
                if end <= slot_sizes[&slot] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&slot) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else if is_streaming_store(&inst.kind) {
                        overwritten.row(slot).push((start, end));
                    } else {
                        let covered = overwritten.get(&slot).is_some_and(|ranges| {
                            intervals_cover_range(&mut scratch.clipped, ranges, start, end)
                        });
                        let work_ok = inst.provenance.work_slice().is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    destination_position,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges_slice().is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.row(slot).push((start, end));
                    }
                } else {
                    overwritten.clear_row(&slot);
                }
            }
            continue;
        }

        // Constant-size `ZeroBytes`.
        if inst.kind == SelectedInstructionKind::ZeroBytes && inst.operands.len() == 3 {
            if let Some((FrameStorageSlotId::Local(slot), slot_offset)) =
                slot_ptr(inst.operands[0].virtual_register)
                && is_candidate_slot(slot)
                && i_pos
                    < first_escape
                        .get(&slot)
                        .copied()
                        .unwrap_or(instruction_count)
            {
                if let Some(len) = const_len(inst.operands[1].virtual_register)
                    && len > 0
                    && let Some(end) = (slot_offset as usize).checked_add(len)
                    && end <= slot_sizes[&slot]
                {
                    let start = slot_offset as usize;
                    let covered = overwritten.get(&slot).is_some_and(|ranges| {
                        intervals_cover_range(&mut scratch.clipped, ranges, start, end)
                    });
                    let work_ok = inst.provenance.work_slice().is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(
                                &entry_block.instructions,
                                i_pos,
                                destination_position,
                            ));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.edges_slice().is_empty());
                    if covered
                        && prov_ok
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        removed[i_pos] = true;
                        continue;
                    }
                    overwritten.row(slot).push((start, end));
                } else {
                    overwritten.clear_row(&slot);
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
            for operand in &inst.operands {
                if !matches!(operand.access, RegisterOperandAccess::Def)
                    && let Some((FrameStorageSlotId::Local(slot), _)) =
                        slot_ptr(operand.virtual_register)
                {
                    overwritten.clear_row(&slot);
                }
            }
        }
    }

    if !removed.iter().any(|&is_removed| is_removed) {
        return false;
    }

    let instructions = &mut function.blocks[entry_idx].instructions;
    let transferred_provs = scratch.transferred_provs.reset();
    retain_live_instructions(instructions, removed, transferred_provs);
    if !transferred_provs.is_empty() {
        if can_transfer_to_term {
            let tp = term_prov_mut(&mut function.blocks[entry_idx].terminator);
            merge_transfers(tp, transferred_provs.drain(..));
        } else if let Some(host) = instructions.iter_mut().find(|inst| {
            matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                && !is_protected_foreign_instruction(
                    inst,
                    protected_foreign_ops,
                    protected_foreign_return_insts,
                )
        }) {
            merge_transfers(&mut host.provenance, transferred_provs.drain(..));
        }
    }
    true
}

#[cfg(test)]
mod dead_store_tests {
    use super::*;
    use crate::selected_rewrites::vector_promotion::fixtures::{
        block_from_raw_ids, empty_contracts, entry_virtual_register,
        instruction_from_constraint_row, return_terminator, scratch_virtual_register,
    };
    use crate::selected_rewrites::vector_promotion::slot_analysis::{
        analyze_non_escaping_slots, collect_multi_def_vregs,
    };
    use selected_instructions::{
        SelectedBlocks, SelectedLocalStorageSlot, SelectedOperand, StackSlotReason,
        VirtualRegisterId,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType, ValueId,
    };

    #[test]
    fn a_deleted_pointer_store_no_longer_keeps_its_input_slot_live() {
        use crate::selected_rewrites::vector_promotion::fixtures::{
            jump_to, plain_register_operands, return_unit_terminator,
        };
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = environment.selected_keys();
        let store_key = keys.store.unwrap();
        let row = environment.constraint(store_key).unwrap();
        let store = |id, address, value| {
            instruction_from_constraint_row(
                SelectedInstructionId(id),
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                plain_register_operands(
                    row,
                    &[VirtualRegisterId(address), VirtualRegisterId(value)],
                ),
                row,
            )
        };
        let mut sizes = SlotMap::new();
        let mut locals = FlatSet::new();
        let mut pointers = StampMap::new();
        let [input, destination] = [1, 2].map(|id| LocalStorageSlotId::Structural {
            operation: OperationId::new(id).unwrap(),
            place: PlaceId::new(id).unwrap(),
        });
        for (register, slot) in [(0, input), (1, destination)] {
            sizes.insert(slot, 8);
            locals.insert(slot);
            pointers.insert(register, (FrameStorageSlotId::Local(slot), 0));
        }
        let mut scratch = DseScratch::default();
        // The second store writes the first slot's address into the destination.
        // A successor read requires both stores. Otherwise both are dead.
        for observed in [false, true, false] {
            let mut function = SelectedFunction {
                contracts: std::sync::Arc::new(empty_contracts(MachineId::new(1).unwrap(), vec![])),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![store(0, 0, 2), store(1, 1, 0)],
                        jump_to(2, keys.jump, 1, 2, 1),
                    ),
                    block_from_raw_ids(
                        1,
                        2,
                        vec![],
                        return_unit_terminator(3, keys.return_unit, 2),
                    ),
                ]
                .into(),
            };
            let mut edge_reads = FlatMap::new();
            if observed {
                let mut slots = FlatSet::new();
                slots.insert(destination);
                edge_reads.insert(1, slots);
            }
            let removed = scratch.eliminate_dead_local_stores(
                &mut function,
                DseFacts {
                    slot_sizes: &sizes,
                    local_slots: &locals,
                    frame_slot_ptr: &pointers,
                    structural_edge_read_slots: &edge_reads,
                    const_u64: &StampMap::new(),
                    protected_origin_insts: &StampMap::new(),
                },
            );
            assert_eq!(removed, !observed);
            assert_eq!(
                function.blocks[0].instructions.len(),
                if observed { 2 } else { 0 }
            );
        }
    }

    #[test]
    fn dead_local_stores_and_slot_analysis_preserve_streaming_zeroization_stores() {
        let target_register_environment =
            register_environment::baseline_target_register_environment(
                target::NativeTarget::macos_arm64(),
            )
            .unwrap();
        let keys = target_register_environment.selected_keys();
        let frame_key = keys.frame_address.expect("frame_address key");
        let frame_row = target_register_environment.constraint(frame_key).unwrap();
        let store_key = keys.packed_store_128.expect("packed_store_128 key");
        let store_row = target_register_environment.constraint(store_key).unwrap();
        let stream_key = keys.packed_store_128_streaming.expect("streaming key");
        let stream_row = target_register_environment.constraint(stream_key).unwrap();
        let pair_key = keys.packed_store128_pair.expect("pair key");
        let pair_row = target_register_environment.constraint(pair_key).unwrap();
        let return_constraint = target_register_environment
            .constraint(keys.return_unit)
            .unwrap();

        let general_purpose_register_class = stream_row.operands[0].class;
        let vector_register_class = stream_row.operands[1].class;
        let unsigned_64_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let unsigned_128_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };

        let slot_pointer = VirtualRegisterId(0);
        let first_vector = VirtualRegisterId(1);
        let second_vector = VirtualRegisterId(2);
        let mut contracts = empty_contracts(
            MachineId::new(1).unwrap(),
            vec![
                scratch_virtual_register(
                    slot_pointer,
                    general_purpose_register_class,
                    unsigned_64_type,
                    SelectedInstructionId(0),
                    0,
                ),
                entry_virtual_register(
                    first_vector,
                    vector_register_class,
                    unsigned_128_type,
                    ValueId::new(1).unwrap(),
                    0,
                ),
                entry_virtual_register(
                    second_vector,
                    vector_register_class,
                    unsigned_128_type,
                    ValueId::new(2).unwrap(),
                    1,
                ),
            ],
        );
        contracts
            .local_storage_slots
            .push(SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 16,
                reason: StackSlotReason::for_test_slot(slot),
            });

        let bind_operands = |key: register_model::RegisterConstraintKey,
                             virtual_registers: &[VirtualRegisterId]| {
            let row = target_register_environment.constraint(key).unwrap();
            row.operands
                .iter()
                .zip(virtual_registers.iter().copied())
                .map(|(constraint, virtual_register)| SelectedOperand {
                    operand: constraint.operand,
                    virtual_register,
                    access: constraint.access,
                    class: constraint.class,
                    fixed_view: constraint.fixed_view,
                    tied_to: constraint.tied_to,
                    early_clobber: constraint.early_clobber,
                })
                .collect::<Vec<_>>()
                .into()
        };

        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(contracts),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![block_from_raw_ids(
                0,
                1,
                vec![
                    instruction_from_constraint_row(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        frame_key,
                        bind_operands(frame_key, &[slot_pointer]),
                        frame_row,
                    ),
                    // Ordinary unread non-streaming store should still be eliminated by DSE.
                    instruction_from_constraint_row(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        store_key,
                        bind_operands(store_key, &[slot_pointer, first_vector]),
                        store_row,
                    ),
                    // Streaming single and paired stores must never be deleted by DSE.
                    instruction_from_constraint_row(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 },
                        stream_key,
                        bind_operands(stream_key, &[slot_pointer, first_vector]),
                        stream_row,
                    ),
                    instruction_from_constraint_row(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::PackedStore128Pair {
                            byte_offset: 0,
                            streaming: true,
                        },
                        pair_key,
                        bind_operands(pair_key, &[slot_pointer, first_vector, second_vector]),
                        pair_row,
                    ),
                ],
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Vec::new().into(),
                        return_constraint,
                    ),
                    1,
                ),
            )]),
        };

        let mut slot_sizes = SlotMap::default();
        slot_sizes.insert(slot, 32);

        // 1. Slot escape analysis must treat streaming-stored local slots as externally observable.
        let multiply_defined_registers = collect_multi_def_vregs(&function);
        let analysis =
            analyze_non_escaping_slots(&function, &slot_sizes, &multiply_defined_registers);
        assert!(
            !analysis.non_escaping_slots.contains(&slot),
            "slot cleared via streaming store must not be classified as non-escaping"
        );

        // 2. Even if DSE is invoked directly on the slot, streaming stores stay preserved
        //    while ordinary unread non-streaming stores are still removed.
        let mut local_slots = FlatSet::default();
        local_slots.insert(slot);
        let mut frame_slot_pointer = StampMap::default();
        frame_slot_pointer.prepare_len(function.virtual_registers.len());
        frame_slot_pointer.insert(slot_pointer.0, (FrameStorageSlotId::Local(slot), 0));
        let structural_edge_read_slots = FlatMap::default();
        let constant_values = StampMap::default();
        let protected_origin_instructions = StampMap::default();

        let removed = eliminate_dead_local_stores_cfg(
            &mut function,
            &slot_sizes,
            &local_slots,
            &frame_slot_pointer,
            &structural_edge_read_slots,
            &constant_values,
            &protected_origin_instructions,
        );
        assert!(
            removed,
            "ordinary unread PackedStore128 should still be removed"
        );
        let kinds: Vec<_> = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            !kinds
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::PackedStore128 { .. })),
            "ordinary unread PackedStore128 should be eliminated"
        );
        assert!(
            kinds.iter().any(|kind| matches!(
                kind,
                SelectedInstructionKind::PackedStore128Streaming { .. }
            )),
            "PackedStore128Streaming must be preserved by DSE"
        );
        assert!(
            kinds.iter().any(|kind| matches!(
                kind,
                SelectedInstructionKind::PackedStore128Pair {
                    streaming: true,
                    ..
                }
            )),
            "streaming PackedStore128Pair must be preserved by DSE"
        );
    }
}
