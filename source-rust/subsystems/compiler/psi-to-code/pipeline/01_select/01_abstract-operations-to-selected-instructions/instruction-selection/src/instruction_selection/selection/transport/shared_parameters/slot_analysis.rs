// Slot-level incoming-edge analysis, root lattice solving, address promotion,
// and no-op edge binding cleanup for `shared_parameters`.

use super::*;
use crate::instruction_selection::selection::edge_transfers::instruction_count;

pub(super) fn analyze_slots(
    function: &SelectedFunction,
    edges_with_work: &[semantic_vocabulary::EdgeId],
    dissolved: &[OperationId],
    entry_idx: usize,
    has_8byte_block_param_slot: bool,
    reg_stats: &RegisterUsageStats,
) -> SlotAnalysis {
    const NONE_INDEX: u32 = u32::MAX;
    let entry_has_preds = function.blocks.iter().any(|block| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &block.terminator,
        )
        .iter()
        .any(|succ| succ.block == function.entry_block)
    });

    let addresses = WholeSlotAddresses::new(function);
    let entry_local_written_outside = if entry_has_preds {
        Vec::new()
    } else {
        local_slots_written_outside_entry(function, entry_idx)
    };
    let write_summary = SlotWriteSummary::new(function, dissolved);
    let block_settlements =
        if !has_8byte_block_param_slot || function.boundary_settlements.is_empty() {
            Vec::new()
        } else {
            let max_block_id = function
                .blocks
                .iter()
                .map(|block| block.id.0 as usize + 1)
                .chain(
                    function
                        .boundary_settlements
                        .iter()
                        .map(|settlement| settlement.block.0 as usize + 1),
                )
                .max()
                .unwrap_or(0);
            let mut settlements = vec![false; max_block_id];
            for settlement in &function.boundary_settlements {
                settlements[settlement.block.0 as usize] = true;
            }
            settlements
        };

    // Map `BlockId -> index in function.blocks` for `Source(block)` blocks.
    let max_source_block = function
        .blocks
        .iter()
        .filter_map(|block| match block.origin {
            SelectedBlockOrigin::Source(source_block) => Some(source_block.get() as usize + 1),
            SelectedBlockOrigin::Operation { .. }
            | SelectedBlockOrigin::CaseDispatch { .. }
            | SelectedBlockOrigin::EdgeTransfer { .. } => None,
        })
        .max()
        .unwrap_or(0);
    let mut source_block_idx: Vec<u32> = vec![NONE_INDEX; max_source_block];
    for (block_index, block) in function.blocks.iter().enumerate() {
        if let SelectedBlockOrigin::Source(src_block) = block.origin {
            source_block_idx[src_block.get() as usize] = block_index as u32;
        }
    }

    // Index `Block(block)` ReadPlace and AddressLocal memory accesses by instruction id
    // only when an 8-byte `StructuralBlockParameter` slot exists to match `Address` promotion.
    let (block_read_place, block_addr_local) = if !has_8byte_block_param_slot
        || function.memory_accesses.is_empty()
    {
        (Vec::new(), Vec::new())
    } else {
        let max_inst_id = function
            .memory_accesses
            .iter()
            .map(|access| access.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut read_place: Vec<Option<(BlockId, PlaceId)>> = vec![None; max_inst_id];
        let mut addr_local: Vec<Option<(BlockId, LocalStorageSlotId)>> = vec![None; max_inst_id];
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessOrigin::Block(owner) = access.origin {
                match access.role {
                    SelectedMemoryAccessRole::ReadPlace
                        if access.byte_offset == 0 && access.byte_count == 8 =>
                    {
                        read_place[access.instruction.0 as usize] = Some((owner, access.place));
                    }
                    SelectedMemoryAccessRole::AddressLocal { slot } if access.byte_offset == 0 => {
                        addr_local[access.instruction.0 as usize] = Some((owner, slot));
                    }
                    SelectedMemoryAccessRole::ReadReturnedView { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::ReadBacking
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::ReadBackingSpan
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::ReadLocal { .. }
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                }
            }
        }
        (read_place, addr_local)
    };

    // Pre-index entry `FrameAddress` and `Load64` instructions in a single pass
    // over blocks owning 8-byte `StructuralBlockParameter` slots so per-slot
    // classification runs in O(log S) instead of rescanning each block twice.
    #[derive(Clone, Copy)]
    enum EntryAddrMatch {
        Single(SelectedInstructionId, VirtualRegisterId),
        Multiple,
    }
    #[derive(Clone, Copy)]
    enum EntryLoadMatch {
        None,
        Single {
            block_idx: u32,
            load_inst: SelectedInstructionId,
            referent_reg: VirtualRegisterId,
            block: BlockId,
            place: PlaceId,
        },
        Multiple,
    }
    let mut entry_addr_by_slot: Vec<(LocalStorageSlotId, EntryAddrMatch)> = Vec::new();
    let mut entry_load_by_addr_reg: Vec<EntryLoadMatch> = if has_8byte_block_param_slot {
        vec![EntryLoadMatch::None; function.virtual_registers.len()]
    } else {
        Vec::new()
    };
    let mut non_param_local_slots: Vec<LocalStorageSlotId> = Vec::new();
    if has_8byte_block_param_slot {
        let mut block_has_8byte_param = vec![false; function.blocks.len()];
        for local_slot in &function.local_storage_slots {
            match local_slot.id {
                LocalStorageSlotId::StructuralBlockParameter { block, .. }
                    if local_slot.byte_size == 8 =>
                {
                    let b_idx = source_block_idx
                        .get(block.get() as usize)
                        .copied()
                        .unwrap_or(NONE_INDEX);
                    if b_idx != NONE_INDEX {
                        block_has_8byte_param[b_idx as usize] = true;
                    }
                }
                LocalStorageSlotId::StructuralBlockParameter { .. } => {}
                other @ LocalStorageSlotId::InvocationResult { .. }
                | other @ LocalStorageSlotId::InvocationArgument { .. }
                | other @ LocalStorageSlotId::StructuralParameter { .. }
                | other @ LocalStorageSlotId::Spill { .. }
                | other @ LocalStorageSlotId::Structural { .. }
                | other @ LocalStorageSlotId::StructuralCallArgument { .. }
                | other @ LocalStorageSlotId::EdgeSnapshot { .. }
                | other @ LocalStorageSlotId::Boundary { .. }
                | other @ LocalStorageSlotId::BoundaryResult { .. }
                | other @ LocalStorageSlotId::Inlined { .. }
                | other @ LocalStorageSlotId::WideScalar { .. }
                | other @ LocalStorageSlotId::WideScratch { .. }
                    if !entry_has_preds =>
                {
                    non_param_local_slots.push(other)
                }
                LocalStorageSlotId::InvocationResult { .. }
                | LocalStorageSlotId::InvocationArgument { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::Spill { .. }
                | LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralCallArgument { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Boundary { .. }
                | LocalStorageSlotId::BoundaryResult { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::WideScalar { .. }
                | LocalStorageSlotId::WideScratch { .. } => {}
            }
        }
        if non_param_local_slots.len() > 1 && !non_param_local_slots.is_sorted() {
            non_param_local_slots.sort_unstable();
        }
        for (b_idx, &needs_scan) in block_has_8byte_param.iter().enumerate() {
            if !needs_scan {
                continue;
            }
            for inst in &function.blocks[b_idx].instructions {
                if inst.provenance != SelectedInstructionProvenance::default() {
                    continue;
                }
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: packed_slot,
                        byte_offset: 0,
                    } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                        && inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && matches!(slot, LocalStorageSlotId::StructuralBlockParameter { .. }) =>
                    {
                        let LocalStorageSlotId::StructuralBlockParameter { block, .. } = slot
                        else {
                            continue;
                        };
                        if block_addr_local.get(inst.id.0 as usize).copied().flatten()
                            == Some((block, slot))
                        {
                            if let Some((_, existing)) = entry_addr_by_slot
                                .iter_mut()
                                .find(|(slot_id, _)| *slot_id == slot)
                            {
                                *existing = EntryAddrMatch::Multiple;
                            } else {
                                entry_addr_by_slot.push((
                                    slot,
                                    EntryAddrMatch::Single(
                                        inst.id,
                                        inst.operands[0].virtual_register,
                                    ),
                                ));
                            }
                        }
                    }
                    SelectedInstructionKind::Load64 { byte_offset: 0 }
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        if let Some((block, place)) =
                            block_read_place.get(inst.id.0 as usize).copied().flatten()
                        {
                            let addr_reg = inst.operands[0].virtual_register;
                            if let Some(entry) = entry_load_by_addr_reg.get_mut(addr_reg.0 as usize)
                            {
                                *entry = match *entry {
                                    EntryLoadMatch::None => EntryLoadMatch::Single {
                                        block_idx: b_idx as u32,
                                        load_inst: inst.id,
                                        referent_reg: inst.operands[1].virtual_register,
                                        block,
                                        place,
                                    },
                                    EntryLoadMatch::Single { .. } | EntryLoadMatch::Multiple => {
                                        EntryLoadMatch::Multiple
                                    }
                                };
                            }
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
                }
            }
        }
        if entry_addr_by_slot.len() > 1
            && !entry_addr_by_slot.is_sorted_by_key(|(slot_id, _)| *slot_id)
        {
            entry_addr_by_slot.sort_unstable_by_key(|(slot_id, _)| *slot_id);
        }
    }

    let mut slots: Vec<SlotInfo> = Vec::new();
    let mut slot_to_idx: Vec<(LocalStorageSlotId, u32)> = Vec::new();
    let mut referent_to_slot_idx: Vec<u32> = if has_8byte_block_param_slot {
        vec![NONE_INDEX; function.virtual_registers.len()]
    } else {
        Vec::new()
    };

    let block_parameter_lookup = BlockParameterDeclarationIndex::new(function);
    for local_slot in &function.local_storage_slots {
        let LocalStorageSlotId::StructuralBlockParameter { block, place } = local_slot.id else {
            continue;
        };
        let Some(decl) = block_parameter_lookup.find(block, place) else {
            continue;
        };
        let b_idx_u32 = source_block_idx
            .get(block.get() as usize)
            .copied()
            .unwrap_or(NONE_INDEX);
        if b_idx_u32 == NONE_INDEX {
            continue;
        }
        let b_idx = b_idx_u32 as usize;

        let mut kind = SlotKind::WholeValue;
        let mut address_promotable = false;
        if local_slot.byte_size == 8
            && let Ok(addr_pos) =
                entry_addr_by_slot.binary_search_by_key(&local_slot.id, |(slot_id, _)| *slot_id)
            && let EntryAddrMatch::Single(addr_inst, addr_reg) = entry_addr_by_slot[addr_pos].1
            && reg_stats.total_uses(addr_reg) == 1
            && let Some(EntryLoadMatch::Single {
                block_idx: load_b_idx,
                load_inst,
                referent_reg,
                block: load_block,
                place: load_place,
            }) = entry_load_by_addr_reg.get(addr_reg.0 as usize).copied()
            && load_b_idx == b_idx_u32
            && load_block == block
            && load_place == place
        {
            kind = SlotKind::Address {
                addr_inst,
                load_inst,
                referent_reg,
            };
            address_promotable = !entry_has_preds
                && !block_settlements
                    .get(function.blocks[b_idx].id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && !block_settlements
                    .get(function.entry_block.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && reg_stats.def_count(referent_reg) == 1
                && !reg_stats.is_used_as_use_def(referent_reg);
        }

        let is_unwritten = write_summary.is_unwritten(local_slot.id, place, decl.access);
        let slot_index = slots.len() as u32;
        slot_to_idx.push((local_slot.id, slot_index));
        if let SlotKind::Address { referent_reg, .. } = kind
            && let Some(slot_entry) = referent_to_slot_idx.get_mut(referent_reg.0 as usize)
        {
            *slot_entry = slot_index;
        }
        slots.push(SlotInfo {
            slot_id: local_slot.id,
            block_idx: b_idx_u32,
            byte_size: local_slot.byte_size,
            alignment: local_slot.alignment,
            structural_type: decl.structural_type,
            access: decl.access,
            kind,
            incoming_start: 0,
            incoming_end: 0,
            unwritten: is_unwritten,
            has_case_dispatch: false,
            address_promotable: address_promotable && is_unwritten,
            has_opaque_edge: false,
        });
    }
    slot_to_idx.sort_unstable_by_key(|(id, _)| *id);
    let lookup_slot_idx = |slot: LocalStorageSlotId| -> Option<u32> {
        slot_to_idx
            .binary_search_by_key(&slot, |(id, _)| *id)
            .ok()
            .map(|position| slot_to_idx[position].1)
    };

    // Collect incoming edges into a flat CSR using `slot.incoming_end` as count + scatter cursor.
    let mut raw_incoming: Vec<(u32, EdgeSource)> = Vec::new();
    for row in function.blocks.iter() {
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&row.terminator) {
            if let Some(case) = &successor.structural_case
                && let SelectedCaseDispatchSource::Local { slot } = case.source
                && let Some(slot_index) = lookup_slot_idx(slot)
            {
                slots[slot_index as usize].has_case_dispatch = true;
                slots[slot_index as usize].address_promotable = false;
            }
            let edge_has_work = successor_edge_has_work(successor.psi_edge, edges_with_work);
            for binding in &successor.structural_bindings {
                let dst_slot = match binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        destination
                    }
                    SelectedStructuralTransport::Unused => continue,
                };
                let Some(dst_idx_u32) = lookup_slot_idx(dst_slot) else {
                    continue;
                };
                let dst_idx = dst_idx_u32 as usize;
                if edge_has_work || !binding.source_indices.is_empty() {
                    raw_incoming.push((dst_idx_u32, EdgeSource::Opaque));
                    slots[dst_idx].incoming_end += 1;
                    slots[dst_idx].has_opaque_edge = true;
                    continue;
                }
                let edge_source = match (slots[dst_idx].kind, binding.transport) {
                    (
                        SlotKind::Address { referent_reg, .. },
                        SelectedStructuralTransport::Address {
                            base,
                            byte_offset: 0,
                            byte_count,
                            ..
                        },
                    ) => match base {
                        SelectedAddressBase::Local(local_slot)
                            if !matches!(
                                local_slot,
                                LocalStorageSlotId::StructuralBlockParameter { .. }
                            ) =>
                        {
                            if !entry_has_preds
                                && non_param_local_slots.binary_search(&local_slot).is_ok()
                            {
                                EdgeSource::Invariant(InvariantSource::LocalSlotAddress {
                                    slot: local_slot,
                                    place: binding.semantic.argument.place,
                                    byte_count,
                                })
                            } else {
                                EdgeSource::Opaque
                            }
                        }
                        SelectedAddressBase::Register(pointer_reg) => {
                            let src_idx = referent_to_slot_idx
                                .get(pointer_reg.0 as usize)
                                .copied()
                                .unwrap_or(NONE_INDEX);
                            if src_idx != NONE_INDEX {
                                EdgeSource::BlockSlot(src_idx)
                            } else if !entry_has_preds
                                && reg_stats.is_entry_invariant(function, pointer_reg)
                                && same_register_class(function, pointer_reg, referent_reg)
                            {
                                EdgeSource::Invariant(InvariantSource::Register(pointer_reg))
                            } else {
                                EdgeSource::Opaque
                            }
                        }
                        _ => EdgeSource::Opaque,
                    },
                    (
                        SlotKind::WholeValue,
                        SelectedStructuralTransport::WholeValue {
                            argument,
                            source_byte_offset: 0,
                            byte_size,
                            ..
                        },
                    ) if byte_size == slots[dst_idx].byte_size => {
                        if let Some(src_slot) = addresses.of(function, argument)
                            && let Some(src_idx_u32) = lookup_slot_idx(src_slot)
                            && let src_idx = src_idx_u32 as usize
                            && matches!(slots[src_idx].kind, SlotKind::WholeValue)
                            && slots[src_idx].byte_size == slots[dst_idx].byte_size
                            && slots[src_idx].alignment == slots[dst_idx].alignment
                            && slots[src_idx].structural_type == slots[dst_idx].structural_type
                            && slots[src_idx].access == slots[dst_idx].access
                        {
                            EdgeSource::BlockSlot(src_idx_u32)
                        } else if !entry_has_preds
                            && is_whole_value_invariant_source(
                                function,
                                argument,
                                slots[dst_idx].access,
                                &addresses,
                                reg_stats,
                                &entry_local_written_outside,
                            )
                        {
                            EdgeSource::Invariant(InvariantSource::Register(argument))
                        } else {
                            EdgeSource::Opaque
                        }
                    }
                    _ => EdgeSource::Opaque,
                };
                if matches!(edge_source, EdgeSource::Opaque) {
                    slots[dst_idx].has_opaque_edge = true;
                }
                raw_incoming.push((dst_idx_u32, edge_source));
                slots[dst_idx].incoming_end += 1;
            }
        }
    }

    if raw_incoming.len() >= NONE_INDEX as usize {
        return SlotAnalysis::empty();
    }
    let mut running = 0u32;
    for slot in &mut slots {
        let count = slot.incoming_end;
        slot.incoming_start = running;
        slot.incoming_end = running;
        running += count;
    }
    let mut incoming_edges = vec![EdgeSource::Opaque; raw_incoming.len()];
    for (dst_idx_u32, edge_source) in raw_incoming {
        let slot = &mut slots[dst_idx_u32 as usize];
        let write_pos = slot.incoming_end as usize;
        incoming_edges[write_pos] = edge_source;
        slot.incoming_end += 1;
    }

    for slot in &mut slots {
        if slot.incoming_start == slot.incoming_end || !slot.unwritten || slot.has_case_dispatch {
            slot.address_promotable = false;
        }
    }

    SlotAnalysis {
        entry_idx,
        entry_has_preds,
        slots,
        incoming_edges,
    }
}

fn build_slot_consumer_csr(analysis: &SlotAnalysis) -> (Vec<u32>, Vec<u32>) {
    let slot_count = analysis.slots.len();
    let mut consumer_counts = vec![0u32; slot_count];
    for destination_slot in 0..slot_count {
        for &edge in analysis.incoming(destination_slot) {
            if let EdgeSource::BlockSlot(src_slot_u32) = edge
                && let src_slot = src_slot_u32 as usize
                && src_slot != destination_slot
                && src_slot < slot_count
            {
                consumer_counts[src_slot] += 1;
            }
        }
    }
    let mut consumer_offsets = vec![0u32; slot_count + 1];
    for slot_index in 0..slot_count {
        consumer_offsets[slot_index + 1] =
            consumer_offsets[slot_index] + consumer_counts[slot_index];
    }
    consumer_counts.copy_from_slice(&consumer_offsets[..slot_count]);
    let mut consumer_targets = vec![0u32; consumer_offsets[slot_count] as usize];
    for destination_slot in 0..slot_count {
        for &edge in analysis.incoming(destination_slot) {
            if let EdgeSource::BlockSlot(src_slot_u32) = edge
                && let src_slot = src_slot_u32 as usize
                && src_slot != destination_slot
                && src_slot < slot_count
            {
                let write_pos = consumer_counts[src_slot] as usize;
                consumer_targets[write_pos] = destination_slot as u32;
                consumer_counts[src_slot] += 1;
            }
        }
    }
    (consumer_offsets, consumer_targets)
}

pub(super) fn solve_roots(analysis: &SlotAnalysis) -> Vec<Lattice> {
    let slot_count = analysis.slots.len();
    // Pass 1: find function-invariant single-root equivalence classes.
    let mut pass1 = vec![Lattice::Top; slot_count];
    let mut has_pass1_non_bottom = false;
    let mut has_any_invariant_edge = false;
    for (current_slot_index, slot) in analysis.slots.iter().enumerate() {
        let incoming = analysis.incoming(current_slot_index);
        if !slot.unwritten || slot.has_case_dispatch || incoming.is_empty() || slot.has_opaque_edge
        {
            pass1[current_slot_index] = Lattice::Bottom;
        } else {
            has_pass1_non_bottom = true;
            if !has_any_invariant_edge
                && incoming
                    .iter()
                    .any(|edge| matches!(edge, EdgeSource::Invariant(_)))
            {
                has_any_invariant_edge = true;
            }
        }
    }

    let mut consumer_csr: Option<(Vec<u32>, Vec<u32>)> = None;
    let mut worklist: Vec<u32> = Vec::new();
    let mut in_worklist: Vec<bool> = Vec::new();

    if has_pass1_non_bottom && has_any_invariant_edge {
        let (consumer_offsets, consumer_targets) =
            consumer_csr.get_or_insert_with(|| build_slot_consumer_csr(analysis));
        in_worklist.resize(slot_count, false);
        for slot_index in 0..slot_count {
            if pass1[slot_index] == Lattice::Bottom {
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let destination_slot = dst_slot_u32 as usize;
                    if pass1[destination_slot] != Lattice::Bottom && !in_worklist[destination_slot]
                    {
                        in_worklist[destination_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            } else if !in_worklist[slot_index]
                && analysis
                    .incoming(slot_index)
                    .iter()
                    .any(|edge| matches!(edge, EdgeSource::Invariant(_)))
            {
                in_worklist[slot_index] = true;
                worklist.push(slot_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let slot_index = worklist[head] as usize;
            head += 1;
            in_worklist[slot_index] = false;
            if pass1[slot_index] == Lattice::Bottom {
                continue;
            }
            let mut next = Lattice::Top;
            for &edge in analysis.incoming(slot_index) {
                let contrib = match edge {
                    EdgeSource::Invariant(inv) => Lattice::Single(Root::Invariant(inv)),
                    EdgeSource::BlockSlot(source_slot_index)
                        if source_slot_index as usize == slot_index =>
                    {
                        Lattice::Top
                    }
                    EdgeSource::BlockSlot(source_slot_index) => pass1[source_slot_index as usize],
                    EdgeSource::Opaque => Lattice::Bottom,
                };
                next = next.meet(contrib);
                if next == Lattice::Bottom {
                    break;
                }
            }
            if next != pass1[slot_index] {
                pass1[slot_index] = next;
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let destination_slot = dst_slot_u32 as usize;
                    if pass1[destination_slot] != Lattice::Bottom && !in_worklist[destination_slot]
                    {
                        in_worklist[destination_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            }
        }
    }

    // Pass 2: for slots that did not converge to a function-invariant root,
    // solve single-anchor equivalence classes (`AnchorSlot(anchor_idx)`).
    let mut pass2 = vec![Lattice::Top; slot_count];
    let mut is_anchor = vec![false; slot_count];
    let mut has_any_anchor = false;
    let mut has_propagatable_pass2 = false;
    for (current_slot_index, slot) in analysis.slots.iter().enumerate() {
        if matches!(
            pass1[current_slot_index],
            Lattice::Single(Root::Invariant(_))
        ) {
            pass2[current_slot_index] = pass1[current_slot_index];
            continue;
        }
        let incoming = analysis.incoming(current_slot_index);
        if !slot.unwritten || slot.has_case_dispatch || incoming.is_empty() {
            pass2[current_slot_index] = Lattice::Bottom;
            continue;
        }
        // Any unwritten slot with an opaque or external edge that failed Pass 1
        // acts as an anchor for downstream blocks that only pass its slot along.
        let has_non_slot_edge = incoming
            .iter()
            .any(|edge_source| !matches!(edge_source, EdgeSource::BlockSlot(_)));
        if has_non_slot_edge {
            pass2[current_slot_index] =
                Lattice::Single(Root::AnchorSlot(current_slot_index as u32));
            is_anchor[current_slot_index] = true;
            has_any_anchor = true;
        } else {
            has_propagatable_pass2 = true;
        }
    }

    if has_any_anchor && has_propagatable_pass2 {
        let (consumer_offsets, consumer_targets) =
            consumer_csr.get_or_insert_with(|| build_slot_consumer_csr(analysis));
        worklist.clear();
        if in_worklist.is_empty() {
            in_worklist.resize(slot_count, false);
        }
        let is_propagatable = |slot_index: usize, state: &[Lattice]| -> bool {
            !is_anchor[slot_index]
                && state[slot_index] != Lattice::Bottom
                && !matches!(pass1[slot_index], Lattice::Single(Root::Invariant(_)))
        };
        for source_slot in 0..slot_count {
            if pass2[source_slot] == Lattice::Top {
                continue;
            }
            let start = consumer_offsets[source_slot] as usize;
            let end = consumer_offsets[source_slot + 1] as usize;
            for &dst_slot_u32 in &consumer_targets[start..end] {
                let destination_slot = dst_slot_u32 as usize;
                if is_propagatable(destination_slot, &pass2) && !in_worklist[destination_slot] {
                    in_worklist[destination_slot] = true;
                    worklist.push(dst_slot_u32);
                }
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let slot_index = worklist[head] as usize;
            head += 1;
            in_worklist[slot_index] = false;
            if !is_propagatable(slot_index, &pass2) {
                continue;
            }
            let mut next = Lattice::Top;
            for &edge in analysis.incoming(slot_index) {
                let contrib = match edge {
                    EdgeSource::BlockSlot(source_slot_index)
                        if source_slot_index as usize == slot_index =>
                    {
                        Lattice::Top
                    }
                    EdgeSource::BlockSlot(source_slot_index) => pass2[source_slot_index as usize],
                    EdgeSource::Invariant(_) | EdgeSource::Opaque => Lattice::Bottom,
                };
                next = next.meet(contrib);
                if next == Lattice::Bottom {
                    break;
                }
            }
            if next != pass2[slot_index] {
                pass2[slot_index] = next;
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let destination_slot = dst_slot_u32 as usize;
                    if is_propagatable(destination_slot, &pass2) && !in_worklist[destination_slot] {
                        in_worklist[destination_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            }
        }
    }

    pass2
}

pub(super) fn apply_address_promotions(
    function_index: usize,
    function: &mut SelectedFunction,
    edge_work: &mut [EdgeWork],
    analysis: &SlotAnalysis,
    sorted_pairs: &[(InvariantSource, u32)],
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<Vec<SelectedInstructionId>, SelectedInstructionError> {
    let mut promoted_instructions = Vec::new();
    if analysis.entry_has_preds {
        return Ok(promoted_instructions);
    }
    let error = || SelectedInstructionError::FunctionProjectionMismatch {
        function: function_index,
    };
    let mut next_inst_id: u32 = instruction_count(function, edge_work)
        .try_into()
        .map_err(|_| error())?;

    let entry_source_block = function.blocks[analysis.entry_idx].source_block();
    let mut inserted_entry_insts: Vec<selected_instructions::SelectedInstruction> = Vec::new();
    let mut inserted_accesses: Vec<SelectedMemoryAccess> = Vec::new();
    let mut register_substitutions: Vec<Option<VirtualRegisterId>> =
        vec![None; function.virtual_registers.len()];
    let mut promoted_slot_ids: Vec<LocalStorageSlotId> = Vec::new();

    // Index existing `FrameAddress(Local(slot), 0)` instructions in `entry_block`
    // so `LocalSlotAddress` can reuse them without emitting a second `leaq`.
    let mut entry_local_address_register = LocalSlotAddressTable::default();
    for inst in &function.blocks[analysis.entry_idx].instructions {
        if let SelectedInstructionKind::FrameAddress {
            slot: packed_slot,
            byte_offset: 0,
        } = inst.kind
            && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
            && inst.operands.len() == 1
            && inst.operands[0].access == RegisterOperandAccess::Def
        {
            entry_local_address_register.insert_if_absent(slot, inst.operands[0].virtual_register);
        }
    }

    let contracts = std::sync::Arc::make_mut(&mut function.contracts);

    let mut group_start = 0usize;
    while group_start < sorted_pairs.len() {
        let inv = sorted_pairs[group_start].0;
        let mut group_end = group_start + 1;
        while group_end < sorted_pairs.len() && sorted_pairs[group_end].0 == inv {
            group_end += 1;
        }
        let members = &sorted_pairs[group_start..group_end];
        group_start = group_end;

        let live_register = match inv {
            InvariantSource::Register(r_inv) => {
                let src_vreg = contracts
                    .virtual_registers
                    .get(r_inv.0 as usize)
                    .cloned()
                    .ok_or_else(error)?;
                if src_vreg.entry_fixed_view.is_some() {
                    // Unpin entry-fixed ABI registers into an ordinary virtual register
                    // once at function entry so Stage 07 can assign a callee-saved home
                    // across calls (or coalesce back to the ABI register when frameless).
                    let copy_id = SelectedInstructionId(next_inst_id);
                    next_inst_id = next_inst_id.checked_add(1).ok_or_else(error)?;
                    let r_live = VirtualRegisterId(
                        contracts
                            .virtual_registers
                            .len()
                            .try_into()
                            .map_err(|_| error())?,
                    );
                    contracts.virtual_registers.push(VirtualRegister {
                        id: r_live,
                        scalar_type: src_vreg.scalar_type,
                        class: src_vreg.class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: copy_id,
                            operand: 1,
                        },
                        definition_site: src_vreg.definition_site,
                        entry_fixed_view: None,
                    });
                    inserted_entry_insts.push(
                        crate::instruction_selection::selection::constraints::instruction(
                            copy_id,
                            SelectedInstructionKind::CopyI64,
                            constraints.copy_i64,
                            &[r_inv, r_live],
                            SelectedInstructionProvenance::default(),
                            catalog,
                        )?,
                    );
                    r_live
                } else {
                    r_inv
                }
            }
            InvariantSource::LocalSlotAddress {
                slot: local_slot,
                place,
                byte_count,
            } => {
                if let Some(existing_register) = entry_local_address_register.get(local_slot) {
                    existing_register
                } else {
                    let Some(frame_addr_key) = constraints.frame_address else {
                        continue;
                    };
                    let addr_id = SelectedInstructionId(next_inst_id);
                    next_inst_id = next_inst_id.checked_add(1).ok_or_else(error)?;
                    let first_ref = match analysis.slots[members[0].1 as usize].kind {
                        SlotKind::Address { referent_reg, .. } => referent_reg,
                        SlotKind::WholeValue => continue,
                    };
                    let ref_vreg = contracts
                        .virtual_registers
                        .get(first_ref.0 as usize)
                        .cloned()
                        .ok_or_else(error)?;
                    let r_live = VirtualRegisterId(
                        contracts
                            .virtual_registers
                            .len()
                            .try_into()
                            .map_err(|_| error())?,
                    );
                    contracts.virtual_registers.push(VirtualRegister {
                        id: r_live,
                        scalar_type: ScalarType::Integer(
                            IntegerType::address(64).map_err(|_| error())?,
                        ),
                        class: ref_vreg.class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: addr_id,
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    inserted_entry_insts.push(
                        crate::instruction_selection::selection::constraints::instruction(
                            addr_id,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(local_slot).into(),
                                byte_offset: 0,
                            },
                            frame_addr_key,
                            &[r_live],
                            SelectedInstructionProvenance::default(),
                            catalog,
                        )?,
                    );
                    inserted_accesses.push(SelectedMemoryAccess {
                        instruction: addr_id,
                        origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
                        place,
                        byte_offset: 0,
                        byte_count: byte_count.max(1),
                        role: SelectedMemoryAccessRole::AddressLocal { slot: local_slot },
                    });
                    entry_local_address_register.insert_if_absent(local_slot, r_live);
                    r_live
                }
            }
        };

        for &(_, member_idx) in members {
            let slot = &analysis.slots[member_idx as usize];
            if let SlotKind::Address {
                addr_inst,
                load_inst,
                referent_reg,
            } = slot.kind
            {
                if let Some(entry) = register_substitutions.get_mut(referent_reg.0 as usize) {
                    *entry = Some(live_register);
                }
                promoted_slot_ids.push(slot.slot_id);
                promoted_instructions.push(addr_inst);
                promoted_instructions.push(load_inst);
            }
        }
    }

    if promoted_slot_ids.is_empty() {
        return Ok(promoted_instructions);
    }
    promoted_slot_ids.sort_unstable();
    promoted_slot_ids.dedup();

    contracts
        .local_storage_slots
        .retain(|slot| promoted_slot_ids.binary_search(&slot.id).is_err());
    contracts.memory_accesses.extend(inserted_accesses);

    if !inserted_entry_insts.is_empty() {
        let entry_block = &mut function.blocks[analysis.entry_idx];
        let mut new_insts = inserted_entry_insts;
        new_insts.append(&mut entry_block.instructions);
        entry_block.instructions = new_insts;
    }

    // Rewrite every use of promoted referent registers and mark incoming bindings Unused.
    let max_promoted_id = promoted_instructions
        .iter()
        .map(|id| id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut promoted_inst_set = vec![false; max_promoted_id];
    for &id in &promoted_instructions {
        promoted_inst_set[id.0 as usize] = true;
    }
    let subst = |reg: &mut VirtualRegisterId| {
        if let Some(replacement) = register_substitutions
            .get(reg.0 as usize)
            .copied()
            .flatten()
        {
            *reg = replacement;
        }
    };
    let rewrite_uses = |instruction: &mut selected_instructions::SelectedInstruction| {
        for operand in &mut instruction.operands {
            if operand.access == RegisterOperandAccess::Use {
                subst(&mut operand.virtual_register);
            }
        }
    };
    // The bridge builder will attach these uses after this pass has
    // scheduled their original defining loads for removal.
    for work in edge_work {
        for instruction in work.preparation.iter_mut().chain(&mut work.cleanup) {
            rewrite_uses(instruction);
        }
    }

    for block in function.blocks.iter_mut() {
        for inst in block.instructions.iter_mut() {
            if promoted_inst_set
                .get(inst.id.0 as usize)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            rewrite_uses(inst);
        }
        rewrite_uses(terminator_instruction_mut(&mut block.terminator));
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                    subst(argument);
                }
            }
            for binding in &mut successor.structural_bindings {
                let writes_promoted = match binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        promoted_slot_ids.binary_search(&destination).is_ok()
                    }
                    SelectedStructuralTransport::Unused => false,
                };
                if writes_promoted {
                    binding.transport = SelectedStructuralTransport::Unused;
                    continue;
                }
                match &mut binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => subst(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(register),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(register),
                        ..
                    } => subst(register),
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &mut successor.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    subst(pointer);
                }
                for payload in &mut case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        &mut payload.transport
                    {
                        subst(argument);
                    }
                }
            }
        }
    }

    Ok(promoted_instructions)
}

/// Clears self-copy `WholeValue` and self-store `Address` bindings onto a shared
/// slot when no other binding on the same edge writes a different source to it.
pub(super) fn clear_noop_edge_bindings(
    function: &mut SelectedFunction,
    edges_with_work: &[semantic_vocabulary::EdgeId],
) {
    let mut has_whole_value_candidate = false;
    let mut has_address_candidate = false;
    for block in &function.blocks {
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &successor.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue {
                        source_byte_offset: 0,
                        ..
                    } => has_whole_value_candidate = true,
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(_),
                        byte_offset: 0,
                        ..
                    } => has_address_candidate = true,
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::WholeValue { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if has_whole_value_candidate && has_address_candidate {
                break;
            }
        }
        if has_whole_value_candidate && has_address_candidate {
            break;
        }
    }
    if !has_whole_value_candidate && !has_address_candidate {
        return;
    }

    let addresses = WholeSlotAddresses::new(function);
    if !addresses.has_any {
        return;
    }
    let loaded_ptrs = if has_address_candidate {
        LoadedPointerSlots::new(function, &addresses)
    } else {
        LoadedPointerSlots(Vec::new())
    };
    let registers = &function.contracts.virtual_registers;
    let mut overwritten_slots: Vec<LocalStorageSlotId> = Vec::new();
    let mut is_noop: Vec<bool> = Vec::new();

    for block in function.blocks.iter_mut() {
        for successor in terminator_successors_mut(&mut block.terminator) {
            if successor.structural_bindings.is_empty() {
                continue;
            }
            if successor_edge_has_work(successor.psi_edge, edges_with_work) {
                continue;
            }
            // Collect slots that any non-noop binding on this edge writes.
            overwritten_slots.clear();
            is_noop.clear();
            is_noop.resize(successor.structural_bindings.len(), false);
            let mut any_noop = false;
            for (binding_index, binding) in successor.structural_bindings.iter().enumerate() {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        source_byte_offset: 0,
                        destination,
                        ..
                    } if addresses.of_regs(registers, argument) == Some(destination) => {
                        is_noop[binding_index] = true;
                        any_noop = true;
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(pointer_reg),
                        byte_offset: 0,
                        destination,
                        ..
                    } if loaded_ptrs.of_regs(registers, pointer_reg) == Some(destination) => {
                        is_noop[binding_index] = true;
                        any_noop = true;
                    }
                    SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        overwritten_slots.push(destination);
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
            if !any_noop {
                continue;
            }
            for (binding_index, binding) in successor.structural_bindings.iter_mut().enumerate() {
                if !is_noop[binding_index] {
                    continue;
                }
                let destination = match binding.transport {
                    SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::Address { destination, .. } => destination,
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. } => continue,
                };
                if !overwritten_slots.contains(&destination) {
                    binding.transport = SelectedStructuralTransport::Unused;
                }
            }
        }
    }
}
