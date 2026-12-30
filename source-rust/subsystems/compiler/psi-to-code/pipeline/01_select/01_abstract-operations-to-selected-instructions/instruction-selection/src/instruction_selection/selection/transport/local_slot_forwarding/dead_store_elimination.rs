// Dead local-slot store elimination (DSE) and frame/pointer load-store geometry helpers.
// Mirrors Omega `local_slot_forwarding/dead_store_and_address_propagation.omg`.

use super::*;

fn pointer_load_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((1, byte_offset)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((2, byte_offset)),
        SelectedInstructionKind::Load32 { byte_offset }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::Load64 { byte_offset }
        | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => Some((8, byte_offset)),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => Some((16, byte_offset)),
        SelectedInstructionKind::PackedLoad256 { byte_offset } => Some((32, byte_offset)),
        SelectedInstructionKind::PackedLoad512 { byte_offset } => Some((64, byte_offset)),
        _ => None,
    }
}

fn pointer_store_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => Some((u32::from(byte_size), byte_offset)),
        SelectedInstructionKind::PackedStore32 { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::PackedStore64 { byte_offset } => Some((8, byte_offset)),
        SelectedInstructionKind::PackedStore128 { byte_offset } => Some((16, byte_offset)),
        SelectedInstructionKind::PackedStore256 { byte_offset } => Some((32, byte_offset)),
        SelectedInstructionKind::PackedStore512 { byte_offset } => Some((64, byte_offset)),
        _ => None,
    }
}

fn frame_load_byte_size_and_offset(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 1, byte_offset))
        }
        SelectedInstructionKind::Load16Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 2, byte_offset))
        }
        SelectedInstructionKind::Load32Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 4, byte_offset))
        }
        SelectedInstructionKind::Load64Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 8, byte_offset))
        }
        SelectedInstructionKind::PackedLoad128Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 16, byte_offset))
        }
        _ => None,
    }
}

fn frame_store_byte_size_and_offset(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Store8Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 1, byte_offset))
        }
        SelectedInstructionKind::Store16Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 2, byte_offset))
        }
        SelectedInstructionKind::Store32Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 4, byte_offset))
        }
        SelectedInstructionKind::Store64 {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 8, byte_offset))
        }
        SelectedInstructionKind::PackedStore128Frame {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            Some((slot, 16, byte_offset))
        }
        _ => None,
    }
}

fn is_dse_call_or_barrier(kind: SelectedInstructionKind) -> bool {
    kind.effect().call_or_barrier
}

fn compute_ssa_const_u64_into(
    function: &SelectedFunction,
    usage: &RegisterUsage,
    const_u64: &mut Vec<Option<u64>>,
    copy_edges: &mut Vec<(VirtualRegisterId, VirtualRegisterId)>,
    csr_offsets: &mut Vec<u32>,
    csr_cursor: &mut Vec<u32>,
    csr_edge_indices: &mut Vec<u32>,
    worklist: &mut Vec<u32>,
) {
    let vreg_count = function.virtual_registers.len();
    const_u64.clear();
    const_u64.resize(vreg_count, None);
    copy_edges.clear();
    let mut any_const = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value }
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && inst.implicit_defs.is_empty() =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(destination)
                        && (destination.0 as usize) < vreg_count
                        && let Some(constant_bits) = match value.into_integer_value() {
                            IntegerValue::Unsigned(unsigned_value) => {
                                u64::try_from(unsigned_value).ok()
                            }
                            IntegerValue::Signed(signed_value) => i64::try_from(signed_value)
                                .ok()
                                .map(|narrowed| narrowed as u64),
                        }
                    {
                        const_u64[destination.0 as usize] = Some(constant_bits);
                        any_const = true;
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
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
                        && inst.implicit_uses.is_empty() =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(destination) && (destination.0 as usize) < vreg_count {
                        copy_edges.push((source, destination));
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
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
    if any_const
        && !copy_edges.is_empty()
        && build_vreg_edge_csr_into(
            vreg_count,
            copy_edges,
            |(source, _)| source.0 as usize,
            csr_offsets,
            csr_cursor,
            csr_edge_indices,
        )
    {
        worklist.clear();
        for (vreg_index, entry) in const_u64.iter().enumerate() {
            if entry.is_some() && csr_offsets[vreg_index] < csr_offsets[vreg_index + 1] {
                worklist.push(vreg_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let source_index = worklist[head] as usize;
            head += 1;
            let Some(const_value) = const_u64[source_index] else {
                continue;
            };
            let start = csr_offsets[source_index] as usize;
            let end = csr_offsets[source_index + 1] as usize;
            for &edge_index in &csr_edge_indices[start..end] {
                let destination_index = copy_edges[edge_index as usize].1.0 as usize;
                if destination_index < vreg_count && const_u64[destination_index].is_none() {
                    const_u64[destination_index] = Some(const_value);
                    if csr_offsets[destination_index] < csr_offsets[destination_index + 1] {
                        worklist.push(destination_index as u32);
                    }
                }
            }
        }
    }
}

fn is_provenance_host_instruction(kind: SelectedInstructionKind) -> bool {
    !is_dse_call_or_barrier(kind)
}

/// Eliminate dead stores (`Store64`, `Store{8,16,32}Frame`, `PackedStore128Frame`,
/// 1/2/4/8-byte `Store`, `PackedStore{32,64,128,256}`, and constant-size `ZeroBytes`)
/// to `LocalStorageSlotId::Structural` slots when either:
/// 1. The slot never escapes anywhere in the function and either no load overlaps the
///    stored byte range or later stores in the same block overwrite every byte before
///    any overlapping load executes, or
/// 2. In a predecessor-free entry block, before the slot's address first escapes and
///    before any intervening read, call, or barrier, later unconditional stores in the
///    same entry block overwrite every byte of the stored range (eliding dead zero-init
///    even when the slot is later passed to a call or copied out).
///
/// Also cleans up pure SSA `MaterializeI64` / `PackedMaterializeZero` / `CopyI64` /
/// `AddressOffset` instructions that lose their last use as a result (leaving
/// `FrameAddress` and `AddressLocal` evidence rows intact for Stage 07/09).
#[cfg(test)]
pub(in super::super) fn eliminate_dead_local_slot_stores(
    function: &mut SelectedFunction,
    shared_cfg: Option<&CfgDominators>,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let mut index_pool = CleanupIndexPool::default();
    let mut scratch = LocalSlotScratch::default();
    eliminate_dead_local_slot_stores_with_indexes(
        function,
        shared_cfg,
        &mut index_pool,
        sorted_foreign_ops,
        &mut scratch,
    )
}

pub(in super::super) fn eliminate_dead_local_slot_stores_with_indexes(
    function: &mut SelectedFunction,
    shared_cfg: Option<&CfgDominators>,
    index_pool: &mut CleanupIndexPool,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
    scratch: &mut LocalSlotScratch,
) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let candidate_slots = &mut scratch.candidate_slots;
    candidate_slots.clear();
    let mut has_bulk_byte_op = false;
    let mut has_candidate_store = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::CopyBytes
            ) {
                has_bulk_byte_op = true;
            }
            if !has_candidate_store
                && (frame_store_byte_size_and_offset(inst.kind).is_some()
                    || pointer_store_byte_size_and_offset(inst.kind).is_some()
                    || inst.kind == SelectedInstructionKind::ZeroBytes)
            {
                has_candidate_store = true;
            }
            if let Some(
                slot @ (LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }),
            ) = inst.kind.local_slot()
            {
                candidate_slots.push(slot);
            }
        }
    }
    if candidate_slots.is_empty() || !has_candidate_store {
        return false;
    }
    if candidate_slots.len() > 1 {
        if !candidate_slots.is_sorted() {
            candidate_slots.sort_unstable();
        }
        candidate_slots.dedup();
    }
    if candidate_slots.len() >= NO_SLOT_INDEX as usize {
        return false;
    }

    let lookup_local_addr =
        |table: &[SlotOffset], reg: VirtualRegisterId| -> Option<(usize, u32)> {
            table.get(reg.0 as usize).copied().and_then(SlotOffset::get)
        };

    let mut indexes = index_pool.take_or_rebuild(function);
    let inst_accesses = &indexes.inst_accesses;
    let usage = &indexes.usage;
    if has_bulk_byte_op {
        compute_ssa_const_u64_into(
            function,
            usage,
            &mut scratch.const_u64,
            &mut scratch.copy_edges,
            &mut scratch.csr_offsets,
            &mut scratch.csr_cursor,
            &mut scratch.csr_edge_indices,
            &mut scratch.worklist,
        );
    } else {
        scratch.const_u64.clear();
    }
    let const_u64 = scratch.const_u64.as_slice();

    let slot_index = |slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| -> Option<usize> {
        if slots.len() <= 8 {
            slots.iter().position(|&candidate| candidate == slot)
        } else {
            slots.binary_search(&slot).ok()
        }
    };
    let slot_sizes = &mut scratch.slot_sizes;
    slot_sizes.clear();
    slot_sizes.resize(candidate_slots.len(), 0);
    for slot_info in &function.local_storage_slots {
        if let Some(slot_idx) = slot_index(candidate_slots, slot_info.id) {
            slot_sizes[slot_idx] = slot_info.byte_size;
        }
    }

    let escaped = &mut scratch.escaped;
    escaped.clear();
    escaped.resize(candidate_slots.len(), false);
    let never_elide = &mut scratch.never_elide;
    never_elide.clear();
    never_elide.resize(candidate_slots.len(), false);
    let addr_clean = &mut scratch.addr_clean;
    addr_clean.clear();
    addr_clean.resize(candidate_slots.len(), true);
    let mark_escaped =
        |escaped: &mut [bool], slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| {
            if let Some(slot_idx) = slot_index(slots, slot) {
                escaped[slot_idx] = true;
            }
        };

    // Slots named in foreign-call result homes are observable and must never
    // have stores elided.
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            let slot = LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            };
            if let Some(slot_idx) = slot_index(candidate_slots, slot) {
                escaped[slot_idx] = true;
                never_elide[slot_idx] = true;
            }
        }
    }

    // Propagate SSA `FrameAddress(Local(slot), off)` through `CopyI64` and
    // `AddressOffset` chains; any malformed/non-SSA/overflowing derivation
    // marks its slot escaped and unclean.
    let local_addr = &mut scratch.dse_local_addr;
    local_addr.clear();
    local_addr.resize(vreg_count, SlotOffset::NONE);
    let mut any_local_addr_root = false;
    let addr_edges = &mut scratch.addr_edges;
    addr_edges.clear();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
                    if let Some(s_idx) = slot_index(candidate_slots, slot) {
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.implicit_defs.is_empty()
                        {
                            let destination = inst.operands[0].virtual_register;
                            if usage.is_ssa_value(destination)
                                && !is_entry_fixed(function, destination)
                                && (destination.0 as usize) < vreg_count
                            {
                                local_addr[destination.0 as usize] = SlotOffset {
                                    slot_idx: s_idx as u32,
                                    byte_offset,
                                };
                                any_local_addr_root = true;
                            } else {
                                escaped[s_idx] = true;
                                addr_clean[s_idx] = false;
                            }
                        } else {
                            escaped[s_idx] = true;
                            addr_clean[s_idx] = false;
                        }
                    }
                }
                _ if frame_store_byte_size_and_offset(inst.kind).is_some()
                    || frame_load_byte_size_and_offset(inst.kind).is_some() => {}
                _ if inst.kind.local_slot().is_some() => {
                    if let Some(slot) = inst.kind.local_slot() {
                        mark_escaped(escaped, candidate_slots, slot);
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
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
                        && inst.implicit_uses.is_empty() =>
                {
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        0,
                    ));
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2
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
                        && inst.implicit_uses.is_empty() =>
                {
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        byte_offset,
                    ));
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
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
    if any_local_addr_root && !addr_edges.is_empty() {
        if !build_vreg_edge_csr_into(
            vreg_count,
            addr_edges,
            |(source, _, _)| source.0 as usize,
            &mut scratch.csr_offsets,
            &mut scratch.csr_cursor,
            &mut scratch.csr_edge_indices,
        ) {
            index_pool.store_valid(indexes);
            return false;
        }
        let worklist = &mut scratch.worklist;
        worklist.clear();
        for (vreg_index, entry) in local_addr.iter().enumerate() {
            if entry.is_some()
                && scratch.csr_offsets[vreg_index] < scratch.csr_offsets[vreg_index + 1]
            {
                worklist.push(vreg_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let src_index = worklist[head] as usize;
            head += 1;
            let Some((s_idx, base_off)) = local_addr[src_index].get() else {
                continue;
            };
            let start = scratch.csr_offsets[src_index] as usize;
            let end = scratch.csr_offsets[src_index + 1] as usize;
            for &edge_index in &scratch.csr_edge_indices[start..end] {
                let (_, destination, delta) = addr_edges[edge_index as usize];
                let dst_idx = destination.0 as usize;
                if !usage.is_ssa_value(destination)
                    || is_entry_fixed(function, destination)
                    || dst_idx >= vreg_count
                {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    continue;
                }
                let Some(total_off) = base_off.checked_add(delta) else {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    continue;
                };
                let target = SlotOffset {
                    slot_idx: s_idx as u32,
                    byte_offset: total_off,
                };
                if !local_addr[dst_idx].is_some() {
                    local_addr[dst_idx] = target;
                    if scratch.csr_offsets[dst_idx] < scratch.csr_offsets[dst_idx + 1] {
                        worklist.push(dst_idx as u32);
                    }
                } else if local_addr[dst_idx] != target {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    if let Some((other_idx, _)) = local_addr[dst_idx].get() {
                        escaped[other_idx] = true;
                        addr_clean[other_idx] = false;
                    }
                }
            }
        }
    }

    // Any spill-address metadata pointing to a derived local address escapes it.
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            if let Some((s_idx, _)) = lookup_local_addr(local_addr, register) {
                escaped[s_idx] = true;
                never_elide[s_idx] = true;
            }
            if let Some((s_idx, _)) = lookup_local_addr(local_addr, vreg.id) {
                escaped[s_idx] = true;
                never_elide[s_idx] = true;
            }
        }
    }

    // Inspect every use of every `local_addr` register and every terminator
    // structural binding/case to determine which slots stay strictly non-escaping,
    // and collect all read ranges `(start, end)` per slot.
    let max_inst_id = usage.instruction_bound;
    let recognized_slot_inst = &mut scratch.recognized_slot_inst;
    recognized_slot_inst.clear();
    recognized_slot_inst.resize(max_inst_id, false);
    let raw_slot_reads = &mut scratch.raw_slot_reads;
    raw_slot_reads.clear();

    // Protect any instruction referenced by the origin of a virtual register
    // that still has a use, edge transport, or non-SSA definition.
    let has_protected_origin = &mut scratch.has_protected_origin;
    has_protected_origin.clear();
    has_protected_origin.resize(max_inst_id, false);
    for vreg in &function.virtual_registers {
        if let Some(orig) = vreg.origin.origin_instruction()
            && (orig.0 as usize) < max_inst_id
            && (usage.uses_of(vreg.id) > 0
                || !usage.is_ssa_value(vreg.id)
                || !usage.is_not_edge_transported(vreg.id))
        {
            has_protected_origin[orig.0 as usize] = true;
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: packed_slot, ..
            } = inst.kind
                && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                && slot_index(candidate_slots, slot).is_some()
            {
                recognized_slot_inst[inst.id.0 as usize] = true;
                continue;
            }
            if let Some((slot, width, byte_offset)) = frame_store_byte_size_and_offset(inst.kind)
                && let Some(s_idx) = slot_index(candidate_slots, slot)
            {
                if byte_offset.checked_add(width).is_some() {
                    recognized_slot_inst[inst.id.0 as usize] = true;
                } else {
                    escaped[s_idx] = true;
                }
                for operand in &inst.operands {
                    if operand.access != RegisterOperandAccess::Def
                        && let Some((val_slot, _)) =
                            lookup_local_addr(local_addr, operand.virtual_register)
                    {
                        escaped[val_slot] = true;
                    }
                }
                continue;
            }
            if let Some((slot, width, byte_offset)) = frame_load_byte_size_and_offset(inst.kind)
                && let Some(s_idx) = slot_index(candidate_slots, slot)
            {
                if let Some(end) = byte_offset.checked_add(width) {
                    recognized_slot_inst[inst.id.0 as usize] = true;
                    raw_slot_reads.push((s_idx as u32, byte_offset, end));
                } else {
                    escaped[s_idx] = true;
                }
                continue;
            }
            if matches!(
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
            {
                continue;
            }
            if let Some((store_size, store_off)) = pointer_store_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
            {
                // Operand 1 (value stored) must never leak a local address!
                if let Some((val_slot, _)) =
                    lookup_local_addr(local_addr, inst.operands[1].virtual_register)
                {
                    escaped[val_slot] = true;
                }
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(local_addr, inst.operands[0].virtual_register)
                {
                    if addr_off
                        .checked_add(store_off)
                        .and_then(|offset| offset.checked_add(store_size))
                        .is_some()
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }
            if let Some((load_size, load_off)) = pointer_load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
            {
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(local_addr, inst.operands[0].virtual_register)
                {
                    if let Some(total_off) = addr_off.checked_add(load_off)
                        && let Some(end) = total_off.checked_add(load_size)
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                        raw_slot_reads.push((s_idx as u32, total_off, end));
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }
            if inst.kind == SelectedInstructionKind::ZeroBytes
                && inst.operands.len() == 3
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && !inst.operands.iter().any(|operand| operand.early_clobber)
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
            {
                if let Some((cnt_slot, _)) =
                    lookup_local_addr(local_addr, inst.operands[1].virtual_register)
                {
                    escaped[cnt_slot] = true;
                }
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(local_addr, inst.operands[0].virtual_register)
                {
                    let const_len = const_u64
                        .get(inst.operands[1].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                        .and_then(|byte_size| u32::try_from(byte_size).ok());
                    if let Some(len) = const_len
                        && len > 0
                        && addr_off
                            .checked_add(len)
                            .is_some_and(|end| end <= slot_sizes[s_idx])
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }

            // Any other instruction touching a `local_addr` register escapes its slot.
            for operand in &inst.operands {
                if let Some((s_idx, _)) = lookup_local_addr(local_addr, operand.virtual_register) {
                    escaped[s_idx] = true;
                }
            }
        }

        // Terminator operands and successor edges escape any local slot or address they touch.
        for operand in &terminator_instruction(&block.terminator).operands {
            if let Some((s_idx, _)) = lookup_local_addr(local_addr, operand.virtual_register) {
                escaped[s_idx] = true;
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    for reg in [argument, parameter] {
                        if let Some((s_idx, _)) = lookup_local_addr(local_addr, reg) {
                            escaped[s_idx] = true;
                        }
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Unused => {}
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        if let Some((s_idx, _)) = lookup_local_addr(local_addr, argument) {
                            escaped[s_idx] = true;
                        }
                        mark_escaped(escaped, candidate_slots, destination);
                    }
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        match base {
                            SelectedAddressBase::Register(reg) => {
                                if let Some((s_idx, _)) = lookup_local_addr(local_addr, reg) {
                                    escaped[s_idx] = true;
                                }
                            }
                            SelectedAddressBase::Local(slot) => {
                                mark_escaped(escaped, candidate_slots, slot);
                            }
                        }
                        mark_escaped(escaped, candidate_slots, destination);
                    }
                }
            }
            if let Some(case) = &succ.structural_case {
                match case.source {
                    SelectedCaseDispatchSource::Local { slot } => {
                        mark_escaped(escaped, candidate_slots, slot);
                    }
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        if let Some((s_idx, _)) = lookup_local_addr(local_addr, pointer) {
                            escaped[s_idx] = true;
                        }
                    }
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        for reg in [argument, parameter] {
                            if let Some((s_idx, _)) = lookup_local_addr(local_addr, reg) {
                                escaped[s_idx] = true;
                            }
                        }
                    }
                }
            }
        }
    }

    // Any unrecognized memory access referencing a candidate slot escapes it.
    for access in &function.memory_accesses {
        let slot = match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot } => Some(slot),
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
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => None,
        };
        if let Some(slot) = slot
            && let Some(s_idx) = slot_index(candidate_slots, slot)
            && !recognized_slot_inst
                .get(access.instruction.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            escaped[s_idx] = true;
        }
    }

    // For a predecessor-free entry block, find the earliest instruction index in
    // that block at which each slot's address can escape. Before that index, no
    // external pointer can alias the slot, so in-block overwrites kill earlier
    // stores (such as zero-initialization) to that slot even if it escapes later.
    let entry_without_preds = shared_cfg.map_or_else(
        || entry_block_without_predecessors(function),
        |dominators| dominators.entry_idx.filter(|_| !dominators.entry_has_preds),
    );
    let first_escape = &mut scratch.first_escape;
    first_escape.clear();
    let entry_pre_escape_block: Option<usize> = entry_without_preds.and_then(|e_idx| {
        let block = &function.blocks[e_idx];
        let block_len_u32 = u32::try_from(block.instructions.len()).ok()?;
        first_escape.resize(candidate_slots.len(), block_len_u32);
        for (i_pos, inst) in block.instructions.iter().enumerate() {
            let i_pos_u32 = i_pos as u32;
            let is_recognized = recognized_slot_inst
                .get(inst.id.0 as usize)
                .copied()
                .unwrap_or(false);
            if let Some(slot) = inst.kind.local_slot()
                && !is_recognized
                && let Some(s_idx) = slot_index(candidate_slots, slot)
            {
                first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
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
                && lookup_local_addr(local_addr, inst.operands[1].virtual_register).is_some();
            let is_safe_copy_bytes = inst.kind == SelectedInstructionKind::CopyBytes
                && inst.operands.len() == 5
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Use;
            if !is_recognized && !is_safe_copy_bytes {
                for &access_idx in inst_accesses.of(inst.id) {
                    if let SelectedMemoryAccessRole::ReadLocal { slot }
                    | SelectedMemoryAccessRole::WriteLocal { slot } =
                        function.memory_accesses[access_idx as usize].role
                        && let Some(s_idx) = slot_index(candidate_slots, slot)
                    {
                        first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
                    }
                }
            }
            for (op_pos, operand) in inst.operands.iter().enumerate() {
                if operand.access == RegisterOperandAccess::Def {
                    continue;
                }
                let Some((s_idx, _)) = lookup_local_addr(local_addr, operand.virtual_register)
                else {
                    continue;
                };
                let safe_pos = if is_tracked_addr_copy {
                    op_pos == 0
                } else if is_safe_copy_bytes {
                    op_pos == 0 || op_pos == 1
                } else {
                    is_recognized && op_pos == 0
                };
                if !safe_pos {
                    first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
                }
            }
        }
        Some(e_idx)
    });

    if escaped.iter().all(|&is_escaped| is_escaped) && entry_pre_escape_block.is_none() {
        index_pool.store_valid(indexes);
        return false;
    }

    // Build flat CSR read-range table lazily only for non-escaping slots.
    let slot_read_offsets = &mut scratch.slot_read_offsets;
    let slot_read_ranges = &mut scratch.slot_read_ranges;
    slot_read_offsets.clear();
    slot_read_ranges.clear();
    if !raw_slot_reads.is_empty() && escaped.iter().any(|&is_escaped| !is_escaped) {
        if raw_slot_reads.len() > u32::MAX as usize {
            index_pool.store_valid(indexes);
            return false;
        }
        let slot_count = candidate_slots.len();
        slot_read_offsets.resize(slot_count + 1, 0);
        let mut total_kept = 0usize;
        for &(s_idx_u32, _, _) in raw_slot_reads.iter() {
            let s_idx = s_idx_u32 as usize;
            if !escaped[s_idx] {
                slot_read_offsets[s_idx + 1] += 1;
                total_kept += 1;
            }
        }
        if total_kept > 0 {
            for s_idx in 0..slot_count {
                slot_read_offsets[s_idx + 1] += slot_read_offsets[s_idx];
            }
            slot_read_ranges.resize(total_kept, (0u32, 0u32));
            let write_cursor = &mut scratch.write_cursor;
            write_cursor.clear();
            write_cursor.extend_from_slice(&slot_read_offsets[..slot_count]);
            for &(s_idx_u32, start_off, end_off) in raw_slot_reads.iter() {
                let s_idx = s_idx_u32 as usize;
                if !escaped[s_idx] {
                    let write_pos = write_cursor[s_idx] as usize;
                    slot_read_ranges[write_pos] = (start_off, end_off);
                    write_cursor[s_idx] += 1;
                }
            }
        } else {
            slot_read_offsets.clear();
        }
    }

    let deleted = &mut scratch.deleted;
    deleted.clear();
    let merged_term_prov = &mut scratch.merged_term_prov;
    merged_term_prov.clear();
    let merged_host_prov = &mut scratch.merged_host_prov;
    merged_host_prov.clear();
    let mut any_deleted = false;

    let written_after = &mut scratch.written_after;
    written_after.reset(candidate_slots.len());
    let provenance_prefix = &mut scratch.provenance_prefix;
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let can_transfer_edges_to_term = term_accepts_prov
            && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            && matches!(block.terminator, SelectedTerminator::Jump { .. });
        let entry_escape = entry_pre_escape_block
            .filter(|&e_idx| e_idx == block_idx)
            .map(|_| first_escape.as_slice());
        // A surviving non-call instruction in the block (such as `FrameAddress`)
        // can host provenance if the terminator rejects merged provenance.
        let host_pos = if term_accepts_prov {
            None
        } else {
            block.instructions.iter().position(|inst| {
                matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                    && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            })
        };
        let can_merge_prov = term_accepts_prov || host_pos.is_some();
        written_after.clear_all();
        provenance_prefix.reset_block();
        for (i_pos, inst) in block.instructions.iter().enumerate().rev() {
            if is_dse_call_or_barrier(inst.kind) {
                written_after.clear_all();
                continue;
            }
            if inst.kind == SelectedInstructionKind::CopyBytes
                && inst.operands.len() == 5
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Use
            {
                let src_slot = lookup_local_addr(local_addr, inst.operands[0].virtual_register);
                let dst_slot = lookup_local_addr(local_addr, inst.operands[1].virtual_register);
                if let Some((s_src, _)) = src_slot {
                    written_after.clear_slot(s_src);
                }
                if let Some((s_dst, dst_off)) = dst_slot
                    && src_slot.map(|(slot_id, _)| slot_id) != Some(s_dst)
                    && !never_elide[s_dst]
                    && addr_clean[s_dst]
                    && (!escaped[s_dst]
                        || entry_escape.is_some_and(|fe| (i_pos as u32) < fe[s_dst]))
                    && let Some(len) = const_u64
                        .get(inst.operands[2].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                        .and_then(|byte_size| u32::try_from(byte_size).ok())
                    && len > 0
                    && let Some(end) = dst_off.checked_add(len)
                    && end <= slot_sizes[s_dst]
                {
                    written_after.insert(s_dst, dst_off, end);
                }
                continue;
            }

            // Recognized local load invalidates any overlapping `written_after` entries.
            let load_target = if let Some((slot, load_size, load_off)) =
                frame_load_byte_size_and_offset(inst.kind)
            {
                slot_index(candidate_slots, slot).and_then(|s_idx| {
                    load_off
                        .checked_add(load_size)
                        .map(|end| (s_idx, load_off, end))
                })
            } else if let Some((load_size, load_off)) = pointer_load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
            {
                lookup_local_addr(local_addr, inst.operands[0].virtual_register).and_then(
                    |(s_idx, addr_off)| {
                        let start = addr_off.checked_add(load_off)?;
                        let end = start.checked_add(load_size)?;
                        Some((s_idx, start, end))
                    },
                )
            } else {
                None
            };
            if let Some((s_idx, r_start, r_end)) = load_target {
                written_after.remove_overlapping(s_idx, r_start, r_end);
                continue;
            }

            // Recognized local write (`Store`, `Store64`, `Store*Frame`, `PackedStore*`,
            // `PackedStore128Frame`, or constant-size `ZeroBytes`).
            let store_target: Option<(usize, u32, u32, bool)> =
                if let Some((slot, store_size, byte_offset)) =
                    frame_store_byte_size_and_offset(inst.kind)
                {
                    slot_index(candidate_slots, slot).and_then(|s_idx| {
                        byte_offset
                            .checked_add(store_size)
                            .map(|end| (s_idx, byte_offset, end, false))
                    })
                } else if let Some((store_size, byte_offset)) =
                    pointer_store_byte_size_and_offset(inst.kind)
                    && inst.operands.len() == 2
                {
                    lookup_local_addr(local_addr, inst.operands[0].virtual_register).and_then(
                        |(s_idx, addr_off)| {
                            let start = addr_off.checked_add(byte_offset)?;
                            let end = start.checked_add(store_size)?;
                            Some((s_idx, start, end, false))
                        },
                    )
                } else if inst.kind == SelectedInstructionKind::ZeroBytes
                    && inst.operands.len() == 3
                {
                    lookup_local_addr(local_addr, inst.operands[0].virtual_register).and_then(
                        |(s_idx, addr_off)| {
                            let len = const_u64
                                .get(inst.operands[1].virtual_register.0 as usize)
                                .copied()
                                .flatten()
                                .and_then(|byte_size| u32::try_from(byte_size).ok())?;
                            if len == 0 {
                                return None;
                            }
                            let end = addr_off.checked_add(len)?;
                            (end <= slot_sizes[s_idx]).then_some((s_idx, addr_off, end, true))
                        },
                    )
                } else {
                    None
                };

            let Some((s_idx, start, end, is_zero_bytes)) = store_target else {
                // Any other instruction touching a local_addr conservatively clears
                // `written_after` for that slot unless it is a tracked address copy.
                let is_tracked_addr_copy = matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Def
                    && lookup_local_addr(local_addr, inst.operands[1].virtual_register).is_some();
                if !is_tracked_addr_copy {
                    for operand in &inst.operands {
                        if operand.access != RegisterOperandAccess::Def
                            && let Some((touched_idx, _)) =
                                lookup_local_addr(local_addr, operand.virtual_register)
                        {
                            written_after.clear_slot(touched_idx);
                        }
                    }
                }
                continue;
            };

            let non_escaping = !escaped[s_idx];
            let entry_pre_escape = !never_elide[s_idx]
                && addr_clean[s_idx]
                && entry_escape.is_some_and(|fe| (i_pos as u32) < fe[s_idx]);
            if !non_escaping && !entry_pre_escape {
                continue;
            }
            let dead_unread = non_escaping
                && (slot_read_offsets.is_empty()
                    || !slot_read_ranges
                        [slot_read_offsets[s_idx] as usize..slot_read_offsets[s_idx + 1] as usize]
                        .iter()
                        .any(|&(r_start, r_end)| r_start < end && start < r_end));
            let dead_overwritten = written_after.is_covered(s_idx, start, end);
            let clobbers_ok = inst.clobbers.is_empty() || is_zero_bytes;
            let inst_has_work = !inst.provenance.work_slice().is_empty();
            let inst_has_obl = inst.provenance.has_any_obligations();
            let has_obligation_access = inst_accesses.of(inst.id).iter().any(|&access_index| {
                is_obligation_memory_role(&function.memory_accesses[access_index as usize].role)
            });
            let dest_pos = if term_accepts_prov {
                block.instructions.len()
            } else if let Some(h_pos) = host_pos {
                h_pos
            } else {
                i_pos
            };
            let can_delete = (dead_unread || dead_overwritten)
                && clobbers_ok
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && !has_protected_origin[inst.id.0 as usize]
                && !has_obligation_access
                && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
                && (inst.provenance.edges_slice().is_empty() || can_transfer_edges_to_term)
                && (can_merge_prov
                    || (inst.provenance.operations_slice().is_empty()
                        && inst.provenance.values_slice().is_empty()
                        && inst.provenance.edges_slice().is_empty()
                        && !inst_has_work
                        && !inst_has_obl))
                && provenance_prefix.can_move_between(
                    block,
                    &function.boundary_settlements,
                    i_pos,
                    dest_pos,
                    inst_has_work,
                    inst_has_obl,
                );
            let staged = if can_delete {
                if deleted.is_empty() {
                    deleted.resize(max_inst_id, false);
                    merged_term_prov.resize(function.blocks.len(), None);
                    merged_host_prov.resize(function.blocks.len(), None);
                }
                if term_accepts_prov {
                    try_stage_merged_provenance(
                        &mut merged_term_prov[block_idx],
                        &terminator_instruction(&block.terminator).provenance,
                        inst,
                    )
                } else if let Some(h_pos) = host_pos {
                    let mut slot = merged_host_prov[block_idx]
                        .as_ref()
                        .map(|(_, provenance)| provenance.clone());
                    if try_stage_merged_provenance(
                        &mut slot,
                        &block.instructions[h_pos].provenance,
                        inst,
                    ) {
                        if let Some(prov) = slot {
                            merged_host_prov[block_idx] = Some((h_pos, prov));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    true
                }
            } else {
                false
            };
            if staged {
                deleted[inst.id.0 as usize] = true;
                any_deleted = true;
            } else {
                written_after.insert(s_idx, start, end);
            }
        }
    }

    if !any_deleted {
        index_pool.store_valid(indexes);
        return false;
    }

    // Clean up pure SSA producers (`MaterializeI64`, `PackedMaterializeZero`,
    // `CopyI64`, `AddressOffset`) whose last uses were only the deleted dead
    // stores. Leave `FrameAddress` and its `AddressLocal` rows untouched for
    // Stage 07/09.
    let (live_usage, inst_accesses) = indexes.split_usage_and_context();
    for block in &function.blocks {
        for inst in &block.instructions {
            if deleted[inst.id.0 as usize] {
                for operand in &inst.operands {
                    if operand.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(operand.virtual_register);
                    }
                }
            }
        }
    }
    // Pre-index virtual register origins by instruction id so checking for
    // another live attached origin during pure-producer cleanup is O(1) in the
    // common single-vreg case instead of O(V) per instruction.
    let origin_attachments = &mut scratch.origin_attachments;
    origin_attachments.clear();
    origin_attachments.resize(max_inst_id, OriginAttachment::None);
    let multi_origin_entries = &mut scratch.multi_origin_entries;
    multi_origin_entries.clear();
    for vreg in &function.virtual_registers {
        if let Some(orig) = vreg.origin.origin_instruction()
            && (orig.0 as usize) < max_inst_id
        {
            let entry = &mut origin_attachments[orig.0 as usize];
            *entry = match *entry {
                OriginAttachment::None => OriginAttachment::Single(vreg.id),
                OriginAttachment::Single(existing) if existing == vreg.id => {
                    OriginAttachment::Single(existing)
                }
                OriginAttachment::Single(existing) => {
                    multi_origin_entries.push((orig, existing));
                    multi_origin_entries.push((orig, vreg.id));
                    OriginAttachment::Multiple
                }
                OriginAttachment::Multiple => {
                    multi_origin_entries.push((orig, vreg.id));
                    OriginAttachment::Multiple
                }
            };
        }
    }
    if multi_origin_entries.len() > 1 {
        multi_origin_entries.sort_unstable_by_key(|&(inst_id, reg_id)| (inst_id.0, reg_id.0));
        multi_origin_entries.dedup();
    }

    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let can_transfer_edges_to_term = term_accepts_prov
            && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            && matches!(block.terminator, SelectedTerminator::Jump { .. });
        let host_pos = if term_accepts_prov {
            None
        } else {
            block.instructions.iter().position(|inst| {
                !deleted[inst.id.0 as usize]
                    && is_provenance_host_instruction(inst.kind)
                    && matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                    && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            })
        };
        let can_merge_prov = term_accepts_prov || host_pos.is_some();
        provenance_prefix.reset_block();
        for (i_pos, inst) in block.instructions.iter().enumerate().rev() {
            if deleted[inst.id.0 as usize] || inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            {
                continue;
            }
            let def_reg = match inst.kind {
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::PackedMaterializeZero
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber =>
                {
                    inst.operands[0].virtual_register
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber =>
                {
                    inst.operands[1].virtual_register
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                    continue;
                }
            };
            let inst_has_work = !inst.provenance.work_slice().is_empty();
            let inst_has_obl = inst.provenance.has_any_obligations();
            let dest_pos = if term_accepts_prov {
                block.instructions.len()
            } else if let Some(h_pos) = host_pos {
                h_pos
            } else {
                i_pos
            };
            if live_usage.uses_of(def_reg) != 0
                || !live_usage.is_ssa_value(def_reg)
                || is_entry_fixed(function, def_reg)
                || !live_usage.is_not_edge_transported(def_reg)
                || !inst.clobbers.is_empty()
                || !inst.implicit_defs.is_empty()
                || !inst.implicit_uses.is_empty()
                || !inst_accesses.of(inst.id).is_empty()
                || (!inst.provenance.edges_slice().is_empty() && !can_transfer_edges_to_term)
                || !(can_merge_prov
                    || (inst.provenance.operations_slice().is_empty()
                        && inst.provenance.values_slice().is_empty()
                        && inst.provenance.edges_slice().is_empty()
                        && !inst_has_work
                        && !inst_has_obl))
                || !provenance_prefix.can_move_between(
                    block,
                    &function.boundary_settlements,
                    i_pos,
                    dest_pos,
                    inst_has_work,
                    inst_has_obl,
                )
            {
                continue;
            }
            // Verify no other live, non-SSA, or edge-transported vreg has its
            // origin attached to this instruction.
            let is_protected_origin_vreg = |reg: VirtualRegisterId| -> bool {
                live_usage.uses_of(reg) > 0
                    || !live_usage.is_ssa_value(reg)
                    || !live_usage.is_not_edge_transported(reg)
            };
            let other_origin_live = match origin_attachments[inst.id.0 as usize] {
                OriginAttachment::None => false,
                OriginAttachment::Single(only_vreg) => {
                    only_vreg != def_reg && is_protected_origin_vreg(only_vreg)
                }
                OriginAttachment::Multiple => {
                    let start = multi_origin_entries.partition_point(|&(id, _)| id.0 < inst.id.0);
                    multi_origin_entries[start..]
                        .iter()
                        .take_while(|&&(id, _)| id == inst.id)
                        .any(|&(_, reg_id)| reg_id != def_reg && is_protected_origin_vreg(reg_id))
                }
            };
            if !other_origin_live {
                let staged = if term_accepts_prov {
                    try_stage_merged_provenance(
                        &mut merged_term_prov[block_idx],
                        &terminator_instruction(&block.terminator).provenance,
                        inst,
                    )
                } else if let Some(h_pos) = host_pos {
                    let mut slot = merged_host_prov[block_idx]
                        .as_ref()
                        .map(|(_, provenance)| provenance.clone());
                    if try_stage_merged_provenance(
                        &mut slot,
                        &block.instructions[h_pos].provenance,
                        inst,
                    ) {
                        if let Some(prov) = slot {
                            merged_host_prov[block_idx] = Some((h_pos, prov));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    true
                };
                if !staged {
                    continue;
                }
                deleted[inst.id.0 as usize] = true;
                for operand in &inst.operands {
                    if operand.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(operand.virtual_register);
                    }
                }
            }
        }
    }

    flush_merged_terminator_provenance(function, merged_term_prov);
    for (block_idx, host_opt) in merged_host_prov.drain(..).enumerate() {
        if let Some((h_pos, prov)) = host_opt {
            function.blocks[block_idx].instructions[h_pos].provenance = prov;
        }
    }
    let accesses_changed = remove_deleted_instructions(function, deleted);
    index_pool.store_after_mutation(indexes, accesses_changed);
    true
}
