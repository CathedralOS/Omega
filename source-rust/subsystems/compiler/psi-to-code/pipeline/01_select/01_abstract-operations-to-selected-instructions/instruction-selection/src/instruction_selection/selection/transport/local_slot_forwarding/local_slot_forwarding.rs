// Forward local-slot stores and exact-width loads into later loads, and
// eliminate dead stores to non-escaping or pre-escape entry local slots.

use super::{
    CfgDominators, CleanupIndexPool, InstructionAccessIndex, ProvenanceBarrierPrefix,
    RegisterUsage, apply_substitutions, entry_block_without_predecessors,
    flush_merged_terminator_provenance, is_entry_fixed, is_non_writing_instruction,
    is_obligation_memory_role, is_plain_store_with_explicit_writes,
    preserves_exact_arithmetic_provenance, remove_deleted_instructions, resolve_substitution,
    same_register_class_and_type, terminator_accepts_merged_provenance,
    terminator_is_pure_transfer, try_stage_merged_provenance,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockOrigin,
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstructionKind, SelectedMemoryAccessRole, SelectedStructuralTransport,
    SelectedTerminator, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerValue, ScalarType};

#[derive(Clone, Copy)]
struct TrackedLocalValue {
    slot: LocalStorageSlotId,
    offset: u32,                 // Byte offset from the start of `slot`.
    size: u32,                   // Exact access width in bytes (1, 2, 4, or 8).
    register: VirtualRegisterId, // SSA or edge-only register holding the stored or loaded value.
    from_exact_load: bool, // True when produced by an exact-width Load{8,16,32,64}, so upper carrier bits already match a same-width reload even for signed narrow integers.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotWriteBlock {
    Unwritten,
    SingleBlock(u32),
    MultipleBlocks,
}

impl SlotWriteBlock {
    #[inline]
    fn record(&mut self, block_index: u32) {
        *self = match *self {
            Self::Unwritten => Self::SingleBlock(block_index),
            Self::SingleBlock(existing) if existing == block_index => Self::SingleBlock(existing),
            Self::SingleBlock(_) | Self::MultipleBlocks => Self::MultipleBlocks,
        };
    }
}

#[derive(Clone, Copy)]
struct SlotDominatorSafety {
    slot: LocalStorageSlotId,
    escaped: bool,
    write_block: SlotWriteBlock,
}

/// Returns `true` when `block` is an `EdgeTransfer` bridge jumping into its
/// `EdgeTransferContinuation` target. Bridge construction has already emitted
/// every `WholeValue`, `Address`, and `ScalarReference` store into
/// `block.instructions`, so the continuation `Jump` performs no extra writes
/// to `destination`.
#[inline]
fn is_materialized_edge_transfer_edge(
    block: &selected_instructions::SelectedBlock,
    successor: &selected_instructions::SelectedSuccessor,
) -> bool {
    matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
        && successor.role == selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
}

fn compute_multi_pred_slot_safety_into(
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    local_addr: &[Option<(LocalStorageSlotId, u32)>],
    slots: &mut Vec<LocalStorageSlotId>,
    summaries: &mut Vec<SlotDominatorSafety>,
) {
    slots.clear();
    summaries.clear();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let Some(slot) = inst.kind.local_slot() {
                slots.push(slot);
            }
        }
    }
    if slots.is_empty() {
        return;
    }
    if slots.len() > 1 {
        if !slots.is_sorted() {
            slots.sort_unstable();
        }
        slots.dedup();
    }
    summaries.extend(slots.iter().map(|&slot| SlotDominatorSafety {
        slot,
        escaped: false,
        write_block: SlotWriteBlock::Unwritten,
    }));
    let slot_index_of = |slot: LocalStorageSlotId| -> Option<usize> {
        if slots.len() <= 8 {
            slots.iter().position(|&candidate| candidate == slot)
        } else {
            slots.binary_search(&slot).ok()
        }
    };
    let lookup_addr = |register: VirtualRegisterId| -> Option<(usize, u32)> {
        let (slot, byte_offset) = local_addr.get(register.0 as usize).copied().flatten()?;
        Some((slot_index_of(slot)?, byte_offset))
    };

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
            if let Some(slot_index) = slot_index_of(slot) {
                summaries[slot_index].escaped = true;
            }
        }
    }
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            if let Some((slot_index, _)) = lookup_addr(register) {
                summaries[slot_index].escaped = true;
            }
            if let Some((slot_index, _)) = lookup_addr(vreg.id) {
                summaries[slot_index].escaped = true;
            }
        }
    }

    let find_block_index = |target_block: selected_instructions::SelectedBlockId| -> Option<u32> {
        function
            .blocks
            .iter()
            .position(|candidate| candidate.id == target_block)
            .and_then(|position| u32::try_from(position).ok())
    };

    for (block_index, block) in function.blocks.iter().enumerate() {
        let Ok(block_index_u32) = u32::try_from(block_index) else {
            for summary in summaries.iter_mut() {
                summary.escaped = true;
            }
            return;
        };
        for inst in &block.instructions {
            let mut recognized = false;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if let Some(slot_index) = slot_index_of(slot) {
                        let clean = inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.implicit_defs.is_empty()
                            && usage.is_ssa_value(inst.operands[0].virtual_register)
                            && !is_entry_fixed(function, inst.operands[0].virtual_register)
                            && local_addr
                                .get(inst.operands[0].virtual_register.0 as usize)
                                .copied()
                                .flatten()
                                == Some((slot, byte_offset));
                        if clean {
                            recognized = true;
                        } else {
                            summaries[slot_index].escaped = true;
                        }
                    }
                }
                SelectedInstructionKind::Store8Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Store16Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Store32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::StoreFloat64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedStore128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedStore128FramePair {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedStore256Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedStore512Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                } => {
                    if let Some(slot_index) = slot_index_of(slot) {
                        summaries[slot_index].write_block.record(block_index_u32);
                        recognized = true;
                    }
                    for operand in &inst.operands {
                        if operand.access != RegisterOperandAccess::Def
                            && let Some((value_slot_index, _)) =
                                lookup_addr(operand.virtual_register)
                        {
                            summaries[value_slot_index].escaped = true;
                        }
                    }
                }
                SelectedInstructionKind::Load8Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Load16Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Load32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::LoadFloat64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedLoad128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedLoad128FramePair {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedLoad256Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::PackedLoad512Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                } => {
                    if slot_index_of(slot).is_some() {
                        recognized = true;
                    }
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. } => {
                    let delta =
                        if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind {
                            byte_offset
                        } else {
                            0
                        };
                    let clean_form = inst.operands.len() == 2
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
                        && inst.implicit_uses.is_empty();
                    if clean_form
                        && let Some((source_slot_index, source_offset)) =
                            lookup_addr(inst.operands[0].virtual_register)
                    {
                        let destination = inst.operands[1].virtual_register;
                        let destination_ok = usage.is_ssa_value(destination)
                            && !is_entry_fixed(function, destination)
                            && source_offset.checked_add(delta).is_some_and(|expected| {
                                local_addr.get(destination.0 as usize).copied().flatten()
                                    == Some((slots[source_slot_index], expected))
                            });
                        if destination_ok {
                            recognized = true;
                        } else {
                            summaries[source_slot_index].escaped = true;
                        }
                    } else {
                        for operand in &inst.operands {
                            if let Some((slot_index, _)) = lookup_addr(operand.virtual_register) {
                                summaries[slot_index].escaped = true;
                            }
                        }
                    }
                }
                SelectedInstructionKind::Store {
                    byte_size: 1 | 2 | 4 | 8,
                    ..
                }
                | SelectedInstructionKind::PackedStore32 { .. }
                | SelectedInstructionKind::PackedStore64 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Use
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty() =>
                {
                    if let Some((value_slot_index, _)) =
                        lookup_addr(inst.operands[1].virtual_register)
                    {
                        summaries[value_slot_index].escaped = true;
                    }
                    if let Some((destination_slot_index, _)) =
                        lookup_addr(inst.operands[0].virtual_register)
                    {
                        summaries[destination_slot_index]
                            .write_block
                            .record(block_index_u32);
                        recognized = true;
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty() =>
                {
                    if lookup_addr(inst.operands[0].virtual_register).is_some() {
                        recognized = true;
                    }
                }
                SelectedInstructionKind::ZeroBytes
                    if inst.operands.len() == 3
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Use
                        && inst.operands[2].access == RegisterOperandAccess::Def
                        && !inst.operands.iter().any(|operand| operand.early_clobber)
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    if let Some((count_slot_index, _)) =
                        lookup_addr(inst.operands[1].virtual_register)
                    {
                        summaries[count_slot_index].escaped = true;
                    }
                    if let Some((destination_slot_index, _)) =
                        lookup_addr(inst.operands[0].virtual_register)
                    {
                        summaries[destination_slot_index]
                            .write_block
                            .record(block_index_u32);
                        recognized = true;
                    }
                }
                _ => {
                    if let Some(slot) = inst.kind.local_slot()
                        && let Some(slot_index) = slot_index_of(slot)
                    {
                        summaries[slot_index].escaped = true;
                    }
                    for operand in &inst.operands {
                        if let Some((slot_index, _)) = lookup_addr(operand.virtual_register) {
                            summaries[slot_index].escaped = true;
                        }
                    }
                }
            }
            for &access_index in inst_accesses.of(inst.id) {
                match function.memory_accesses[access_index as usize].role {
                    SelectedMemoryAccessRole::WriteLocal { slot } => {
                        if let Some(slot_index) = slot_index_of(slot) {
                            summaries[slot_index].write_block.record(block_index_u32);
                            if !recognized {
                                summaries[slot_index].escaped = true;
                            }
                        }
                    }
                    SelectedMemoryAccessRole::ReadLocal { slot } => {
                        if !recognized && let Some(slot_index) = slot_index_of(slot) {
                            summaries[slot_index].escaped = true;
                        }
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
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                }
            }
        }

        for operand in &terminator_instruction(&block.terminator).operands {
            if let Some((slot_index, _)) = lookup_addr(operand.virtual_register) {
                summaries[slot_index].escaped = true;
            }
        }
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let successor_block_index = find_block_index(successor.block);
            let materialized_edge_transfer = is_materialized_edge_transfer_edge(block, successor);
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    for register in [argument, parameter] {
                        if let Some((slot_index, _)) = lookup_addr(register) {
                            summaries[slot_index].escaped = true;
                        }
                    }
                }
            }
            for binding in &successor.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Unused => {}
                    SelectedStructuralTransport::WholeValue { destination, .. } => {
                        // `WholeValue` reads bytes from `argument` without leaking its
                        // stack address and writes `destination` on entry to `successor.block`
                        // unless already materialized inside an `EdgeTransfer` bridge.
                        if !materialized_edge_transfer
                            && let Some(destination_slot_index) = slot_index_of(destination)
                        {
                            if let Some(target_block_index) = successor_block_index {
                                summaries[destination_slot_index]
                                    .write_block
                                    .record(target_block_index);
                            } else {
                                summaries[destination_slot_index].escaped = true;
                            }
                        }
                    }
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        match base {
                            SelectedAddressBase::Register(register) => {
                                if let Some((slot_index, _)) = lookup_addr(register) {
                                    summaries[slot_index].escaped = true;
                                }
                            }
                            SelectedAddressBase::Local(slot) => {
                                if let Some(slot_index) = slot_index_of(slot) {
                                    summaries[slot_index].escaped = true;
                                }
                            }
                        }
                        if !materialized_edge_transfer
                            && let Some(destination_slot_index) = slot_index_of(destination)
                        {
                            if let Some(target_block_index) = successor_block_index {
                                summaries[destination_slot_index]
                                    .write_block
                                    .record(target_block_index);
                            } else {
                                summaries[destination_slot_index].escaped = true;
                            }
                        }
                    }
                }
            }
            if let Some(case) = &successor.structural_case {
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        for register in [argument, parameter] {
                            if let Some((slot_index, _)) = lookup_addr(register) {
                                summaries[slot_index].escaped = true;
                            }
                        }
                    }
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum OriginAttachment {
    None,
    Single(VirtualRegisterId),
    Multiple,
}

const NO_SLOT_INDEX: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct SlotOffset {
    pub(super) slot_idx: u32,
    pub(super) byte_offset: u32,
}

impl SlotOffset {
    pub(super) const NONE: Self = Self {
        slot_idx: NO_SLOT_INDEX,
        byte_offset: 0,
    };

    #[inline]
    pub(super) fn is_some(self) -> bool {
        self.slot_idx != NO_SLOT_INDEX
    }

    #[inline]
    pub(super) fn get(self) -> Option<(usize, u32)> {
        (self.slot_idx != NO_SLOT_INDEX).then_some((self.slot_idx as usize, self.byte_offset))
    }
}

#[derive(Default)]
pub(super) struct SlotIntervalTracker {
    slots: Vec<Vec<(u32, u32)>>,
    dirty: Vec<u32>,
    is_dirty: Vec<bool>,
}

impl SlotIntervalTracker {
    #[inline]
    pub(super) fn reset(&mut self, slot_count: usize) {
        self.clear_all();
        if self.slots.len() < slot_count {
            self.slots.resize_with(slot_count, Vec::new);
            self.is_dirty.resize(slot_count, false);
        }
    }

    #[inline]
    pub(super) fn clear_all(&mut self) {
        for slot_idx in self.dirty.drain(..) {
            let index = slot_idx as usize;
            self.slots[index].clear();
            self.is_dirty[index] = false;
        }
    }

    #[inline]
    pub(super) fn clear_slot(&mut self, slot_idx: usize) {
        self.slots[slot_idx].clear();
    }

    pub(super) fn remove_overlapping(&mut self, slot_idx: usize, r_start: u32, r_end: u32) {
        let ranges = &mut self.slots[slot_idx];
        if !ranges.is_empty() {
            ranges.retain(|&(w_start, w_end)| !(w_start < r_end && r_start < w_end));
        }
    }

    #[inline]
    pub(super) fn is_covered(&self, slot_idx: usize, start: u32, end: u32) -> bool {
        if start >= end {
            return false;
        }
        let ranges = &self.slots[slot_idx];
        if ranges.is_empty() {
            return false;
        }
        let pos = ranges.partition_point(|&(w_start, _)| w_start <= start);
        pos > 0 && ranges[pos - 1].1 >= end
    }

    pub(super) fn insert(&mut self, slot_idx: usize, start: u32, end: u32) {
        if start >= end {
            return;
        }
        if !self.is_dirty[slot_idx] {
            self.is_dirty[slot_idx] = true;
            self.dirty.push(slot_idx as u32);
        }
        let ranges = &mut self.slots[slot_idx];
        let first = ranges.partition_point(|&(_, w_end)| w_end < start);
        let mut merged_start = start;
        let mut merged_end = end;
        let mut last = first;
        while last < ranges.len() && ranges[last].0 <= merged_end {
            merged_start = merged_start.min(ranges[last].0);
            merged_end = merged_end.max(ranges[last].1);
            last += 1;
        }
        if first == last {
            ranges.push((merged_start, merged_end));
            if first + 1 < ranges.len() {
                ranges[first..].rotate_right(1);
            }
        } else {
            ranges[first] = (merged_start, merged_end);
            if last > first + 1 {
                ranges.drain((first + 1)..last);
            }
        }
    }
}

/// Worker-local reusable buffers shared sequentially between
/// `forward_local_slot_loads_with_cfg_scratch` and
/// `eliminate_dead_local_slot_stores_with_indexes`.
#[derive(Default)]
pub(super) struct LocalSlotScratch {
    csr_offsets: Vec<u32>,
    csr_cursor: Vec<u32>,
    csr_edge_indices: Vec<u32>,
    worklist: Vec<u32>,
    known_zero_ext_bytes: Vec<u8>,
    copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)>,
    in_worklist: Vec<bool>,
    fixed_use_assigned: Vec<bool>,
    slot_safety: Vec<SlotDominatorSafety>,
    block_has_call: Vec<bool>,
    call_reach_mark: Vec<u32>,
    call_reach_stack: Vec<u32>,
    stored_pool: Vec<Vec<TrackedLocalValue>>,
    fwd_local_addr: Vec<Option<(LocalStorageSlotId, u32)>>,
    param_ptr: Vec<bool>,
    addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    param_edges: Vec<(VirtualRegisterId, VirtualRegisterId)>,
    substitutions: Vec<Option<VirtualRegisterId>>,
    deleted: Vec<bool>,
    merged_term_prov: Vec<Option<selected_instructions::SelectedInstructionProvenance>>,
    provenance_prefix: ProvenanceBarrierPrefix,
    visited: Vec<bool>,
    candidate_slots: Vec<LocalStorageSlotId>,
    const_u64: Vec<Option<u64>>,
    slot_sizes: Vec<u32>,
    escaped: Vec<bool>,
    never_elide: Vec<bool>,
    addr_clean: Vec<bool>,
    dse_local_addr: Vec<SlotOffset>,
    recognized_slot_inst: Vec<bool>,
    raw_slot_reads: Vec<(u32, u32, u32)>,
    has_protected_origin: Vec<bool>,
    first_escape: Vec<u32>,
    slot_read_offsets: Vec<u32>,
    slot_read_ranges: Vec<(u32, u32)>,
    write_cursor: Vec<u32>,
    merged_host_prov: Vec<Option<(usize, selected_instructions::SelectedInstructionProvenance)>>,
    written_after: SlotIntervalTracker,
    origin_attachments: Vec<OriginAttachment>,
    multi_origin_entries: Vec<(
        selected_instructions::SelectedInstructionId,
        VirtualRegisterId,
    )>,
}

fn inst_belongs_to_foreign_call(
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
    instruction: &selected_instructions::SelectedInstruction,
) -> bool {
    !sorted_foreign_ops.is_empty()
        && !instruction.provenance.operations_slice().is_empty()
        && instruction
            .provenance
            .operations_slice()
            .iter()
            .any(|op| sorted_foreign_ops.binary_search(op).is_ok())
}

fn load_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((1, byte_offset)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((2, byte_offset)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((8, byte_offset)),
        _ => None,
    }
}

fn zero_extended_width_for_constant(value: IntegerValue) -> u8 {
    let unsigned = match value {
        IntegerValue::Unsigned(v) => v,
        IntegerValue::Signed(v) if v >= 0 => v as u128,
        IntegerValue::Signed(_) => return 8,
    };
    if unsigned <= u128::from(u8::MAX) {
        1
    } else if unsigned <= u128::from(u16::MAX) {
        2
    } else if unsigned <= u128::from(u32::MAX) {
        4
    } else {
        8
    }
}

fn compute_known_zero_extended_bytes_into(
    function: &SelectedFunction,
    usage: &RegisterUsage,
    width: &mut Vec<u8>,
    copy_edges: &mut Vec<(VirtualRegisterId, VirtualRegisterId)>,
    in_worklist: &mut Vec<bool>,
    worklist: &mut Vec<u32>,
    csr_offsets: &mut Vec<u32>,
    csr_cursor: &mut Vec<u32>,
    csr_edge_indices: &mut Vec<u32>,
) {
    let vreg_count = function.virtual_registers.len();
    width.clear();
    width.extend(
        function
            .virtual_registers
            .iter()
            .map(|vreg| match vreg.scalar_type {
                ScalarType::BooleanBits(width) => u8::try_from(width.bytes()).unwrap_or(8),
                ScalarType::Integer(int) if int.sign() == IntegerSign::Unsigned => match int.bits()
                {
                    Some(8) => 1,
                    Some(16) => 2,
                    Some(32) => 4,
                    _ => 8,
                },
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
                ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => 8,
            }),
    );
    copy_edges.clear();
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
                    let destination_register = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(destination_register)
                        && (destination_register.0 as usize) < vreg_count
                    {
                        let w = zero_extended_width_for_constant(value);
                        width[destination_register.0 as usize] =
                            width[destination_register.0 as usize].min(w);
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.implicit_defs.is_empty() =>
                {
                    let destination_register = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(destination_register)
                        && (destination_register.0 as usize) < vreg_count
                    {
                        let w = match inst.kind {
                            SelectedInstructionKind::Load8 { .. } => 1,
                            SelectedInstructionKind::Load16 { .. } => 2,
                            SelectedInstructionKind::LoadPacked { .. }
                            | SelectedInstructionKind::StorePacked { .. }
                            | SelectedInstructionKind::Store { .. }
                            | SelectedInstructionKind::AddressOffset { .. }
                            | SelectedInstructionKind::ByteViewAddress
                            | SelectedInstructionKind::Load8Indexed
                            | SelectedInstructionKind::Load16Indexed
                            | SelectedInstructionKind::Load32Indexed
                            | SelectedInstructionKind::Load64Indexed
                            | SelectedInstructionKind::LoadIndexed { .. }
                            | SelectedInstructionKind::StoreIndexed { .. }
                            | SelectedInstructionKind::CompareMemI64 { .. }
                            | SelectedInstructionKind::CompareMemI64Immediate { .. }
                            | SelectedInstructionKind::AddMemI64 { .. }
                            | SelectedInstructionKind::Load64 { .. }
                            | SelectedInstructionKind::Load64Pair { .. }
                            | SelectedInstructionKind::Store64Pair { .. }
                            | SelectedInstructionKind::Load32 { .. }
                            | SelectedInstructionKind::Store64 { .. }
                            | SelectedInstructionKind::ImageAddress { .. }
                            | SelectedInstructionKind::MaterializeI64 { .. }
                            | SelectedInstructionKind::CopyI64
                            | selected_instructions::selected_instruction_family!(packed_memory)
                            | selected_instructions::selected_instruction_family!(packed_float)
                            | selected_instructions::selected_instruction_family!(
                                packed_integer_arithmetic
                            )
                            | selected_instructions::selected_instruction_family!(packed_shifts)
                            | selected_instructions::selected_instruction_family!(
                                packed_width_changes
                            )
                            | selected_instructions::selected_instruction_family!(
                                packed_permutation
                            )
                            | selected_instructions::selected_instruction_family!(packed_bitwise)
                            | selected_instructions::selected_instruction_family!(
                                packed_register
                            )
                            | selected_instructions::selected_instruction_family!(scalar_float)
                            | selected_instructions::selected_instruction_family!(system)
                            | selected_instructions::selected_instruction_family!(byte_sequence)
                            | selected_instructions::selected_instruction_family!(frame_access)
                            | selected_instructions::selected_instruction_family!(branch)
                            | selected_instructions::selected_instruction_family!(call_return)
                            | selected_instructions::selected_instruction_family!(comparison)
                            | selected_instructions::selected_instruction_family!(bit_count)
                            | selected_instructions::selected_instruction_family!(shift)
                            | selected_instructions::selected_instruction_family!(extension)
                            | selected_instructions::selected_instruction_family!(bitwise)
                            | selected_instructions::selected_instruction_family!(division)
                            | selected_instructions::selected_instruction_family!(
                                integer_arithmetic
                            ) => 4,
                        };
                        width[destination_register.0 as usize] =
                            width[destination_register.0 as usize].min(w);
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
                    let source_register = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if source_register != destination_register
                        && usage.is_ssa_value(destination_register)
                    {
                        copy_edges.push((source_register, destination_register));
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
    if !copy_edges.is_empty()
        && build_vreg_edge_csr_into(
            vreg_count,
            copy_edges,
            |(source_register, _)| source_register.0 as usize,
            csr_offsets,
            csr_cursor,
            csr_edge_indices,
        )
    {
        in_worklist.clear();
        in_worklist.resize(vreg_count, false);
        worklist.clear();
        for (vreg_index, &w) in width.iter().enumerate() {
            if w < 8 && csr_offsets[vreg_index] < csr_offsets[vreg_index + 1] {
                in_worklist[vreg_index] = true;
                worklist.push(vreg_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let source_index = worklist[head] as usize;
            head += 1;
            in_worklist[source_index] = false;
            let source_width = width[source_index];
            let start = csr_offsets[source_index] as usize;
            let end = csr_offsets[source_index + 1] as usize;
            for &edge_index in &csr_edge_indices[start..end] {
                let destination_index = copy_edges[edge_index as usize].1.0 as usize;
                if destination_index < vreg_count && source_width < width[destination_index] {
                    width[destination_index] = source_width;
                    if csr_offsets[destination_index] < csr_offsets[destination_index + 1]
                        && !in_worklist[destination_index]
                    {
                        in_worklist[destination_index] = true;
                        worklist.push(destination_index as u32);
                    }
                }
            }
        }
    }
}

fn build_vreg_edge_csr_into<T>(
    vreg_count: usize,
    edges: &[T],
    edge_src: impl Fn(&T) -> usize,
    offsets: &mut Vec<u32>,
    cursor: &mut Vec<u32>,
    edge_indices: &mut Vec<u32>,
) -> bool {
    if vreg_count > u32::MAX as usize || edges.len() > u32::MAX as usize {
        return false;
    }
    offsets.clear();
    offsets.resize(vreg_count + 1, 0);
    for edge in edges {
        let src_index = edge_src(edge);
        if src_index < vreg_count {
            offsets[src_index + 1] += 1;
        }
    }
    for vreg_index in 0..vreg_count {
        offsets[vreg_index + 1] += offsets[vreg_index];
    }
    let total_edges = offsets[vreg_count] as usize;
    cursor.clear();
    cursor.extend_from_slice(&offsets[..vreg_count]);
    edge_indices.clear();
    edge_indices.resize(total_edges, 0);
    for (edge_index, edge) in edges.iter().enumerate() {
        let src_index = edge_src(edge);
        if src_index < vreg_count {
            let write_slot = cursor[src_index] as usize;
            edge_indices[write_slot] = edge_index as u32;
            cursor[src_index] += 1;
        }
    }
    true
}

fn can_take_return_fixed_use(
    function: &SelectedFunction,
    virtual_register_id: VirtualRegisterId,
) -> bool {
    let Some(vreg) = function
        .virtual_registers
        .get(virtual_register_id.0 as usize)
    else {
        return false;
    };
    !matches!(
        vreg.origin,
        VirtualRegisterOrigin::InstructionScratch { .. } | VirtualRegisterOrigin::ActivationOwner
    )
}

fn invalidate_range(
    stored: &mut Vec<TrackedLocalValue>,
    slot: LocalStorageSlotId,
    offset: u32,
    size: u32,
) {
    let end = offset.saturating_add(size);
    stored.retain(|entry| {
        !(entry.slot == slot
            && entry.offset < end
            && offset < entry.offset.saturating_add(entry.size))
    });
}

fn resolve_if_active(
    virtual_register_id: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    if substitutions.is_empty() {
        virtual_register_id
    } else {
        resolve_substitution(virtual_register_id, substitutions)
    }
}

/// Forward local-slot stores (`Store64` and 1/2/4/8-byte `Store` writes through
/// a local-slot `FrameAddress` / `AddressOffset`) and repeated exact-width local
/// loads into later `Load8`/`Load16`/`Load32`/`Load64` reads of the same
/// `(slot, offset, width)` within the same block or across single-predecessor
/// pure control-flow edges when no intervening call, opaque write, or
/// overlapping store can alter that slot.
#[cfg(test)]
pub(super) fn forward_local_slot_loads(
    function: &mut SelectedFunction,
    shared_cfg: &mut Option<CfgDominators>,
) -> bool {
    let foreign_ops = super::collect_sorted_foreign_call_operations(function);
    let mut index_pool = CleanupIndexPool::default();
    let mut reusable_cfg = None;
    let mut cfg_scratch = super::dominators_and_mutability::CfgDomScratch::default();
    let mut local_slot_scratch = LocalSlotScratch::default();
    forward_local_slot_loads_with_cfg_scratch(
        function,
        shared_cfg,
        &mut reusable_cfg,
        &mut cfg_scratch,
        &mut index_pool,
        &foreign_ops,
        &mut local_slot_scratch,
    )
}

pub(super) fn forward_local_slot_loads_with_cfg_scratch(
    function: &mut SelectedFunction,
    shared_cfg: &mut Option<CfgDominators>,
    reusable_cfg: &mut Option<CfgDominators>,
    cfg_scratch: &mut super::dominators_and_mutability::CfgDomScratch,
    index_pool: &mut CleanupIndexPool,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
    scratch: &mut LocalSlotScratch,
) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut has_local_addr = false;
    let mut has_store = false;
    let mut local_load_count = 0u8;
    let mut has_narrow_load = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_addr = true,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_store = true,
                SelectedInstructionKind::Store {
                    byte_size: 1 | 2 | 4 | 8,
                    ..
                } => {
                    has_store = true;
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. } => {
                    local_load_count = local_load_count.saturating_add(1);
                    has_narrow_load = true;
                }
                SelectedInstructionKind::Load64 { .. } => {
                    local_load_count = local_load_count.saturating_add(1);
                }
                SelectedInstructionKind::LoadPacked { .. }
                | SelectedInstructionKind::StorePacked { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::AddressOffset { .. }
                | SelectedInstructionKind::ByteViewAddress
                | SelectedInstructionKind::Load8Indexed
                | SelectedInstructionKind::Load16Indexed
                | SelectedInstructionKind::Load32Indexed
                | SelectedInstructionKind::Load64Indexed
                | SelectedInstructionKind::LoadIndexed { .. }
                | SelectedInstructionKind::StoreIndexed { .. }
                | SelectedInstructionKind::CompareMemI64 { .. }
                | SelectedInstructionKind::CompareMemI64Immediate { .. }
                | SelectedInstructionKind::AddMemI64 { .. }
                | SelectedInstructionKind::Load64Pair { .. }
                | SelectedInstructionKind::Store64Pair { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::ImageAddress { .. }
                | SelectedInstructionKind::MaterializeI64 { .. }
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
            if has_local_addr && has_narrow_load && (has_store || local_load_count >= 2) {
                break;
            }
        }
        if has_local_addr && has_narrow_load && (has_store || local_load_count >= 2) {
            break;
        }
    }
    if !has_local_addr || local_load_count == 0 || (!has_store && local_load_count < 2) {
        return false;
    }

    let mut indexes = index_pool.take_or_rebuild(function);
    let usage = &indexes.usage;

    // Map every SSA `FrameAddress { slot: Local(slot), byte_offset }` (and SSA
    // `CopyI64` / `AddressOffset` derivations of it) to `(slot, byte_offset)`,
    // and track SSA pointers derived from entry `StructuralParameter`s (which
    // point to caller-owned storage and cannot alias any function-local slot).
    let local_addr = &mut scratch.fwd_local_addr;
    local_addr.clear();
    local_addr.resize(vreg_count, None);
    let param_ptr = &mut scratch.param_ptr;
    param_ptr.clear();
    param_ptr.resize(vreg_count, false);
    let mut has_param_ptr = false;
    for vreg in &function.virtual_registers {
        if matches!(
            vreg.origin,
            VirtualRegisterOrigin::StructuralParameter { .. }
        ) && usage.is_ssa_value(vreg.id)
            && (vreg.id.0 as usize) < vreg_count
        {
            param_ptr[vreg.id.0 as usize] = true;
            has_param_ptr = true;
        }
    }
    let addr_edges = &mut scratch.addr_edges;
    addr_edges.clear();
    let param_edges = &mut scratch.param_edges;
    param_edges.clear();
    let mut has_local_addr_root = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        local_addr[dst.0 as usize] = Some((slot, byte_offset));
                        has_local_addr_root = true;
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
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, 0));
                        if has_param_ptr {
                            param_edges.push((src, dst));
                        }
                    }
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
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, byte_offset));
                        if has_param_ptr {
                            param_edges.push((src, dst));
                        }
                    }
                }
                SelectedInstructionKind::ByteViewAddress
                | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                | SelectedInstructionKind::ShiftedAluI64 {
                    op: selected_instructions::ShiftedAluOp::Add,
                    ..
                } if has_param_ptr
                    && inst.operands.len() == 3
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[2].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[2].early_clobber
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::MultiplyAddI64
                    if has_param_ptr
                        && inst.operands.len() == 4
                        && inst.operands[2].access == RegisterOperandAccess::Use
                        && inst.operands[3].access == RegisterOperandAccess::Def
                        && inst.operands[2].fixed_view.is_none()
                        && inst.operands[3].fixed_view.is_none()
                        && inst.operands[2].tied_to.is_none()
                        && inst.operands[3].tied_to.is_none()
                        && !inst.operands[2].early_clobber
                        && !inst.operands[3].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[2].virtual_register;
                    let dst = inst.operands[3].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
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
    if !has_local_addr_root {
        index_pool.store_valid(indexes);
        return false;
    }
    if !addr_edges.is_empty()
        && build_vreg_edge_csr_into(
            vreg_count,
            addr_edges,
            |(src, _, _)| src.0 as usize,
            &mut scratch.csr_offsets,
            &mut scratch.csr_cursor,
            &mut scratch.csr_edge_indices,
        )
    {
        let worklist = &mut scratch.worklist;
        worklist.clear();
        for (vreg_index, slot_entry) in local_addr.iter().enumerate() {
            if slot_entry.is_some()
                && scratch.csr_offsets[vreg_index] < scratch.csr_offsets[vreg_index + 1]
            {
                worklist.push(vreg_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let src_index = worklist[head] as usize;
            head += 1;
            let Some((slot, off)) = local_addr[src_index] else {
                continue;
            };
            let start = scratch.csr_offsets[src_index] as usize;
            let end = scratch.csr_offsets[src_index + 1] as usize;
            for &edge_index in &scratch.csr_edge_indices[start..end] {
                let (_, dst, delta) = addr_edges[edge_index as usize];
                let dst_idx = dst.0 as usize;
                if dst_idx < vreg_count
                    && local_addr[dst_idx].is_none()
                    && let Some(new_off) = off.checked_add(delta)
                {
                    local_addr[dst_idx] = Some((slot, new_off));
                    if scratch.csr_offsets[dst_idx] < scratch.csr_offsets[dst_idx + 1] {
                        worklist.push(dst_idx as u32);
                    }
                }
            }
        }
    }
    if has_param_ptr
        && !param_edges.is_empty()
        && build_vreg_edge_csr_into(
            vreg_count,
            param_edges,
            |(src, _)| src.0 as usize,
            &mut scratch.csr_offsets,
            &mut scratch.csr_cursor,
            &mut scratch.csr_edge_indices,
        )
    {
        let worklist = &mut scratch.worklist;
        worklist.clear();
        for (vreg_index, &is_param) in param_ptr.iter().enumerate() {
            if is_param && scratch.csr_offsets[vreg_index] < scratch.csr_offsets[vreg_index + 1] {
                worklist.push(vreg_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let src_index = worklist[head] as usize;
            head += 1;
            let start = scratch.csr_offsets[src_index] as usize;
            let end = scratch.csr_offsets[src_index + 1] as usize;
            for &edge_index in &scratch.csr_edge_indices[start..end] {
                let dst_idx = param_edges[edge_index as usize].1.0 as usize;
                if dst_idx < vreg_count && !param_ptr[dst_idx] {
                    param_ptr[dst_idx] = true;
                    if scratch.csr_offsets[dst_idx] < scratch.csr_offsets[dst_idx + 1] {
                        worklist.push(dst_idx as u32);
                    }
                }
            }
        }
    }

    if !has_local_addr_root {
        index_pool.store_valid(indexes);
        return false;
    }

    if has_narrow_load {
        compute_known_zero_extended_bytes_into(
            function,
            usage,
            &mut scratch.known_zero_ext_bytes,
            &mut scratch.copy_edges,
            &mut scratch.in_worklist,
            &mut scratch.worklist,
            &mut scratch.csr_offsets,
            &mut scratch.csr_cursor,
            &mut scratch.csr_edge_indices,
        );
    } else {
        scratch.known_zero_ext_bytes.clear();
    }
    let known_zero_ext_bytes = scratch.known_zero_ext_bytes.as_slice();
    let fixed_use_assigned = &mut scratch.fixed_use_assigned;
    fixed_use_assigned.clear();
    fixed_use_assigned
        .extend((0..vreg_count).map(|i| usage.has_fixed_operand(VirtualRegisterId(i as u32))));

    let cfg = shared_cfg.get_or_insert_with(|| {
        CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
    });
    let has_multi_pred_block = (0..function.blocks.len())
        .any(|idx| Some(idx) != cfg.entry_idx && cfg.edge_pred_count(idx) > 1);
    if has_multi_pred_block {
        compute_multi_pred_slot_safety_into(
            function,
            &indexes.inst_accesses,
            &indexes.usage,
            local_addr,
            &mut scratch.candidate_slots,
            &mut scratch.slot_safety,
        );
    } else {
        scratch.slot_safety.clear();
    }
    let slot_safety = scratch.slot_safety.as_slice();
    let block_has_call = &mut scratch.block_has_call;
    block_has_call.clear();
    let mut any_block_has_call = false;
    let call_reach_mark = &mut scratch.call_reach_mark;
    call_reach_mark.clear();
    let call_reach_stack = &mut scratch.call_reach_stack;
    call_reach_stack.clear();
    let mut call_reach_epoch = 0u32;
    if has_multi_pred_block && !slot_safety.is_empty() {
        block_has_call.reserve(function.blocks.len());
        for block in &function.blocks {
            let has_call = block
                .instructions
                .iter()
                .any(|inst| inst.kind.is_call_or_barrier())
                || terminator_instruction(&block.terminator)
                    .kind
                    .is_call_or_barrier();
            any_block_has_call |= has_call;
            block_has_call.push(has_call);
        }
        if any_block_has_call {
            call_reach_mark.resize(function.blocks.len(), 0u32);
        }
    }

    let substitutions = &mut scratch.substitutions;
    substitutions.clear();
    let deleted = &mut scratch.deleted;
    deleted.clear();
    let merged_term_prov = &mut scratch.merged_term_prov;
    merged_term_prov.clear();
    let mut any_forwarded = false;

    struct ForwardCtx<'a> {
        function: &'a SelectedFunction,
        indexes: &'a mut super::SharedCleanupIndexes,
        known_zero_ext_bytes: &'a [u8],
        fixed_use_assigned: &'a mut [bool],
        local_addr: &'a [Option<(LocalStorageSlotId, u32)>],
        param_ptr: &'a [bool],
        sorted_foreign_ops: &'a [semantic_vocabulary::OperationId],
        cfg: &'a CfgDominators,
        slot_safety: &'a [SlotDominatorSafety],
        any_block_has_call: bool,
        block_has_call: &'a [bool],
        call_reach_mark: &'a mut [u32],
        call_reach_stack: &'a mut Vec<u32>,
        call_reach_epoch: &'a mut u32,
        substitutions: &'a mut Vec<Option<VirtualRegisterId>>,
        deleted: &'a mut Vec<bool>,
        merged_term_prov: &'a mut Vec<Option<selected_instructions::SelectedInstructionProvenance>>,
        provenance_prefix: &'a mut ProvenanceBarrierPrefix,
        stored_pool: &'a mut Vec<Vec<TrackedLocalValue>>,
        any_forwarded: &'a mut bool,
    }

    fn is_call_free_from_idom(parent: usize, child: usize, ctx: &mut ForwardCtx<'_>) -> bool {
        if !ctx.any_block_has_call {
            return true;
        }
        let child_preds = ctx.cfg.preds(child);
        if child_preds.len() == 1 && child_preds[0] as usize == parent {
            return true;
        }
        // Walk backwards from `child`'s predecessors to `parent`; if any
        // intermediate block on any path from `parent` to `child` (including
        // loop backedges into `child`) contains a call or barrier, avoid
        // extending tracked local values across that call into `child`.
        *ctx.call_reach_epoch = ctx.call_reach_epoch.wrapping_add(1);
        if *ctx.call_reach_epoch == 0 {
            ctx.call_reach_mark.fill(0);
            *ctx.call_reach_epoch = 1;
        }
        let epoch = *ctx.call_reach_epoch;
        ctx.call_reach_mark[parent] = epoch;
        ctx.call_reach_stack.clear();
        for &pred_u32 in child_preds {
            let pred_idx = pred_u32 as usize;
            if ctx.call_reach_mark[pred_idx] != epoch {
                ctx.call_reach_mark[pred_idx] = epoch;
                ctx.call_reach_stack.push(pred_u32);
            }
        }
        while let Some(block_u32) = ctx.call_reach_stack.pop() {
            let block_index = block_u32 as usize;
            if ctx.block_has_call[block_index] {
                return false;
            }
            for &predecessor_u32 in ctx.cfg.preds(block_index) {
                let predecessor_index = predecessor_u32 as usize;
                if ctx.call_reach_mark[predecessor_index] != epoch {
                    ctx.call_reach_mark[predecessor_index] = epoch;
                    ctx.call_reach_stack.push(predecessor_u32);
                }
            }
        }
        true
    }

    fn scan_block(block_idx: usize, stored: &mut Vec<TrackedLocalValue>, ctx: &mut ForwardCtx<'_>) {
        let block = &ctx.function.blocks[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let can_transfer_edges_to_term = term_accepts_prov
            && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            && matches!(block.terminator, SelectedTerminator::Jump { .. });
        let mut stored_reg_bloom: u64 = 0;
        for entry in stored.iter() {
            stored_reg_bloom |= 1u64 << (entry.register.0 & 63);
        }
        ctx.provenance_prefix.reset_block();
        for (pos, inst) in block.instructions.iter().enumerate() {
            match inst.kind {
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if byte_offset.checked_add(8).is_some() {
                        invalidate_range(stored, slot, byte_offset, 8);
                        if !inst.operands.is_empty()
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.operands[1..]
                                .iter()
                                .all(|op| op.access == RegisterOperandAccess::Def)
                            && inst.implicit_defs.is_empty()
                        {
                            let val = resolve_if_active(
                                inst.operands[0].virtual_register,
                                ctx.substitutions,
                            );
                            if ctx.indexes.usage.is_ssa_value(val)
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.indexes.usage.has_tied_use(val)
                                && !ctx.indexes.usage.has_fixed_operand(val)
                                && ctx.indexes.usage.is_not_edge_transported(val)
                            {
                                stored_reg_bloom |= 1u64 << (val.0 & 63);
                                stored.push(TrackedLocalValue {
                                    slot,
                                    offset: byte_offset,
                                    size: 8,
                                    register: val,
                                    from_exact_load: false,
                                });
                            }
                        }
                    } else {
                        stored.retain(|entry| entry.slot != slot);
                    }
                    continue;
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty() =>
                {
                    let ptr =
                        resolve_if_active(inst.operands[0].virtual_register, ctx.substitutions);
                    if let Some((slot, addr_off)) =
                        ctx.local_addr.get(ptr.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(byte_offset)
                        && total_off.checked_add(u32::from(byte_size)).is_some()
                    {
                        let size = u32::from(byte_size);
                        invalidate_range(stored, slot, total_off, size);
                        if matches!(byte_size, 1 | 2 | 4 | 8)
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && !inst.operands[1].early_clobber
                        {
                            let val = resolve_if_active(
                                inst.operands[1].virtual_register,
                                ctx.substitutions,
                            );
                            if ctx.indexes.usage.is_ssa_value(val)
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.indexes.usage.has_tied_use(val)
                                && !ctx.indexes.usage.has_fixed_operand(val)
                                && ctx.indexes.usage.is_not_edge_transported(val)
                            {
                                stored_reg_bloom |= 1u64 << (val.0 & 63);
                                stored.push(TrackedLocalValue {
                                    slot,
                                    offset: total_off,
                                    size,
                                    register: val,
                                    from_exact_load: false,
                                });
                            }
                        }
                        continue;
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

            if let Some((load_size, load_off)) = load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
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
                let base = resolve_if_active(inst.operands[0].virtual_register, ctx.substitutions);
                let dst = inst.operands[1].virtual_register;
                if let Some((slot, addr_off)) =
                    ctx.local_addr.get(base.0 as usize).copied().flatten()
                    && let Some(total_off) = addr_off.checked_add(load_off)
                {
                    let dst_return_fixed_uses = ctx.indexes.usage.return_fixed_uses(dst);
                    let dst_only_unfixed_or_single_return_fixed =
                        !ctx.indexes.usage.is_non_return_fixed(dst) && dst_return_fixed_uses <= 1;
                    let needs_return_fixed = dst_return_fixed_uses > 0;
                    let matched_entry = if !stored.is_empty()
                        && ctx.indexes.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.indexes.usage.has_tied_use(dst)
                        && dst_only_unfixed_or_single_return_fixed
                        && ctx.indexes.usage.is_not_edge_transported(dst)
                    {
                        stored.iter().copied().find(|entry| {
                            entry.slot == slot
                                && entry.offset == total_off
                                && entry.size == load_size
                                && same_register_class_and_type(ctx.function, entry.register, dst)
                                && preserves_exact_arithmetic_provenance(
                                    ctx.function,
                                    &ctx.indexes.usage,
                                    dst,
                                    entry.register,
                                )
                                && (entry.from_exact_load
                                    || load_size == 8
                                    || u32::from(
                                        ctx.known_zero_ext_bytes
                                            .get(entry.register.0 as usize)
                                            .copied()
                                            .unwrap_or(8),
                                    ) <= load_size)
                                && (!needs_return_fixed
                                    || (can_take_return_fixed_use(ctx.function, entry.register)
                                        && ctx.fixed_use_assigned.get(entry.register.0 as usize)
                                            == Some(&false)))
                        })
                    } else {
                        None
                    };
                    if let Some(entry) = matched_entry {
                        let inst_has_work = !inst.provenance.work_slice().is_empty();
                        let inst_has_obl = inst.provenance.has_any_obligations();
                        let has_obligation_access =
                            ctx.indexes.inst_accesses.of(inst.id).iter().any(|&idx| {
                                is_obligation_memory_role(
                                    &ctx.function.memory_accesses[idx as usize].role,
                                )
                            });
                        let is_edge_structural_observation =
                            matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                                && matches!(
                                    ctx.function
                                        .virtual_registers
                                        .get(dst.0 as usize)
                                        .map(|vreg| vreg.origin),
                                    Some(VirtualRegisterOrigin::StructuralObservation { .. })
                                );
                        let can_forward = (inst.provenance.edges_slice().is_empty()
                            || can_transfer_edges_to_term)
                            && !is_edge_structural_observation
                            && !has_obligation_access
                            && (term_accepts_prov
                                || (inst.provenance.operations_slice().is_empty()
                                    && inst.provenance.values_slice().is_empty()
                                    && inst.provenance.edges_slice().is_empty()
                                    && !inst_has_work
                                    && !inst_has_obl))
                            && ctx.provenance_prefix.can_move_between(
                                block,
                                &ctx.function.boundary_settlements,
                                pos,
                                block.instructions.len(),
                                inst_has_work,
                                inst_has_obl,
                            )
                            && (!inst_belongs_to_foreign_call(ctx.sorted_foreign_ops, inst)
                                || (matches!(slot, LocalStorageSlotId::Structural { .. })
                                    && inst.provenance.values_slice().is_empty()
                                    && matches!(
                                        ctx.function
                                            .virtual_registers
                                            .get(dst.0 as usize)
                                            .map(|vreg| vreg.origin),
                                        Some(VirtualRegisterOrigin::AbiTransport { .. })
                                    )))
                            && !ctx
                                .indexes
                                .origin_index_has_other(ctx.function, inst.id, dst);
                        if can_forward {
                            if ctx.substitutions.is_empty() {
                                ctx.substitutions
                                    .resize(ctx.function.virtual_registers.len(), None);
                                ctx.deleted
                                    .resize(ctx.indexes.usage.instruction_bound, false);
                                ctx.merged_term_prov.resize(ctx.function.blocks.len(), None);
                            }
                            if !term_accepts_prov
                                || try_stage_merged_provenance(
                                    &mut ctx.merged_term_prov[block_idx],
                                    &terminator_instruction(&block.terminator).provenance,
                                    inst,
                                )
                            {
                                if needs_return_fixed
                                    && let Some(flag) =
                                        ctx.fixed_use_assigned.get_mut(entry.register.0 as usize)
                                {
                                    *flag = true;
                                }
                                ctx.substitutions[dst.0 as usize] = Some(entry.register);
                                ctx.deleted[inst.id.0 as usize] = true;
                                *ctx.any_forwarded = true;
                                continue;
                            }
                        }
                    }
                    // Record unforwarded local loads so later identical reads in
                    // the same block or single-predecessor children reuse `dst`.
                    if !stored.is_empty() && (stored_reg_bloom & (1u64 << (dst.0 & 63))) != 0 {
                        stored.retain(|entry| entry.register != dst);
                    }
                    if ctx.indexes.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.indexes.usage.has_tied_use(dst)
                        && !ctx.indexes.usage.has_fixed_operand(dst)
                        && ctx.indexes.usage.is_not_edge_transported(dst)
                    {
                        if !stored.is_empty() {
                            stored.retain(|entry| {
                                !(entry.slot == slot
                                    && entry.offset == total_off
                                    && entry.size == load_size)
                            });
                        }
                        stored_reg_bloom |= 1u64 << (dst.0 & 63);
                        stored.push(TrackedLocalValue {
                            slot,
                            offset: total_off,
                            size: load_size,
                            register: dst,
                            from_exact_load: true,
                        });
                    }
                    continue;
                }
            }

            if stored.is_empty() {
                continue;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && (stored_reg_bloom & (1u64 << (op.virtual_register.0 & 63))) != 0
                {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
            if is_non_writing_instruction(inst.kind) {
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore256 { .. }
                    | SelectedInstructionKind::PackedStore512 { .. }
            ) && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && let Some(ptr_op) = inst.operands.first()
                && ptr_op.access == RegisterOperandAccess::Use
            {
                let ptr = resolve_if_active(ptr_op.virtual_register, ctx.substitutions);
                if ctx.param_ptr.get(ptr.0 as usize).copied().unwrap_or(false) {
                    continue;
                }
            }
            let indices = ctx.indexes.inst_accesses.of(inst.id);
            if !is_plain_store_with_explicit_writes(
                inst.kind,
                &ctx.function.memory_accesses,
                indices,
            ) {
                stored.clear();
                continue;
            }
            for &idx in indices {
                match ctx.function.memory_accesses[idx as usize].role {
                    SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                    SelectedMemoryAccessRole::WriteLocal { slot } => {
                        stored.retain(|entry| entry.slot != slot);
                    }
                    // An indexed write may hit local backing storage even when
                    // it leaves the view descriptor unchanged. Only the proven
                    // local offsets and caller-owned pointers above can narrow
                    // which cached bytes survive the write.
                    SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::ReadReturnedView { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::ReadBacking
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::ReadBackingSpan
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::ReadLocal { .. } => {
                        stored.clear();
                        break;
                    }
                }
            }
        }
    }

    fn walk_dom_tree(
        block_idx: usize,
        mut stored: Vec<TrackedLocalValue>,
        ctx: &mut ForwardCtx<'_>,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        scan_block(block_idx, &mut stored, ctx);
        if ctx.cfg.dom_children(block_idx).is_empty() {
            if stored.capacity() > 0 {
                stored.clear();
                ctx.stored_pool.push(stored);
            }
            return;
        }
        let block = &ctx.function.blocks[block_idx];
        let term = terminator_instruction(&block.terminator);
        // Pure control-flow terminators (`Jump` / `ConditionalBranch*`) record
        // the program counter (`rip` / `pc`) in `implicit_defs` on real
        // targets; they never write local storage slots or clobber tracked
        // virtual registers (`term.clobbers` and explicit defs are checked
        // separately).
        let can_propagate = !stored.is_empty()
            && terminator_is_pure_transfer(&block.terminator)
            && term.clobbers.is_empty()
            && ctx.indexes.inst_accesses.of(term.id).is_empty();
        if can_propagate {
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
        }
        let succs = if can_propagate && !stored.is_empty() {
            crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator)
        } else {
            crate::instruction_selection::selection::transport::TerminatorSuccessors::empty()
        };
        let entry_idx = ctx.cfg.entry_idx;
        let child_count = ctx.cfg.dom_children(block_idx).len();
        for child_pos in 0..child_count {
            let child_idx = ctx.cfg.dom_children(block_idx)[child_pos] as usize;
            let child_block_id = ctx.function.blocks[child_idx].id;
            let child_stored = if can_propagate
                && !stored.is_empty()
                && Some(child_idx) != entry_idx
            {
                if ctx.cfg.edge_pred_count(child_idx) == 1
                    && let Some(succ) = succs.iter().find(|s| s.block == child_block_id)
                {
                    let mut next = if child_pos + 1 == child_count {
                        std::mem::take(&mut stored)
                    } else {
                        let mut buf = ctx.stored_pool.pop().unwrap_or_default();
                        buf.clear();
                        buf.extend_from_slice(&stored);
                        buf
                    };
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers { parameter, .. } =
                            binding.transport
                        {
                            next.retain(|entry| entry.register != parameter);
                        }
                    }
                    // An `EdgeTransfer` bridge block has already materialized every
                    // `WholeValue`, `Address`, and `ScalarReference` write into its
                    // destination slot inside `block.instructions`; `scan_block`
                    // already recorded those exact stores and invalidated prior
                    // bytes, while the continuation `Jump` itself performs no write.
                    // Fail closed on non-bridge edges whose structural bindings were
                    // not materialized in the predecessor block body.
                    if !is_materialized_edge_transfer_edge(block, succ) {
                        for binding in &succ.structural_bindings {
                            match binding.transport {
                                SelectedStructuralTransport::Unused => {}
                                SelectedStructuralTransport::WholeValue { destination, .. }
                                | SelectedStructuralTransport::Address { destination, .. }
                                | SelectedStructuralTransport::ScalarReference {
                                    destination,
                                    ..
                                } => {
                                    next.retain(|entry| entry.slot != destination);
                                }
                            }
                        }
                    }
                    if let Some(case) = &succ.structural_case {
                        for payload in &case.payloads {
                            match payload.transport {
                                SelectedCasePayloadTransport::Registers { parameter, .. }
                                | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                    next.retain(|entry| entry.register != parameter);
                                }
                                SelectedCasePayloadTransport::Unused => {}
                            }
                        }
                    }
                    next
                } else if ctx.cfg.edge_pred_count(child_idx) > 1
                    && !ctx.slot_safety.is_empty()
                    && is_call_free_from_idom(block_idx, child_idx, ctx)
                {
                    // For a call-free multi-predecessor dominated child (join block
                    // or loop header), every `block_idx`-avoiding path from `block_idx`
                    // to `child_idx` consists solely of vertices strictly dominated by
                    // `block_idx`. A strictly non-escaping slot whose only write block
                    // dominates `block_idx` (or that is never written) cannot be
                    // modified on any such path, and tracked SSA registers cannot be
                    // redefined on edges. Avoiding cross-call propagation prevents
                    // extending local-slot live ranges across caller-saved clobbers.
                    let mut buf = ctx.stored_pool.pop().unwrap_or_default();
                    buf.clear();
                    for &entry in &stored {
                        let summary_idx = if ctx.slot_safety.len() <= 8 {
                            ctx.slot_safety
                                .iter()
                                .position(|summary| summary.slot == entry.slot)
                        } else {
                            ctx.slot_safety
                                .binary_search_by_key(&entry.slot, |summary| summary.slot)
                                .ok()
                        };
                        if summary_idx.is_some_and(|idx| {
                            let summary = ctx.slot_safety[idx];
                            !summary.escaped
                                && match summary.write_block {
                                    SlotWriteBlock::Unwritten => true,
                                    SlotWriteBlock::SingleBlock(write_block) => {
                                        ctx.cfg.dominates(write_block as usize, block_idx)
                                    }
                                    SlotWriteBlock::MultipleBlocks => false,
                                }
                        }) {
                            buf.push(entry);
                        }
                    }
                    buf
                } else {
                    let mut buf = ctx.stored_pool.pop().unwrap_or_default();
                    buf.clear();
                    buf
                }
            } else {
                let mut buf = ctx.stored_pool.pop().unwrap_or_default();
                buf.clear();
                buf
            };
            walk_dom_tree(child_idx, child_stored, ctx, visited);
        }
        if stored.capacity() > 0 {
            stored.clear();
            ctx.stored_pool.push(stored);
        }
    }

    let mut ctx = ForwardCtx {
        function,
        indexes: &mut indexes,
        known_zero_ext_bytes,
        fixed_use_assigned,
        local_addr,
        param_ptr,
        sorted_foreign_ops,
        cfg,
        slot_safety,
        any_block_has_call,
        block_has_call: block_has_call.as_slice(),
        call_reach_mark: call_reach_mark.as_mut_slice(),
        call_reach_stack,
        call_reach_epoch: &mut call_reach_epoch,
        substitutions,
        deleted,
        merged_term_prov,
        provenance_prefix: &mut scratch.provenance_prefix,
        stored_pool: &mut scratch.stored_pool,
        any_forwarded: &mut any_forwarded,
    };

    let visited = &mut scratch.visited;
    visited.clear();
    visited.resize(function.blocks.len(), false);
    if let Some(entry_idx) = cfg.entry_idx {
        let mut root_buf = ctx.stored_pool.pop().unwrap_or_default();
        root_buf.clear();
        walk_dom_tree(entry_idx, root_buf, &mut ctx, visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut stored = ctx.stored_pool.pop().unwrap_or_default();
            stored.clear();
            scan_block(block_idx, &mut stored, &mut ctx);
            if stored.capacity() > 0 {
                stored.clear();
                ctx.stored_pool.push(stored);
            }
        }
    }

    if !any_forwarded {
        index_pool.store_valid(indexes);
        return false;
    }

    // Resolve transitive substitution chains before rewriting uses.
    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, substitutions));
        }
    }
    apply_substitutions(function, substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    let accesses_changed = remove_deleted_instructions(function, deleted);
    index_pool.store_after_mutation(indexes, accesses_changed);
    true
}

#[path = "dead_store_elimination.rs"]
mod dead_store_elimination;
#[cfg(test)]
#[path = "tests.rs"]
mod tests;

#[cfg(test)]
pub(super) use dead_store_elimination::eliminate_dead_local_slot_stores;
pub(super) use dead_store_elimination::eliminate_dead_local_slot_stores_with_indexes;
