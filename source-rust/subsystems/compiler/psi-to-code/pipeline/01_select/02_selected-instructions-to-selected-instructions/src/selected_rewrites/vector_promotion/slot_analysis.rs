// Local-slot escape analysis and dead edge-transfer structural-binding cleanup
// for `vector_promotion`, identifying local frame slots safe for register
// promotion and clearing stale structural bindings once their slots go dead.

use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

/// Reusable scratch tables for `collect_multi_def_vregs*`.
#[derive(Default)]
pub(super) struct MultiDefScratch {
    def_counts: StampMap<usize>,
    block_entry_param_seen: StampSet,
}

pub(super) fn visit_multi_def_vregs_with_scratch(
    function: &SelectedFunction,
    scratch: &mut MultiDefScratch,
    on_multi_def: impl FnMut(VirtualRegisterId),
) {
    visit_definitions(function, scratch, on_multi_def, |_, _, _| {});
}

pub(super) fn visit_definitions(
    function: &SelectedFunction,
    scratch: &mut MultiDefScratch,
    mut on_multi_def: impl FnMut(VirtualRegisterId),
    mut observe: impl FnMut(&SelectedBlock, usize, &SelectedInstruction),
) {
    scratch.def_counts.clear();
    scratch.block_entry_param_seen.clear();
    let def_counts = &mut scratch.def_counts;
    let block_entry_param_seen = &mut scratch.block_entry_param_seen;
    let mut record = |id: VirtualRegisterId| {
        let count = def_counts.get_or_insert_with(id.0, || 0);
        *count += 1;
        if *count == 2 {
            on_multi_def(id);
        }
    };
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && block_entry_param_seen.insert(reg.id.0))
        {
            record(reg.id);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && block_entry_param_seen.insert(register.0)
                {
                    record(register);
                }
            });
        }
        for (index, instruction) in block_instructions(block).enumerate() {
            observe(block, index, instruction);
            for op in &instruction.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    record(op.virtual_register);
                }
            }
        }
    }
}

pub(super) fn collect_multi_def_vregs_into(
    function: &SelectedFunction,
    scratch: &mut MultiDefScratch,
    multi: &mut VregSet,
) {
    multi.clear();
    visit_multi_def_vregs_with_scratch(function, scratch, |id| {
        multi.insert(id);
    });
}

pub(super) fn collect_multi_def_vregs(function: &SelectedFunction) -> VregSet {
    let mut scratch = MultiDefScratch::default();
    let mut multi = VregSet::new();
    collect_multi_def_vregs_into(function, &mut scratch, &mut multi);
    multi
}

#[derive(Default)]
pub(super) struct SlotScratch {
    result: SlotAnalysis,
    touched_slots_buf: ScratchArena<LocalStorageSlotId>,
    escaped_buf: ScratchArena<LocalStorageSlotId>,
    escaped: FlatSet<LocalStorageSlotId>,
    ptr_to_slot_global: VregMap<(usize, LocalStorageSlotId, u32)>,
    ptr_roots: ScratchArena<VirtualRegisterId>,
    ptr_edges: ScratchArena<(usize, VirtualRegisterId, VirtualRegisterId, u32)>,
    block_id_to_idx: StampMap<usize>,
    const_vregs: StampMap<u64>,
}

#[derive(Default)]
pub(super) struct SlotAnalysis {
    pub(super) non_escaping_slots: FlatSet<LocalStorageSlotId>, // local slots whose addresses never escape and stay within slot bounds
    pub(super) structural_edge_read_slots: FlatMap<usize, FlatSet<LocalStorageSlotId>>, // block_idx -> local slots read by outgoing direct structural edges
}

fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    block_id_to_index: &StampMap<usize>,
    target: SelectedBlockId,
) -> Option<usize> {
    if !blocks_sorted {
        return block_id_to_index.get(target.0).copied();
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

#[cfg(test)]
pub(super) fn analyze_non_escaping_slots(
    function: &SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
) -> SlotAnalysis {
    let mut scratch = SlotScratch::default();
    scratch.analyze(function, slot_sizes, multi_def_vregs);
    scratch.result
}

impl SlotScratch {
    pub(super) fn empty(&mut self) -> &mut SlotAnalysis {
        self.result.non_escaping_slots.clear();
        self.result.structural_edge_read_slots.clear();
        &mut self.result
    }

    pub(super) fn analyze(
        &mut self,
        function: &SelectedFunction,
        slot_sizes: &SlotMap<usize>,
        multi_def_vregs: &VregSet,
    ) -> &mut SlotAnalysis {
        self.result.non_escaping_slots.clear();
        self.result.structural_edge_read_slots.clear();
        if function.local_storage_slots.is_empty() {
            return &mut self.result;
        }
        let touched_slots_buf = self.touched_slots_buf.reset();
        let escaped_buf = self.escaped_buf.reset();
        let structural_edge_read_slots = &mut self.result.structural_edge_read_slots;
        let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
        let block_id_to_index = &mut self.block_id_to_idx;
        block_id_to_index.clear();
        if !blocks_sorted {
            for (block_index, block) in function.blocks.iter().enumerate() {
                block_id_to_index.insert(block.id.0, block_index);
            }
        }

        for (&slot, &size) in slot_sizes.iter() {
            let candidate = matches!(
                slot,
                LocalStorageSlotId::Structural { .. }
                    | LocalStorageSlotId::StructuralParameter { .. }
                    | LocalStorageSlotId::Inlined { .. }
                    | LocalStorageSlotId::StructuralBlockParameter { .. }
                    | LocalStorageSlotId::EdgeSnapshot { .. }
            );
            // After call inlining a 128-bit scalar may be used only as two
            // independent 64-bit lanes. Subject those slots to the same pointer
            // escape and edge checks before forwarding their virtual registers.
            let candidate =
                candidate || (size == 16 && matches!(slot, LocalStorageSlotId::WideScalar { .. }));
            // Size is only a bounds check. Pointer facts store one offset per
            // derived register and dead-store liveness splits ranges at actual
            // access endpoints. Neither table has an entry for every byte.
            if !candidate || size == 0 {
                escaped_buf.push(slot);
            }
        }

        // A foreign call's result home is checked store-for-store against its
        // evaluated plan when frames are built (`structural_result_capture`), so
        // even a descriptor half the block never reads, such as a scalar
        // reference's codec forwarded only as an address, must stay written.
        for record in &function.normalized_foreign_calls {
            if let Some((operation, result)) = record
                .call
                .result
                .structural_home()
                .and_then(|home| home.operation_result())
            {
                escaped_buf.push(LocalStorageSlotId::Structural {
                    operation,
                    place: result.place,
                });
            }
        }

        // Track slots referenced directly, record structural_bindings boundary
        // reads/writes, and disallow terminator/hosted slot uses.
        for (block_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                match inst.kind.slot_ref() {
                    Some(selected_instructions::InstructionSlotRef::Frame(
                        selected_instructions::FrameSlotAccess {
                            slot: FrameStorageSlotId::Local(s),
                            byte_offset,
                            access: selected_instructions::FrameSlotAccessKind::Address,
                        },
                    )) => {
                        touched_slots_buf.push(s);
                        let size = slot_sizes.get(&s).copied().unwrap_or(0);
                        if size == 0
                            || (byte_offset as usize) > size
                            || inst.operands.len() != 1
                            || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                        {
                            escaped_buf.push(s);
                        }
                    }
                    Some(selected_instructions::InstructionSlotRef::Frame(
                        selected_instructions::FrameSlotAccess {
                            slot: FrameStorageSlotId::Local(s),
                            byte_offset,
                            access:
                                selected_instructions::FrameSlotAccessKind::Load { byte_width }
                                | selected_instructions::FrameSlotAccessKind::Store { byte_width },
                        },
                    )) => {
                        touched_slots_buf.push(s);
                        let size = slot_sizes.get(&s).copied().unwrap_or(0);
                        if byte_width == 0
                            || (byte_offset as usize)
                                .checked_add(usize::from(byte_width))
                                .is_none_or(|end| end > size)
                        {
                            escaped_buf.push(s);
                        }
                    }
                    Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                        slot,
                        ..
                    }) => {
                        escaped_buf.push(slot);
                    }
                    Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {}
                }
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(s) = term.kind.local_slot() {
                escaped_buf.push(s);
            }
            for succ in terminator_successors(&block.terminator) {
                if matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                    // EdgeTransfer blocks have already materialized their structural_bindings
                    // and structural_case loads as explicit instructions in the block body.
                    continue;
                }
                if let Some(case) = &succ.structural_case
                    && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                        case.source
                {
                    // A direct structural_case edge reads the dispatched sum from `slot`
                    // without explicit loads in the predecessor block body.
                    escaped_buf.push(slot);
                }
                if succ.structural_bindings.is_empty() {
                    continue;
                }
                let target_index = lookup_block_pos(
                    &function.blocks,
                    blocks_sorted,
                    block_id_to_index,
                    succ.block,
                );
                for sb in &succ.structural_bindings {
                    match sb.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(s),
                            destination,
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Local(s),
                            destination,
                            ..
                        } => {
                            // Direct Address/ScalarReference bindings publish `s`'s address into
                            // `destination` (or read its descriptor), so successor blocks may
                            // alias `s` through `destination`.
                            escaped_buf.push(s);
                            structural_edge_read_slots
                                .entry(block_idx)
                                .or_default()
                                .insert(s);
                            if target_index.is_none() {
                                escaped_buf.push(destination);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::WholeValue {
                            destination,
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::Address {
                            destination,
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            destination,
                            ..
                        } => {
                            if target_index.is_none() {
                                escaped_buf.push(destination);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
            }
        }

        let escaped = &mut self.escaped;
        escaped.clear();
        escaped.extend(escaped_buf.drain(..));
        let escaped_tail_buf = escaped_buf;
        // Track local pointers across all blocks (single-def SSA FrameAddress -> CopyI64 / AddressOffset)
        // and ensure no pointer escapes to a terminator, stored value, call, or unsupported op.
        let ptr_to_slot_global = &mut self.ptr_to_slot_global;
        ptr_to_slot_global.clear();
        let ptr_roots = self.ptr_roots.reset();
        let ptr_edges = self.ptr_edges.reset();
        let mut needs_const_vregs = false;
        for (block_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                // Single pass collects FrameAddress roots, CopyI64/AddressOffset edges, and checks whether const_vregs is needed.
                if let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } = &inst.kind
                    && let FrameStorageSlotId::Local(s) = packed_slot.expand()
                    && !escaped.contains(&s)
                    && inst.operands.len() == 1
                    && !multi_def_vregs.contains(&inst.operands[0].virtual_register)
                {
                    let destination_register = inst.operands[0].virtual_register;
                    if ptr_to_slot_global.get(&destination_register).is_none() {
                        ptr_roots.push(destination_register);
                    }
                    ptr_to_slot_global.insert(destination_register, (block_idx, s, *byte_offset));
                } else if let SelectedInstructionKind::CopyI64 = &inst.kind
                    && inst.operands.len() == 2
                {
                    ptr_edges.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        0,
                    ));
                } else if let SelectedInstructionKind::AddressOffset { byte_offset } = &inst.kind
                    && inst.operands.len() == 2
                {
                    ptr_edges.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        *byte_offset,
                    ));
                } else if let SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::LoadEncodedScalar
                | SelectedInstructionKind::StoreEncodedScalar = &inst.kind
                {
                    needs_const_vregs = true;
                }
            }
        }

        if !ptr_roots.is_empty() {
            propagate_local_ptr_edges_worklist(
                ptr_roots,
                ptr_edges,
                slot_sizes,
                multi_def_vregs,
                ptr_to_slot_global,
                escaped,
            );

            let const_vregs = &mut self.const_vregs;
            const_vregs.clear();
            if needs_const_vregs {
                for block in &function.blocks {
                    for inst in &block.instructions {
                        if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                            && let Some(destination_register) =
                                inst.operands.first().map(|o| o.virtual_register)
                            && !multi_def_vregs.contains(&destination_register)
                            && let Some(c) = match value.into_integer_value() {
                                IntegerValue::Signed(x) => i64::try_from(x).ok().map(|n| n as u64),
                                IntegerValue::Unsigned(x) => u64::try_from(x).ok(),
                            }
                        {
                            const_vregs.insert(destination_register.0, c);
                        }
                    }
                }
            }

            // Verify EVERY use of every local pointer across all blocks & terminators.
            for block in &function.blocks {
                for inst in &block.instructions {
                    for (op_pos, op) in inst.operands.iter().enumerate() {
                        let vreg = op.virtual_register;
                        if matches!(op.access, RegisterOperandAccess::Def) {
                            continue;
                        }
                        let Some(&(_, s, off)) = ptr_to_slot_global.get(&vreg) else {
                            continue;
                        };
                        let size = slot_sizes.get(&s).copied().unwrap_or(0);
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Escape verifier checks known non-escaping pointer uses and delegates to exhaustive pointer_access/packed_op_spec; unknown uses fail closed (`false`).
                        let ok = match &inst.kind {
                            SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. } => op_pos == 0,
                            SelectedInstructionKind::ZeroBytes
                                if op_pos == 0 && inst.operands.len() == 3 =>
                            {
                                const_vregs
                                    .get(inst.operands[1].virtual_register.0)
                                    .copied()
                                    .and_then(|length| usize::try_from(length).ok())
                                    .is_some_and(|len| {
                                        len > 0
                                            && (off as usize)
                                                .checked_add(len)
                                                .is_some_and(|end| end <= size)
                                    })
                            }
                            SelectedInstructionKind::LoadEncodedScalar
                            | SelectedInstructionKind::StoreEncodedScalar
                                if op_pos == 0 && inst.operands.len() == 6 =>
                            {
                                const_vregs
                                    .get(inst.operands[1].virtual_register.0)
                                    .copied()
                                    .and_then(|codec| {
                                        let width = codec & 0xff;
                                        matches!(width, 1 | 2 | 4 | 8).then_some(
                                            (off as usize)
                                                .checked_add(width as usize)
                                                .is_some_and(|end| end <= size),
                                        )
                                    })
                                    .unwrap_or(false)
                            }
                            _ => {
                                if let Some((_, byte_offset, width)) = pointer_access(&inst.kind) {
                                    op_pos == 0
                                        && !is_streaming_store(&inst.kind)
                                        && width > 0
                                        && (off as usize)
                                            .checked_add(byte_offset as usize)
                                            .and_then(|start| start.checked_add(width))
                                            .is_some_and(|end| end <= size)
                                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                                    if op_pos < spec.in_count {
                                        (off as usize)
                                            .checked_add(spec.in_widths[op_pos] as usize)
                                            .is_some_and(|end| end <= size)
                                    } else if op_pos == spec.in_count {
                                        (off as usize)
                                            .checked_add(spec.out_bytes as usize)
                                            .is_some_and(|end| end <= size)
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                }
                            }
                        };
                        if !ok {
                            escaped_tail_buf.push(s);
                        }
                    }
                }

                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    if let Some(&(_, s, _)) = ptr_to_slot_global.get(&op.virtual_register) {
                        escaped_tail_buf.push(s);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    let is_et_cont =
                        matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation);
                    successor_registers(succ, |role, register| {
                        let escapes = match role {
                            EdgeRegister::Argument | EdgeRegister::Case => true,
                            EdgeRegister::Structural => !is_et_cont,
                            EdgeRegister::Parameter | EdgeRegister::CaseParameter => false,
                        };
                        if escapes && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register) {
                            escaped_tail_buf.push(s);
                        }
                    });
                }
            }
        }

        if !escaped_tail_buf.is_empty() {
            escaped.extend(escaped_tail_buf.drain(..));
        }
        self.result.non_escaping_slots.extend(
            touched_slots_buf
                .drain(..)
                .filter(|slot| !escaped.contains(slot)),
        );
        &mut self.result
    }
}

/// Clear `EdgeTransferContinuation` `structural_bindings` whose destination slot
/// is prunable and no longer has any memory accesses (reads, writes, or
/// non-address uses) anywhere in the function. `EdgeTransfer` blocks already
/// materialized their copies as explicit instructions; once vector promotion and
/// dead-store elimination remove those instructions, keeping the stale binding
/// pins both the source `FrameAddress` register and the dead parameter slot in
/// `local_storage_slots`.
#[cfg(test)]
pub(super) fn clear_dead_edge_transfer_structural_bindings(
    function: &mut SelectedFunction,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_pointer: &StampMap<(FrameStorageSlotId, u32)>,
) -> bool {
    let mut accessed_slots_buf = Vec::new();
    clear_dead_edge_transfer_structural_bindings_with_scratch(
        function,
        non_escaping_slots,
        frame_slot_pointer,
        &mut accessed_slots_buf,
    )
    .0
}

/// Returns `(changed, has_active_et_binding)` reusing `accessed_slots_buf`.
pub(super) fn clear_dead_edge_transfer_structural_bindings_with_scratch(
    function: &mut SelectedFunction,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_pointer: &StampMap<(FrameStorageSlotId, u32)>,
    accessed_slots_buf: &mut Vec<LocalStorageSlotId>,
) -> (bool, bool) {
    let is_prunable_slot = |dest: LocalStorageSlotId| {
        matches!(
            dest,
            LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Inlined { .. }
        )
    };
    let mut has_active_et_binding = false;
    accessed_slots_buf.clear();
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            if succ.structural_bindings.is_empty()
                || !matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation)
            {
                continue;
            }
            for sb in &succ.structural_bindings {
                let dest = match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => destination,
                    selected_instructions::SelectedStructuralTransport::Unused => continue,
                };
                has_active_et_binding = true;
                if non_escaping_slots.contains(&dest) || is_prunable_slot(dest) {
                    accessed_slots_buf.push(dest);
                }
            }
        }
    }
    if !has_active_et_binding {
        return (false, false);
    }
    if accessed_slots_buf.is_empty() {
        return (false, true);
    }
    if accessed_slots_buf.len() > 1 {
        if !accessed_slots_buf.is_sorted() {
            accessed_slots_buf.sort_unstable();
        }
        accessed_slots_buf.dedup();
    }
    let candidates = accessed_slots_buf.as_slice();
    let candidate_count = candidates.len();
    let mut seen_low = 0u64;
    let mut seen_high = if candidate_count > 64 {
        vec![false; candidate_count]
    } else {
        Vec::new()
    };
    let mut remaining = candidate_count;
    let mut mark_seen = |slot: LocalStorageSlotId| -> bool {
        let Ok(position) = candidates.binary_search(&slot) else {
            return false;
        };
        if candidate_count <= 64 {
            let bit = 1u64 << position;
            if (seen_low & bit) == 0 {
                seen_low |= bit;
                remaining -= 1;
            }
        } else if !seen_high[position] {
            seen_high[position] = true;
            remaining -= 1;
        }
        remaining == 0
    };

    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
            && mark_seen(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            })
        {
            return (false, true);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind.slot_ref() {
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        access: selected_instructions::FrameSlotAccessKind::Address,
                        ..
                    },
                )) => {
                    if (inst.operands.len() != 1
                        || !frame_slot_pointer.contains_key(inst.operands[0].virtual_register.0))
                        && mark_seen(s)
                    {
                        return (false, true);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        access: selected_instructions::FrameSlotAccessKind::Address,
                        ..
                    },
                )) => {}
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        access:
                            selected_instructions::FrameSlotAccessKind::Load { .. }
                            | selected_instructions::FrameSlotAccessKind::Store { .. },
                        ..
                    },
                ))
                | Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot: s, ..
                }) => {
                    if mark_seen(s) {
                        return (false, true);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    ) {
                        if inst.operands.len() == 2
                            && let Some(&(FrameStorageSlotId::Local(s), _)) =
                                frame_slot_pointer.get(inst.operands[0].virtual_register.0)
                            && !frame_slot_pointer.contains_key(inst.operands[1].virtual_register.0)
                            && mark_seen(s)
                        {
                            return (false, true);
                        }
                    } else {
                        for operand in &inst.operands {
                            if !matches!(operand.access, RegisterOperandAccess::Def)
                                && let Some(&(FrameStorageSlotId::Local(s), _)) =
                                    frame_slot_pointer.get(operand.virtual_register.0)
                                && mark_seen(s)
                            {
                                return (false, true);
                            }
                        }
                    }
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(s) = term.kind.local_slot()
            && mark_seen(s)
        {
            return (false, true);
        }
        for operand in &term.operands {
            if let Some(&(FrameStorageSlotId::Local(s), _)) =
                frame_slot_pointer.get(operand.virtual_register.0)
                && mark_seen(s)
            {
                return (false, true);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            let is_et_cont = matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation);
            let mut all_seen = false;
            successor_registers(succ, |role, reg| {
                if all_seen {
                    return;
                }
                let accessed = matches!(role, EdgeRegister::Argument | EdgeRegister::Case)
                    || (matches!(role, EdgeRegister::Structural) && !is_et_cont);
                if accessed
                    && let Some(&(FrameStorageSlotId::Local(s), _)) = frame_slot_pointer.get(reg.0)
                {
                    all_seen = mark_seen(s);
                }
            });
            if all_seen {
                return (false, true);
            }
            if let Some(case) = &succ.structural_case
                && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                    case.source
                && mark_seen(slot)
            {
                return (false, true);
            }
            if !matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                for sb in &succ.structural_bindings {
                    match sb.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base,
                            destination,
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base,
                            destination,
                            ..
                        } => {
                            if mark_seen(destination) {
                                return (false, true);
                            }
                            if let selected_instructions::SelectedAddressBase::Local(s) = base
                                && mark_seen(s)
                            {
                                return (false, true);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::WholeValue {
                            destination,
                            ..
                        } => {
                            if mark_seen(destination) {
                                return (false, true);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
            }
        }
    }

    let is_seen = |position: usize| {
        if candidate_count <= 64 {
            (seen_low & (1u64 << position)) != 0
        } else {
            seen_high[position]
        }
    };
    let mut changed = false;
    for block in &mut function.blocks {
        for succ in
            crate::selected_rewrites::successors::terminator_successors_mut(&mut block.terminator)
        {
            if !matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                continue;
            }
            for sb in &mut succ.structural_bindings {
                let dest = match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => destination,
                    selected_instructions::SelectedStructuralTransport::Unused => continue,
                };
                if let Ok(position) = candidates.binary_search(&dest)
                    && !is_seen(position)
                {
                    sb.transport = selected_instructions::SelectedStructuralTransport::Unused;
                    changed = true;
                }
            }
        }
    }
    (changed, true)
}

pub(super) fn max_used_value_id(function: &SelectedFunction) -> u64 {
    let mut max_id = 0u64;
    for virtual_register in &function.virtual_registers {
        match virtual_register.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => {
                max_id = max_id.max(source_value.get());
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for v in inst.provenance.values_slice() {
                max_id = max_id.max(v.get());
            }
        }
        for v in terminator_instruction(&block.terminator)
            .provenance
            .values_slice()
        {
            max_id = max_id.max(v.get());
        }
        for succ in terminator_successors(&block.terminator) {
            for b in &succ.bindings {
                max_id = max_id
                    .max(b.semantic.argument.get())
                    .max(b.semantic.parameter.get());
            }
            if let Some(case) = &succ.structural_case {
                for payload in &case.payloads {
                    max_id = max_id.max(payload.semantic.parameter.value.get());
                }
            }
        }
    }
    max_id
}

fn propagate_local_ptr_edges_worklist(
    worklist: &mut Vec<VirtualRegisterId>,
    ptr_edges: &mut [(usize, VirtualRegisterId, VirtualRegisterId, u32)],
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
    ptr_to_slot_global: &mut VregMap<(usize, LocalStorageSlotId, u32)>,
    escaped: &mut FlatSet<LocalStorageSlotId>,
) {
    if worklist.is_empty() || ptr_edges.is_empty() {
        return;
    }
    if !ptr_edges.is_sorted_by_key(|edge| edge.1.0) {
        ptr_edges.sort_by_key(|edge| edge.1.0);
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let source_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(_, slot, base_offset)) = ptr_to_slot_global.get(&source_vreg) else {
            continue;
        };
        let start_edge = ptr_edges.partition_point(|edge| edge.1.0 < source_vreg.0);
        for &(block_idx, edge_src, dst_vreg, byte_offset) in &ptr_edges[start_edge..] {
            if edge_src != source_vreg {
                break;
            }
            if byte_offset == 0 {
                if !multi_def_vregs.contains(&dst_vreg) {
                    if !ptr_to_slot_global.contains_key(&dst_vreg) {
                        ptr_to_slot_global
                            .insert_if_vacant(dst_vreg, (block_idx, slot, base_offset));
                        worklist.push(dst_vreg);
                    }
                } else {
                    escaped.insert(slot);
                }
            } else {
                let size = slot_sizes.get(&slot).copied().unwrap_or(0);
                if !multi_def_vregs.contains(&dst_vreg)
                    && let Some(sum) = base_offset.checked_add(byte_offset)
                    && (sum as usize) <= size
                {
                    if !ptr_to_slot_global.contains_key(&dst_vreg) {
                        ptr_to_slot_global.insert_if_vacant(dst_vreg, (block_idx, slot, sum));
                        worklist.push(dst_vreg);
                    }
                } else {
                    escaped.insert(slot);
                }
            }
        }
    }
}

#[cfg(test)]
mod ptr_escape_worklist_tests {
    use operation_evidence::provenance::ValueDefinitionSite;
    // Local-slot escape analysis and dead edge-transfer structural-binding cleanup
    // for `vector_promotion`, identifying local frame slots safe for register
    // promotion and clearing stale structural bindings once their slots go dead.

    use super::*;

    #[test]
    fn sparse_slot_access_accepts_the_last_word_and_rejects_overrun_or_escape() {
        use super::super::fixtures::*;
        use selected_instructions::{SelectedLocalStorageSlot, StackSlotReason};
        use semantic_vocabulary::{MachineId, OperationId, PlaceId};

        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = environment.selected_keys();
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let pointer = VirtualRegisterId(0);
        let loaded = VirtualRegisterId(1);
        let instruction = |id, kind, key, registers: &[VirtualRegisterId]| {
            let row = environment.constraint(key).unwrap();
            instruction_from_constraint_row(
                SelectedInstructionId(id),
                kind,
                key,
                plain_register_operands(row, registers),
                row,
            )
        };
        let mut scratch = SlotScratch::default();
        for byte_size in [1024, 2048, 1 << 30] {
            let mut sizes = SlotMap::new();
            sizes.insert(slot, byte_size as usize);
            let mut contracts = empty_contracts(MachineId::new(1).unwrap(), Vec::new());
            contracts
                .local_storage_slots
                .push(SelectedLocalStorageSlot {
                    id: slot,
                    byte_size,
                    alignment: 8,
                    reason: StackSlotReason::for_test_slot(slot),
                });
            let mut function = SelectedFunction {
                contracts: std::sync::Arc::new(contracts),
                entry_block: SelectedBlockId(0),
                blocks: vec![block_from_raw_ids(
                    0,
                    1,
                    vec![
                        instruction(
                            0,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(slot).into(),
                                byte_offset: byte_size - 16,
                            },
                            keys.frame_address.unwrap(),
                            &[pointer],
                        ),
                        instruction(
                            1,
                            SelectedInstructionKind::Load64 { byte_offset: 8 },
                            keys.load64.unwrap(),
                            &[pointer, loaded],
                        ),
                    ],
                    return_unit_terminator(2, keys.return_unit, 1),
                )]
                .into(),
            };
            let mut non_escaping = |function: &SelectedFunction| {
                scratch
                    .analyze(function, &sizes, &collect_multi_def_vregs(function))
                    .non_escaping_slots
                    .contains(&slot)
            };
            assert!(non_escaping(&function));
            function.blocks[0].instructions[1].kind =
                SelectedInstructionKind::Load64 { byte_offset: 9 };
            assert!(!non_escaping(&function));
            // Publishing the pointer as a stored value escapes even if the
            // destination itself is the last in-bounds word.
            function.blocks[0].instructions[1] = instruction(
                1,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[pointer, pointer],
            );
            assert!(!non_escaping(&function));
        }
    }

    #[test]
    fn local_ptr_escape_worklist_handles_deep_reverse_chains_multidef_and_oob() {
        let slot_ok = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let slot_oob = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        };
        let slot_mdef = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(3).unwrap(),
        };
        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot_ok, 64);
        slot_sizes.insert(slot_oob, 16);
        slot_sizes.insert(slot_mdef, 32);

        let mut multi_def = VregSet::new();
        multi_def.insert(VirtualRegisterId(20));

        let mut ptr_to_slot = VregMap::new();
        ptr_to_slot.insert(VirtualRegisterId(0), (0, slot_ok, 0));
        ptr_to_slot.insert(VirtualRegisterId(10), (0, slot_oob, 8));
        ptr_to_slot.insert(VirtualRegisterId(15), (0, slot_mdef, 0));

        // 9-hop reverse-ordered chain 0 -> 1 -> ... -> 9 (+4 each = 36 <= 64),
        // plus OOB 10 -> 11 (+16 = 24 > 16) and multi-def copy 15 -> 20.
        let mut edges: Vec<(usize, VirtualRegisterId, VirtualRegisterId, u32)> = (0..9u32)
            .rev()
            .map(|i| (0, VirtualRegisterId(i), VirtualRegisterId(i + 1), 4))
            .collect();
        edges.push((0, VirtualRegisterId(10), VirtualRegisterId(11), 16));
        edges.push((0, VirtualRegisterId(15), VirtualRegisterId(20), 0));

        let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();
        propagate_local_ptr_edges_worklist(
            &mut vec![
                VirtualRegisterId(0),
                VirtualRegisterId(10),
                VirtualRegisterId(15),
            ],
            &mut edges,
            &slot_sizes,
            &multi_def,
            &mut ptr_to_slot,
            &mut escaped,
        );

        assert!(!escaped.contains(&slot_ok));
        assert!(escaped.contains(&slot_oob));
        assert!(escaped.contains(&slot_mdef));
        assert_eq!(
            ptr_to_slot.get(&VirtualRegisterId(9)),
            Some(&(0, slot_ok, 36))
        );
        assert_eq!(ptr_to_slot.get(&VirtualRegisterId(11)), None);
        assert_eq!(ptr_to_slot.get(&VirtualRegisterId(20)), None);
    }

    fn test_case_payload(
        block: semantic_vocabulary::BlockId,
        argument: VirtualRegisterId,
        parameter: VirtualRegisterId,
    ) -> selected_instructions::SelectedCasePayloadBinding {
        selected_instructions::SelectedCasePayloadBinding {
            semantic: target_vocabulary::LegalizedStructuralCasePayload {
                field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                field_byte_offset: 0,
                parameter: target_vocabulary::LegalizedValueDefinition {
                    value: semantic_vocabulary::ValueId::new(10).unwrap(),
                    scalar_type: semantic_vocabulary::ClosedScalarType::Integer(
                        semantic_vocabulary::ClosedIntegerType::new(
                            semantic_vocabulary::IntegerSign::Signed,
                            64,
                        )
                        .unwrap(),
                    ),
                    definition_site: ValueDefinitionSite::BlockParameter { block, position: 0 },
                },
            },
            transport: selected_instructions::SelectedCasePayloadTransport::Registers {
                argument,
                parameter,
            },
        }
    }

    fn test_def_operand(
        virtual_register: VirtualRegisterId,
        class: register_model::RegisterClassId,
    ) -> selected_instructions::SelectedOperand {
        selected_instructions::SelectedOperand {
            operand: 0,
            virtual_register,
            access: RegisterOperandAccess::Def,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    #[test]
    fn analyze_non_escaping_slots_escapes_case_edge_and_direct_address_transports() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let gpr_class = env.constraint(frame_key).unwrap().operands[0].class;

        let slot_case_payload = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot_case_borrowed = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(2).unwrap(),
        };
        let slot_direct_case_local = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(3).unwrap(),
            place: semantic_vocabulary::PlaceId::new(3).unwrap(),
        };
        let slot_direct_address = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(4).unwrap(),
            place: semantic_vocabulary::PlaceId::new(4).unwrap(),
        };
        let slot_addr_dest = LocalStorageSlotId::StructuralBlockParameter {
            block: semantic_vocabulary::BlockId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(5).unwrap(),
        };
        let slot_clean = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(6).unwrap(),
            place: semantic_vocabulary::PlaceId::new(6).unwrap(),
        };

        let ptr_case_payload = VirtualRegisterId(0);
        let ptr_case_borrowed = VirtualRegisterId(1);
        let case_parameter = VirtualRegisterId(2);
        let clean_val = VirtualRegisterId(3);
        let target_b = semantic_vocabulary::BlockId::new(2).unwrap();

        let mk_inst =
            |id: u32,
             kind: SelectedInstructionKind,
             key: register_model::RegisterConstraintKey,
             operands: Vec<selected_instructions::SelectedOperand>| {
                selected_instructions::SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint: key,
                    operands: operands.into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: selected_instructions::SelectedInstructionProvenance::default(),
                }
            };

        let b0 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(0),
            origin: selected_instructions::SelectedBlockOrigin::Source(
                semantic_vocabulary::BlockId::new(1).unwrap(),
            ),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_case_payload).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    vec![test_def_operand(ptr_case_payload, gpr_class)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_case_borrowed).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    vec![test_def_operand(ptr_case_borrowed, gpr_class)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_direct_case_local).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    vec![test_def_operand(clean_val, gpr_class)],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_direct_address).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    vec![test_def_operand(VirtualRegisterId(4), gpr_class)],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_clean).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    vec![test_def_operand(VirtualRegisterId(5), gpr_class)],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(5, SelectedInstructionKind::Jump, keys.jump, vec![]),
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(1),
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    source_target: target_b,
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                        source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                            place: semantic_vocabulary::PlaceId::new(2).unwrap(),
                            pointer: ptr_case_borrowed,
                            byte_size: 16,
                        },
                        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        case_tag: 0,
                        payloads: vec![test_case_payload(
                            target_b,
                            ptr_case_payload,
                            case_parameter,
                        )],
                        cleanup_actions: vec![],
                    }),
                    work: vec![],
                },
            },
        };
        let b1 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(1),
            origin: selected_instructions::SelectedBlockOrigin::Source(target_b),
            instructions: vec![],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(6, SelectedInstructionKind::Jump, keys.jump, vec![]),
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(2),
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                        source: selected_instructions::SelectedCaseDispatchSource::Local {
                            slot: slot_direct_case_local,
                        },
                        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        case_tag: 0,
                        payloads: vec![],
                        cleanup_actions: vec![],
                    }),
                    work: vec![],
                },
            },
        };
        let b2 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(2),
            origin: selected_instructions::SelectedBlockOrigin::Source(
                semantic_vocabulary::BlockId::new(3).unwrap(),
            ),
            instructions: vec![],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(7, SelectedInstructionKind::Jump, keys.jump, vec![]),
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(3),
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: vec![],
                    structural_bindings: vec![selected_instructions::SelectedStructuralBinding {
                        semantic: operation_operands::values::AbstractStructuralBinding {
                            parameter: semantic_vocabulary::PlaceId::new(5).unwrap(),
                            argument: terminal_psi::StructuralArgument::whole(
                                semantic_vocabulary::PlaceId::new(4).unwrap(),
                                terminal_psi::StructuralAccess::SharedBorrow,
                            ),
                        },
                        transport: selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(
                                slot_direct_address,
                            ),
                            byte_offset: 0,
                            byte_count: 16,
                            destination: slot_addr_dest,
                        },
                        source_indices: vec![],
                    }],
                    structural_case: None,
                    work: vec![],
                },
            },
        };
        let b3 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(3),
            origin: selected_instructions::SelectedBlockOrigin::Source(
                semantic_vocabulary::BlockId::new(4).unwrap(),
            ),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    8,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    vec![],
                ),
                psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
            },
        };

        let all_slots = [
            slot_case_payload,
            slot_case_borrowed,
            slot_direct_case_local,
            slot_direct_address,
            slot_addr_dest,
            slot_clean,
        ];
        let mut slot_sizes = SlotMap::new();
        for storage_slot in all_slots {
            slot_sizes.insert(storage_slot, 16);
        }
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: vec![],
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                structural: None,
                local_storage_slots: all_slots
                    .into_iter()
                    .map(|id| selected_instructions::SelectedLocalStorageSlot {
                        id,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(id),
                    })
                    .collect(),
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1, b2, b3].into(),
        };

        let multi_def = collect_multi_def_vregs(&function);
        let analysis = analyze_non_escaping_slots(&function, &slot_sizes, &multi_def);

        assert!(
            !analysis.non_escaping_slots.contains(&slot_case_payload),
            "pointer passed through structural_case payload Registers must escape"
        );
        assert!(
            !analysis.non_escaping_slots.contains(&slot_case_borrowed),
            "pointer passed through structural_case Borrowed source must escape"
        );
        assert!(
            !analysis
                .non_escaping_slots
                .contains(&slot_direct_case_local),
            "slot read by direct structural_case Local dispatch must escape"
        );
        assert!(
            !analysis.non_escaping_slots.contains(&slot_direct_address),
            "slot whose address is published by direct Address binding must escape"
        );
        assert!(
            analysis.non_escaping_slots.contains(&slot_clean),
            "untouched control slot with only in-bounds Load64 stays non-escaping"
        );
    }

    #[test]
    fn clear_dead_edge_transfer_preserves_slot_used_by_case_edge_register() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let gpr_class = env.constraint(frame_key).unwrap().operands[0].class;

        let slot_keep = LocalStorageSlotId::StructuralBlockParameter {
            block: semantic_vocabulary::BlockId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot_dead = LocalStorageSlotId::StructuralBlockParameter {
            block: semantic_vocabulary::BlockId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(2).unwrap(),
        };
        let ptr_keep = VirtualRegisterId(0);
        let case_parameter = VirtualRegisterId(1);
        let target_b = semantic_vocabulary::BlockId::new(2).unwrap();

        let mk_inst =
            |id: u32,
             kind: SelectedInstructionKind,
             key: register_model::RegisterConstraintKey,
             operands: Vec<selected_instructions::SelectedOperand>| {
                selected_instructions::SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint: key,
                    operands: operands.into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: selected_instructions::SelectedInstructionProvenance::default(),
                }
            };

        let mk_binding = |place_id: u64, dest: LocalStorageSlotId| {
            selected_instructions::SelectedStructuralBinding {
                semantic: operation_operands::values::AbstractStructuralBinding {
                    parameter: semantic_vocabulary::PlaceId::new(place_id).unwrap(),
                    argument: terminal_psi::StructuralArgument::whole(
                        semantic_vocabulary::PlaceId::new(place_id).unwrap(),
                        terminal_psi::StructuralAccess::SharedBorrow,
                    ),
                },
                transport: selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Local(dest),
                    byte_offset: 0,
                    byte_count: 16,
                    destination: dest,
                },
                source_indices: vec![],
            }
        };

        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
payloads: Default::default(),
                structural_block_parameters: vec![],
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                structural: None,
                local_storage_slots: vec![
                    selected_instructions::SelectedLocalStorageSlot {
                        id: slot_keep,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot_keep),
                    },
                    selected_instructions::SelectedLocalStorageSlot {
                        id: slot_dead,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot_dead),
                    },
                ],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                selected_instructions::SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_keep).into(),
                            byte_offset: 0,
                        },
                        frame_key,
                        vec![test_def_operand(ptr_keep, gpr_class)],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(1, SelectedInstructionKind::Jump, keys.jump, vec![]),
                        successor: selected_instructions::SelectedSuccessor {
                            block: SelectedBlockId(1),
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                            source_target: target_b,
                            role: SelectedSuccessorRole::EdgeTransferContinuation,
                            bindings: vec![],
                            structural_bindings: vec![
                                mk_binding(1, slot_keep),
                                mk_binding(2, slot_dead),
                            ],
                            structural_case: Some(
                                selected_instructions::SelectedStructuralCaseEdge {
                                    source:
                                        selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                                            pointer: ptr_keep,
                                            byte_size: 16,
                                        },
                                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                                    case_tag: 0,
                                    payloads: vec![test_case_payload(
                                        target_b, ptr_keep, case_parameter,
                                    )],
                                    cleanup_actions: vec![],
                                },
                            ),
                            work: vec![],
                        },
                    },
                },
                selected_instructions::SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: selected_instructions::SelectedBlockOrigin::Source(target_b),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            2,
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            vec![],
                        ),
                        psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                    },
                },
            ]
            .into(),
        };

        let mut frame_slot_pointer: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
        frame_slot_pointer.insert(ptr_keep.0, (FrameStorageSlotId::Local(slot_keep), 0));
        let non_escaping = FlatSet::new();

        let changed = clear_dead_edge_transfer_structural_bindings(
            &mut func,
            &non_escaping,
            &frame_slot_pointer,
        );
        assert!(changed);
        let SelectedTerminator::Jump { successor, .. } = &func.blocks[0].terminator else {
            panic!("expected Jump terminator");
        };
        assert!(
            !matches!(
                successor.structural_bindings[0].transport,
                selected_instructions::SelectedStructuralTransport::Unused
            ),
            "binding for slot_keep must be preserved when its FrameAddress is passed on a case edge"
        );
        assert!(
            matches!(
                successor.structural_bindings[1].transport,
                selected_instructions::SelectedStructuralTransport::Unused
            ),
            "unaccessed slot_dead binding should be cleared to Unused"
        );
    }
}
