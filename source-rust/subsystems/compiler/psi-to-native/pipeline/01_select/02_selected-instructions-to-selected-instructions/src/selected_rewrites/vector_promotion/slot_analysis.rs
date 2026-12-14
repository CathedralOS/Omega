use super::*;
use selected_instructions::scratch::StampMap;

pub(super) fn collect_multi_def_vregs(function: &SelectedFunction) -> VregSet {
    let mut def_counts: StampMap<usize> = StampMap::new();
    let mut multi = VregSet::new();
    let mut record = |id: VirtualRegisterId| {
        let count = def_counts.get_or_insert_with(id.0, || 0);
        *count += 1;
        if *count > 1 {
            multi.insert(id);
        }
    };
    for reg in &function.virtual_registers {
        if matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
        ) {
            record(reg.id);
        }
    }
    for inst in function.blocks.iter().flat_map(block_instructions) {
        for op in &inst.operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                record(op.virtual_register);
            }
        }
    }
    multi
}

pub(super) struct SlotAnalysis {
    pub(super) non_escaping_slots: FlatSet<LocalStorageSlotId>,
    pub(super) ptr_to_slot_global: VregMap<(usize, LocalStorageSlotId, u32)>,
    pub(super) structural_edge_read_slots: FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    pub(super) structural_edge_written_slots: FlatMap<usize, FlatSet<LocalStorageSlotId>>,
}

fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    block_id_to_idx: &StampMap<usize>,
    target: SelectedBlockId,
) -> Option<usize> {
    if !blocks_sorted {
        return block_id_to_idx.get(target.0).copied();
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

pub(super) fn analyze_non_escaping_slots(
    function: &SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
) -> SlotAnalysis {
    let mut touched_slots: FlatSet<LocalStorageSlotId> = FlatSet::new();
    let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();
    let mut structural_edge_read_slots: FlatMap<usize, FlatSet<LocalStorageSlotId>> =
        FlatMap::new();
    let mut structural_edge_written_slots: FlatMap<usize, FlatSet<LocalStorageSlotId>> =
        FlatMap::new();
    let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
    let mut block_id_to_idx: StampMap<usize> = StampMap::new();
    if !blocks_sorted {
        for (block_index, block) in function.blocks.iter().enumerate() {
            block_id_to_idx.insert(block.id.0, block_index);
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
        if !candidate || size == 0 || size > MAX_TRACKED_SLOT_BYTES {
            escaped.insert(slot);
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
            escaped.insert(LocalStorageSlotId::Structural {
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
                    touched_slots.insert(s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize) > size
                        || inst.operands.len() != 1
                        || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        escaped.insert(s);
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
                    touched_slots.insert(s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize).saturating_add(usize::from(byte_width)) > size {
                        escaped.insert(s);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot, ..
                }) => {
                    escaped.insert(slot);
                }
                Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {}
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(s) = term.kind.local_slot() {
            escaped.insert(s);
        }
        for succ in terminator_successors(&block.terminator) {
            if succ.structural_bindings.is_empty()
                || matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation)
            {
                // EdgeTransfer blocks have already materialized their structural_bindings
                // as explicit Load/Store instructions in the block body.
                continue;
            }
            let target_idx = lookup_block_pos(
                &function.blocks,
                blocks_sorted,
                &block_id_to_idx,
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
                        structural_edge_read_slots
                            .entry(block_idx)
                            .or_default()
                            .insert(s);
                        if let Some(t) = target_idx {
                            structural_edge_written_slots
                                .entry(t)
                                .or_default()
                                .insert(destination);
                        } else {
                            escaped.insert(destination);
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
                        if let Some(t) = target_idx {
                            structural_edge_written_slots
                                .entry(t)
                                .or_default()
                                .insert(destination);
                        } else {
                            escaped.insert(destination);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }

    // Track local pointers across all blocks (single-def SSA FrameAddress -> CopyI64 / AddressOffset)
    // and ensure no pointer escapes to a terminator, stored value, call, or unsupported op.
    let mut ptr_to_slot_global: VregMap<(usize, LocalStorageSlotId, u32)> = VregMap::new();
    let mut ptr_roots: Vec<VirtualRegisterId> = Vec::new();
    let mut ptr_edges: Vec<(usize, VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut needs_const_vregs = false;
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Single pass collects FrameAddress roots, CopyI64/AddressOffset edges, and checks whether const_vregs is needed.
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } if !escaped.contains(s)
                    && inst.operands.len() == 1
                    && !multi_def_vregs.contains(&inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if ptr_to_slot_global.get(&dst).is_none() {
                        ptr_roots.push(dst);
                    }
                    ptr_to_slot_global.insert(dst, (block_idx, *s, *byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    ptr_edges.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        0,
                    ));
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    ptr_edges.push((
                        block_idx,
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        *byte_offset,
                    ));
                }
                SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::LoadEncodedScalar
                | SelectedInstructionKind::StoreEncodedScalar => {
                    needs_const_vregs = true;
                }
                _ => {}
            }
        }
    }

    if !ptr_roots.is_empty() {
        propagate_local_ptr_edges_worklist(
            ptr_roots,
            &mut ptr_edges,
            slot_sizes,
            multi_def_vregs,
            &mut ptr_to_slot_global,
            &mut escaped,
        );

        let mut const_vregs: StampMap<u64> = StampMap::new();
        if needs_const_vregs {
            for block in &function.blocks {
                for inst in &block.instructions {
                    if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                        && let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                        && !multi_def_vregs.contains(&dst)
                        && let Some(c) = match value {
                            IntegerValue::Signed(x) => i64::try_from(x).ok().map(|n| n as u64),
                            IntegerValue::Unsigned(x) => u64::try_from(x).ok(),
                        }
                    {
                        const_vregs.insert(dst.0, c);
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
                                .is_some_and(|len| {
                                    len > 0
                                        && (off as usize)
                                            .checked_add(len as usize)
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
                                    && width > 0
                                    && (off as usize) + (byte_offset as usize) + width <= size
                            } else if let Some(spec) = packed_op_spec(&inst.kind) {
                                if op_pos < spec.in_count {
                                    (off as usize) + (spec.in_widths[op_pos] as usize) <= size
                                } else if op_pos == spec.in_count {
                                    (off as usize) + (spec.out_bytes as usize) <= size
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        }
                    };
                    if !ok {
                        escaped.insert(s);
                    }
                }
            }

            let term = terminator_instruction(&block.terminator);
            for op in &term.operands {
                if let Some(&(_, s, _)) = ptr_to_slot_global.get(&op.virtual_register) {
                    escaped.insert(s);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                let is_et_cont =
                    matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation);
                successor_registers(succ, |role, register| {
                    let escapes = match role {
                        EdgeRegister::Argument => true,
                        EdgeRegister::Structural => !is_et_cont,
                        EdgeRegister::Parameter
                        | EdgeRegister::Case
                        | EdgeRegister::CaseParameter => false,
                    };
                    if escapes && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register) {
                        escaped.insert(s);
                    }
                });
            }
        }
    }

    let non_escaping_slots: FlatSet<LocalStorageSlotId> = touched_slots
        .into_iter()
        .filter(|slot| !escaped.contains(slot))
        .collect();
    ptr_to_slot_global.retain(|_, (_, s, _)| non_escaping_slots.contains(s));

    SlotAnalysis {
        non_escaping_slots,
        ptr_to_slot_global,
        structural_edge_read_slots,
        structural_edge_written_slots,
    }
}

/// Clear `EdgeTransferContinuation` `structural_bindings` whose destination slot
/// is prunable and no longer has any memory accesses (reads, writes, or
/// non-address uses) anywhere in the function. `EdgeTransfer` blocks already
/// materialized their copies as explicit instructions; once vector promotion and
/// dead-store elimination remove those instructions, keeping the stale binding
/// pins both the source `FrameAddress` register and the dead parameter slot in
/// `local_storage_slots`.
pub(super) fn clear_dead_edge_transfer_structural_bindings(
    function: &mut SelectedFunction,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
) -> bool {
    let has_active_et_binding = function.blocks.iter().any(|block| {
        terminator_successors(&block.terminator)
            .into_iter()
            .any(|succ| {
                matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation)
                    && succ.structural_bindings.iter().any(|sb| {
                        !matches!(
                            sb.transport,
                            selected_instructions::SelectedStructuralTransport::Unused
                        )
                    })
            })
    });
    if !has_active_et_binding {
        return false;
    }

    let mut accessed_slots: FlatSet<LocalStorageSlotId> = FlatSet::new();
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            accessed_slots.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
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
                    if inst.operands.len() != 1
                        || !frame_slot_ptr.contains_key(inst.operands[0].virtual_register.0)
                    {
                        accessed_slots.insert(s);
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
                    accessed_slots.insert(s);
                }
                Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    ) {
                        if inst.operands.len() == 2
                            && let Some(&(FrameStorageSlotId::Local(s), _)) =
                                frame_slot_ptr.get(inst.operands[0].virtual_register.0)
                            && !frame_slot_ptr.contains_key(inst.operands[1].virtual_register.0)
                        {
                            accessed_slots.insert(s);
                        }
                    } else {
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&(FrameStorageSlotId::Local(s), _)) =
                                    frame_slot_ptr.get(op.virtual_register.0)
                            {
                                accessed_slots.insert(s);
                            }
                        }
                    }
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(s) = term.kind.local_slot() {
            accessed_slots.insert(s);
        }
        for op in &term.operands {
            if let Some(&(FrameStorageSlotId::Local(s), _)) =
                frame_slot_ptr.get(op.virtual_register.0)
            {
                accessed_slots.insert(s);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument)
                    && let Some(&(FrameStorageSlotId::Local(s), _)) = frame_slot_ptr.get(reg.0)
                {
                    accessed_slots.insert(s);
                }
            });
            if let Some(case) = &succ.structural_case
                && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                    case.source
            {
                accessed_slots.insert(slot);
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
                            accessed_slots.insert(destination);
                            if let selected_instructions::SelectedAddressBase::Local(s) = base {
                                accessed_slots.insert(s);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::WholeValue {
                            destination,
                            ..
                        } => {
                            accessed_slots.insert(destination);
                        }
                        selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
            }
        }
    }

    let mut changed = false;
    for block in &mut function.blocks {
        for succ in selected_instructions::terminator_successors_mut(&mut block.terminator) {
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
                let is_prunable_slot = matches!(
                    dest,
                    LocalStorageSlotId::Structural { .. }
                        | LocalStorageSlotId::StructuralParameter { .. }
                        | LocalStorageSlotId::StructuralBlockParameter { .. }
                        | LocalStorageSlotId::EdgeSnapshot { .. }
                        | LocalStorageSlotId::Inlined { .. }
                );
                if (non_escaping_slots.contains(&dest) || is_prunable_slot)
                    && !accessed_slots.contains(&dest)
                {
                    sb.transport = selected_instructions::SelectedStructuralTransport::Unused;
                    changed = true;
                }
            }
        }
    }
    changed
}

pub(super) fn max_used_value_id(function: &SelectedFunction) -> u64 {
    let mut max_id = 0u64;
    for r in &function.virtual_registers {
        match r.origin {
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
            for v in &inst.provenance.values {
                max_id = max_id.max(v.get());
            }
        }
        for v in &terminator_instruction(&block.terminator).provenance.values {
            max_id = max_id.max(v.get());
        }
        for succ in terminator_successors(&block.terminator) {
            for b in &succ.bindings {
                max_id = max_id
                    .max(b.semantic.argument.get())
                    .max(b.semantic.parameter.get());
            }
            if let Some(case) = &succ.structural_case {
                for p in &case.payloads {
                    max_id = max_id.max(p.semantic.parameter.value.get());
                }
            }
        }
    }
    max_id
}

fn propagate_local_ptr_edges_worklist(
    mut worklist: Vec<VirtualRegisterId>,
    ptr_edges: &mut [(usize, VirtualRegisterId, VirtualRegisterId, u32)],
    slot_sizes: &SlotMap<usize>,
    multi_def_vregs: &VregSet,
    ptr_to_slot_global: &mut VregMap<(usize, LocalStorageSlotId, u32)>,
    escaped: &mut FlatSet<LocalStorageSlotId>,
) {
    if worklist.is_empty() || ptr_edges.is_empty() {
        return;
    }
    ptr_edges.sort_by_key(|edge| edge.1.0);
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(_, slot, base_offset)) = ptr_to_slot_global.get(&src_vreg) else {
            continue;
        };
        let start_edge = ptr_edges.partition_point(|edge| edge.1.0 < src_vreg.0);
        for &(block_idx, edge_src, dst_vreg, byte_offset) in &ptr_edges[start_edge..] {
            if edge_src != src_vreg {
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
    use super::*;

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
            vec![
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
}
