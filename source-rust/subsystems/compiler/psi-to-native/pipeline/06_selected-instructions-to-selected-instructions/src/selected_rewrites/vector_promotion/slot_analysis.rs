use super::*;

pub(super) fn collect_multi_def_vregs(function: &SelectedFunction) -> HashSet<VirtualRegisterId> {
    let mut def_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for reg in &function.virtual_registers {
        if matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
        ) {
            *def_counts.entry(reg.id).or_default() += 1;
        }
    }
    for inst in function.blocks.iter().flat_map(block_instructions) {
        for op in &inst.operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                *def_counts.entry(op.virtual_register).or_default() += 1;
            }
        }
    }
    def_counts
        .into_iter()
        .filter_map(|(id, count)| (count > 1).then_some(id))
        .collect()
}

pub(super) fn analyze_non_escaping_slots(
    function: &SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> HashMap<usize, HashSet<LocalStorageSlotId>> {
    let mut slot_blocks: HashMap<LocalStorageSlotId, HashSet<usize>> = HashMap::new();
    let mut escaped: HashSet<LocalStorageSlotId> = HashSet::new();

    for (slot, &size) in slot_sizes {
        let candidate = matches!(
            slot,
            LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
        );
        if !candidate || size == 0 || size > MAX_TRACKED_SLOT_BYTES {
            escaped.insert(*slot);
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

    // Track blocks mentioning each slot directly and disallow terminator/hosted uses.
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    slot_blocks.entry(*s).or_default().insert(block_idx);
                    let size = slot_sizes.get(s).copied().unwrap_or(0);
                    if (*byte_offset as usize) > size
                        || inst.operands.len() != 1
                        || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        escaped.insert(*s);
                    }
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    slot_blocks.entry(*s).or_default().insert(block_idx);
                    let size = slot_sizes.get(s).copied().unwrap_or(0);
                    if (*byte_offset as usize).saturating_add(8) > size {
                        escaped.insert(*s);
                    }
                }
                SelectedInstructionKind::HostedReadByte { slot }
                | SelectedInstructionKind::HostedWriteByteI32 { slot }
                | SelectedInstructionKind::SaveFloatingControl { slot }
                | SelectedInstructionKind::RestoreFloatingControl { slot } => {
                    escaped.insert(*slot);
                }
                _ => {}
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(s),
            ..
        }
        | SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(s),
            ..
        }
        | SelectedInstructionKind::HostedReadByte { slot: s }
        | SelectedInstructionKind::HostedWriteByteI32 { slot: s }
        | SelectedInstructionKind::SaveFloatingControl { slot: s }
        | SelectedInstructionKind::RestoreFloatingControl { slot: s } = &term.kind
        {
            escaped.insert(*s);
        }
        for succ in terminator_successors(&block.terminator) {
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
                        escaped.insert(s);
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => {
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    } => {
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }

    // Track local pointers across each single block and ensure no pointer escapes to another
    // block, terminator, stored value, call, or unsupported instruction.
    let mut ptr_to_slot_global: HashMap<VirtualRegisterId, (usize, LocalStorageSlotId, u32)> =
        HashMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    if !escaped.contains(s)
                        && inst.operands.len() == 1
                        && !multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        ptr_to_slot_global.insert(
                            inst.operands[0].virtual_register,
                            (block_idx, *s, *byte_offset),
                        );
                    }
                }
                SelectedInstructionKind::CopyI64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(b, s, off)) = ptr_to_slot_global.get(&src) {
                            if b == block_idx && !multi_def_vregs.contains(&dst) {
                                ptr_to_slot_global.insert(dst, (b, s, off));
                            } else {
                                escaped.insert(s);
                            }
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&(b, s, off)) = ptr_to_slot_global.get(&src) {
                        let size = slot_sizes.get(&s).copied().unwrap_or(0);
                        if b == block_idx
                            && !multi_def_vregs.contains(&dst)
                            && let Some(sum) = off.checked_add(*byte_offset)
                            && (sum as usize) <= size
                        {
                            ptr_to_slot_global.insert(dst, (b, s, sum));
                        } else {
                            escaped.insert(s);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Verify EVERY use of every local pointer across all blocks & terminators.
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            for (op_pos, op) in inst.operands.iter().enumerate() {
                let vreg = op.virtual_register;
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(def_block, s, off)) = ptr_to_slot_global.get(&vreg) else {
                    continue;
                };
                if def_block != block_idx {
                    escaped.insert(s);
                    continue;
                }
                let size = slot_sizes.get(&s).copied().unwrap_or(0);
                let ok = match &inst.kind {
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. } => op_pos == 0,
                    SelectedInstructionKind::Load8 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) < size
                    }
                    SelectedInstructionKind::Load16 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 2 <= size
                    }
                    SelectedInstructionKind::Load32 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 4 <= size
                    }
                    SelectedInstructionKind::Load64 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 8 <= size
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } => {
                        op_pos == 0
                            && *byte_size > 0
                            && (off as usize) + (*byte_offset as usize) + (*byte_size as usize)
                                <= size
                    }
                    _ => {
                        if let Some(spec) = packed_op_spec(&inst.kind) {
                            if op_pos < spec.in_count {
                                (off as usize) + (spec.in_widths[op_pos] as usize) <= size
                            } else if op_pos == spec.in_count {
                                (off as usize) + (spec.out_bytes as usize) <= size
                            } else {
                                false
                            }
                        } else if matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedInterleaveRgBToRgba32
                        ) && op_pos < 2
                        {
                            (off as usize) + 16 <= size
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
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural)
                    && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register)
                {
                    escaped.insert(s);
                }
            });
        }
    }

    let mut per_block: HashMap<usize, HashSet<LocalStorageSlotId>> = HashMap::new();
    for (slot, blocks) in slot_blocks {
        if blocks.len() == 1 && !escaped.contains(&slot) {
            let block_idx = *blocks.iter().next().unwrap();
            per_block.entry(block_idx).or_default().insert(slot);
        }
    }
    per_block
}
