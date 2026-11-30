use super::*;

pub(super) fn eliminate_dead_local_stores(
    insts: &mut Vec<SelectedInstruction>,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    if local_slots.is_empty() {
        return false;
    }
    let ptr_origin = collect_block_local_ptrs(insts, local_slots, multi_def_vregs);

    let mut live_bytes: HashMap<LocalStorageSlotId, Vec<bool>> = local_slots
        .iter()
        .map(|&s| (s, vec![false; slot_sizes[&s]]))
        .collect();
    let mut removed = vec![false; insts.len()];

    for (idx, inst) in insts.iter().enumerate().rev() {
        let (writes, off, width) = match inst.kind {
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } if local_slots.contains(&slot) => (true, (slot, byte_offset as usize), 8),
            _ => {
                let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) else {
                    continue;
                };
                let Some(&PtrOrigin::Local { slot, offset }) =
                    ptr_origin.get(&inst.operands[0].virtual_register)
                else {
                    continue;
                };
                (writes, (slot, (offset + byte_offset) as usize), width)
            }
        };
        let (slot, off) = off;
        let live = &mut live_bytes.get_mut(&slot).unwrap()[off..(off + width)];
        if !writes {
            live.fill(true);
        } else if !live.iter().any(|&b| b) && is_pure_provenance(&inst.provenance) {
            removed[idx] = true;
        } else {
            live.fill(false);
        }
    }

    let any_removed = removed.iter().any(|&r| r);
    if any_removed {
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
    any_removed
}

pub(super) fn dce_and_copy_prop(
    function: &mut SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    non_escaping_by_block: &HashMap<usize, HashSet<LocalStorageSlotId>>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    folded_ext_loads: &HashSet<SelectedInstructionId>,
) {
    let reg_class_map: HashMap<VirtualRegisterId, RegisterClassId> = function
        .virtual_registers
        .iter()
        .map(|r| (r.id, r.class))
        .collect();
    let mut fixed_entry_vregs: HashSet<VirtualRegisterId> = function
        .virtual_registers
        .iter()
        .filter(|r| r.entry_fixed_view.is_some())
        .map(|r| r.id)
        .collect();
    for inst in function.blocks.iter().flat_map(block_instructions) {
        for op in &inst.operands {
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                fixed_entry_vregs.insert(op.virtual_register);
            }
        }
    }

    loop {
        let mut changed = false;

        // Collect block occurrence sets so we only propagate CopyI64 when dst is local to 1 block.
        let mut vreg_blocks: HashMap<VirtualRegisterId, HashSet<usize>> = HashMap::new();
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in block_instructions(block) {
                for op in &inst.operands {
                    vreg_blocks
                        .entry(op.virtual_register)
                        .or_default()
                        .insert(b_idx);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, register| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Parameter | EdgeRegister::Structural
                    ) {
                        vreg_blocks.entry(register).or_default().insert(b_idx);
                    }
                });
            }
        }

        // Propagate CopyI64 within each single block.
        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let mut copy_map: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            for inst in &block.instructions {
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && is_pure_provenance(&inst.provenance)
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if src != dst
                        && !multi_def_vregs.contains(&src)
                        && !multi_def_vregs.contains(&dst)
                        && !fixed_entry_vregs.contains(&src)
                        && !fixed_entry_vregs.contains(&dst)
                        && reg_class_map.get(&src) == reg_class_map.get(&dst)
                        && vreg_blocks
                            .get(&dst)
                            .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                    {
                        let root = copy_map.get(&src).copied().unwrap_or(src);
                        copy_map.insert(dst, root);
                    }
                }
            }
            if !copy_map.is_empty() {
                for inst in &mut block.instructions {
                    for op in &mut inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Use)
                            && op.fixed_view.is_none()
                            && op.tied_to.is_none()
                            && let Some(&rep) = copy_map.get(&op.virtual_register)
                        {
                            op.virtual_register = rep;
                            changed = true;
                        }
                    }
                }
            }
        }

        // Compute global Use set across all instructions, terminators, and successor transports.
        let used = collect_used_vregs(function);

        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let local_slots = non_escaping_by_block.get(&b_idx);
            let mut local_addrs: HashSet<VirtualRegisterId> = HashSet::new();
            for inst in &block.instructions {
                if let SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } = inst.kind
                    && local_slots.is_some_and(|ls| ls.contains(&s))
                    && let Some(op) = inst.operands.first()
                {
                    local_addrs.insert(op.virtual_register);
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst.operands.len() == 2
                    && local_addrs.contains(&inst.operands[0].virtual_register)
                {
                    local_addrs.insert(inst.operands[1].virtual_register);
                }
            }

            let orig_len = block.instructions.len();
            block.instructions.retain(|inst| {
                let removable = match register_op_purity(&inst.kind) {
                    Some(true) => is_pure_scalar_provenance(&inst.provenance),
                    Some(false) => is_pure_provenance(&inst.provenance),
                    None => {
                        pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                            && is_pure_provenance(&inst.provenance)
                            && ((!inst.operands.is_empty()
                                && local_addrs.contains(&inst.operands[0].virtual_register))
                                || folded_ext_loads.contains(&inst.id))
                    }
                };
                if !removable {
                    return true;
                }
                inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && used.contains(&op.virtual_register)
                })
            });
            if block.instructions.len() != orig_len {
                changed = true;
            }
            if let Some(local_slots) = non_escaping_by_block.get(&b_idx)
                && eliminate_dead_local_stores(
                    &mut block.instructions,
                    slot_sizes,
                    local_slots,
                    multi_def_vregs,
                )
            {
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }
}

pub(super) fn collect_used_vregs(function: &SelectedFunction) -> HashSet<VirtualRegisterId> {
    let mut used = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    used.insert(op.virtual_register);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            used.insert(op.virtual_register);
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    used.insert(register);
                }
            });
        }
    }
    used
}

pub(super) fn reconcile_memory_accesses(
    function: &mut SelectedFunction,
    mem_remap: &HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &HashSet<SelectedInstructionId>,
) {
    let mut expanded = Vec::with_capacity(function.memory_accesses.len());
    for access in function.memory_accesses.drain(..) {
        if mem_delete.contains(&access.instruction) {
            continue;
        }
        if let Some(targets) = mem_remap.get(&access.instruction) {
            let is_write = matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
            );
            let mut assigned = false;
            for &(target_is_read, new_id) in targets {
                if target_is_read != is_write {
                    let mut cloned = access.clone();
                    cloned.instruction = new_id;
                    expanded.push(cloned);
                    assigned = true;
                    break;
                }
            }
            let _ = assigned;
        } else {
            expanded.push(access);
        }
    }

    let mut surviving_insts = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            surviving_insts.insert(inst.id);
        }
        surviving_insts.insert(terminator_instruction(&block.terminator).id);
    }
    expanded.retain(|access| surviving_insts.contains(&access.instruction));
    function.memory_accesses = expanded;
}

pub(super) fn make_operands(
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    assert_eq!(row.operands.len(), vregs.len());
    row.operands
        .iter()
        .zip(vregs.iter().copied())
        .map(|(c, vreg)| SelectedOperand {
            operand: c.operand,
            virtual_register: vreg,
            access: c.access,
            class: c.class,
            fixed_view: c.fixed_view,
            tied_to: c.tied_to,
            early_clobber: c.early_clobber,
        })
        .collect()
}

pub(super) fn is_pure_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && p.obligations.is_empty() && p.edges.is_empty()
}

pub(super) fn is_pure_scalar_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && p.edges.is_empty()
}

pub(super) fn integer_value_to_u64(v: IntegerValue) -> Option<u64> {
    match v {
        IntegerValue::Signed(x) => i64::try_from(x).ok().map(|n| n as u64),
        IntegerValue::Unsigned(x) => u64::try_from(x).ok(),
    }
}

pub(super) fn const_bytes_u64(v: u64) -> [SymByte; 8] {
    v.to_le_bytes().map(SymByte::Const)
}

pub(super) fn extract_const_pair(slice: &[SymByte]) -> Option<(u64, u64)> {
    let mut lo = [0u8; 8];
    let mut hi = [0u8; 8];
    for (idx, b) in slice.iter().enumerate() {
        let SymByte::Const(val) = *b else {
            return None;
        };
        if idx < 8 {
            lo[idx] = val;
        } else {
            hi[idx - 8] = val;
        }
    }
    Some((u64::from_le_bytes(lo), u64::from_le_bytes(hi)))
}

pub(super) fn match_vec_lanes(slice: &[SymByte], start_byte: u8) -> Option<VirtualRegisterId> {
    let SymByte::VecLaneByte { vreg, byte_index } = slice.first().copied()? else {
        return None;
    };
    if byte_index != start_byte {
        return None;
    }
    for (offset, &b) in slice.iter().enumerate() {
        let SymByte::VecLaneByte {
            vreg: cand,
            byte_index: idx,
        } = b
        else {
            return None;
        };
        if cand != vreg || idx != start_byte + offset as u8 {
            return None;
        }
    }
    Some(vreg)
}

pub(super) fn match_gpr_bytes(slice: &[SymByte]) -> Option<VirtualRegisterId> {
    let SymByte::GprByte {
        vreg,
        byte_index: 0,
    } = slice.first().copied()?
    else {
        return None;
    };
    for (offset, &b) in slice.iter().enumerate() {
        let SymByte::GprByte {
            vreg: cand,
            byte_index,
        } = b
        else {
            return None;
        };
        if cand != vreg || byte_index as usize != offset {
            return None;
        }
    }
    Some(vreg)
}
