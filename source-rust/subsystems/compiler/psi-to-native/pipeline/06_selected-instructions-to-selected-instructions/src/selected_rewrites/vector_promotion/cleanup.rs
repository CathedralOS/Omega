use super::*;

/// Intra-block scalar constant and u12 immediate folding for three-address targets (AArch64):
/// - `MultiplyI64` / `WrappingAddI64` / `ByteViewAddress` on two constants -> `MaterializeI64`
/// - `WrappingAddI64` / `ByteViewAddress` with u12 constant -> `CopyI64` (0) or `AddressOffset`
/// - `ExactAddI64` / `ExactSubtractI64` with u12 constant -> `ExactAddI64Immediate` / `ExactSubtractI64Immediate`
/// - `CompareI64` with 0 or u12 constant -> `CompareI64Zero` / `CompareI64Immediate`
pub(super) fn fold_scalar_immediates(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) {
    let mat_row = environment.constraint(keys.materialize_i64);
    let copy_row = environment.constraint(keys.copy_i64);
    let ao_key = keys.address_offset;
    let ao_row = ao_key.and_then(|k| environment.constraint(k));
    let add_imm_row = environment.constraint(keys.add_i64_immediate);
    let sub_imm_row = environment.constraint(keys.subtract_i64_immediate);
    let cmp0_row = environment.constraint(keys.compare_i64_zero);
    let cmp_imm_row = environment.constraint(keys.compare_i64_immediate);

    let is_untied = |row: &RegisterInstructionConstraint, expected_len: usize| -> bool {
        row.operands.len() == expected_len
            && row
                .operands
                .iter()
                .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
    };
    let rewrite = |inst: &mut SelectedInstruction,
                   kind: SelectedInstructionKind,
                   key: RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   vregs: &[VirtualRegisterId]| {
        inst.kind = kind;
        inst.constraint = key;
        inst.operands = make_operands(row, vregs);
        inst.implicit_uses = row.implicit_uses.clone();
        inst.implicit_defs = row.implicit_defs.clone();
        inst.clobbers = row.clobbers.clone();
    };

    for block in &mut function.blocks {
        let mut consts: HashMap<VirtualRegisterId, u64> = HashMap::new();
        for inst in &mut block.instructions {
            let has_fixed_or_tied = inst
                .operands
                .iter()
                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some());
            if !has_fixed_or_tied {
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && let Some(v) = integer_value_to_u64(value)
                        {
                            consts.insert(dst, v);
                        } else {
                            consts.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && let Some(&v) = consts.get(&src)
                        {
                            consts.insert(dst, v);
                        } else {
                            consts.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(&a), Some(&b), Some(row)) =
                            (consts.get(&lhs), consts.get(&rhs), mat_row)
                            && is_untied(row, 1)
                        {
                            let prod = a.wrapping_mul(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(prod)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, prod);
                            }
                            continue;
                        }
                    }
                    SelectedInstructionKind::WrappingSubtractI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(&a), Some(&b), Some(row)) =
                            (consts.get(&lhs), consts.get(&rhs), mat_row)
                            && is_untied(row, 1)
                        {
                            let diff = a.wrapping_sub(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(diff)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, diff);
                            }
                            continue;
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(&a), Some(&b), Some(row)) =
                            (consts.get(&lhs), consts.get(&rhs), mat_row)
                            && is_untied(row, 1)
                        {
                            let sum = a.wrapping_add(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(sum)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, sum);
                            }
                            continue;
                        }
                        let imm_pair = consts
                            .get(&rhs)
                            .copied()
                            .map(|c| (lhs, c))
                            .or_else(|| consts.get(&lhs).copied().map(|c| (rhs, c)));
                        if let Some((base, c)) = imm_pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                continue;
                            } else if c <= 4095
                                && let (Some(key), Some(row)) = (ao_key, ao_row)
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::AddressOffset {
                                        byte_offset: c as u32,
                                    },
                                    key,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::ExactAddI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let imm_pair = consts
                            .get(&rhs)
                            .copied()
                            .map(|c| (lhs, c))
                            .or_else(|| consts.get(&lhs).copied().map(|c| (rhs, c)));
                        if let Some((base, c)) = imm_pair
                            && c <= 4095
                            && let Some(row) = add_imm_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactAddI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(c)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.add_i64_immediate,
                                row,
                                &[base, dst],
                            );
                            consts.remove(&dst);
                            continue;
                        }
                    }
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(&c) = consts.get(&rhs)
                            && c <= 4095
                            && let Some(row) = sub_imm_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactSubtractI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(c)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.subtract_i64_immediate,
                                row,
                                &[lhs, dst],
                            );
                            consts.remove(&dst);
                            continue;
                        }
                    }
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        if let Some(&c) = consts.get(&rhs) {
                            if c == 0
                                && let Some(row) = cmp0_row
                                && is_untied(row, 1)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Zero,
                                    keys.compare_i64_zero,
                                    row,
                                    &[lhs],
                                );
                                continue;
                            } else if c <= 4095
                                && let Some(row) = cmp_imm_row
                                && is_untied(row, 1)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(c)),
                                    },
                                    keys.compare_i64_immediate,
                                    row,
                                    &[lhs],
                                );
                                continue;
                            }
                        }
                    }
                    _ => {}
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    consts.remove(&op.virtual_register);
                }
            }
        }
    }
}

pub(super) fn eliminate_dead_local_stores(
    insts: &mut Vec<SelectedInstruction>,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    protected_origin_insts: &HashSet<SelectedInstructionId>,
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
        } else if !live.iter().any(|&b| b)
            && is_pure_provenance(&inst.provenance)
            && !protected_origin_insts.contains(&inst.id)
        {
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

        // Function-wide FrameAddress -> (FrameStorageSlotId, byte_offset) tracking,
        // plus read-only slot detection so immutable Parameter/Local slots can reuse
        // Load64 / PackedLoad128 across stores to unrelated pointers and delete dead loads.
        let mut frame_slot_ptr: HashMap<VirtualRegisterId, (FrameStorageSlotId, u32)> =
            HashMap::new();
        for _ in 0..4 {
            let prev_len = frame_slot_ptr.len();
            for block in &function.blocks {
                for inst in &block.instructions {
                    match &inst.kind {
                        SelectedInstructionKind::FrameAddress { slot, byte_offset }
                            if !inst.operands.is_empty() =>
                        {
                            let dst = inst.operands[0].virtual_register;
                            if !multi_def_vregs.contains(&dst) {
                                frame_slot_ptr.insert(dst, (*slot, *byte_offset));
                            }
                        }
                        SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                            let dst = inst.operands[1].virtual_register;
                            if !multi_def_vregs.contains(&dst)
                                && let Some(&orig) =
                                    frame_slot_ptr.get(&inst.operands[0].virtual_register)
                            {
                                frame_slot_ptr.insert(dst, orig);
                            }
                        }
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if inst.operands.len() == 2 =>
                        {
                            let dst = inst.operands[1].virtual_register;
                            if !multi_def_vregs.contains(&dst)
                                && let Some(&(slot, off)) =
                                    frame_slot_ptr.get(&inst.operands[0].virtual_register)
                                && let Some(sum) = off.checked_add(*byte_offset)
                            {
                                frame_slot_ptr.insert(dst, (slot, sum));
                            }
                        }
                        _ => {}
                    }
                }
            }
            if frame_slot_ptr.len() == prev_len {
                break;
            }
        }
        let mut escaped_slots: HashSet<FrameStorageSlotId> = HashSet::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                for (pos, op) in inst.operands.iter().enumerate() {
                    if matches!(op.access, RegisterOperandAccess::Def) {
                        continue;
                    }
                    let Some(&(slot, _)) = frame_slot_ptr.get(&op.virtual_register) else {
                        continue;
                    };
                    let safe_use = (pos == 0
                        && (matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyI64
                                | SelectedInstructionKind::AddressOffset { .. }
                                | SelectedInstructionKind::CopyBytes
                                | SelectedInstructionKind::ZeroBytes
                        ) || pointer_access(&inst.kind).is_some()))
                        || (pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                        || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count)
                        || (pos < 2
                            && matches!(
                                inst.kind,
                                SelectedInstructionKind::PackedInterleaveRgBToRgba32
                            ));
                    let is_call_arg = matches!(
                        inst.kind,
                        SelectedInstructionKind::CallUnit { .. }
                            | SelectedInstructionKind::CallScalar { .. }
                            | SelectedInstructionKind::CallAggregate { .. }
                            | SelectedInstructionKind::NormalizedForeignCall { .. }
                    );
                    if !safe_use && !is_call_arg {
                        escaped_slots.insert(slot);
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for op in &term.operands {
                if let Some(&(slot, _)) = frame_slot_ptr.get(&op.virtual_register) {
                    escaped_slots.insert(slot);
                }
            }
        }

        // Propagate CopyI64 and CSE identical Load64/PackedLoad128 from immutable FrameAddress
        // slots within each single block.
        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let mut copy_map: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut cached_loads: HashMap<(FrameStorageSlotId, u32, bool), VirtualRegisterId> =
                HashMap::new();
            let mut cached_bva: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId> =
                HashMap::new();
            for inst in &block.instructions {
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && is_pure_scalar_provenance(&inst.provenance)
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
                } else if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                    && inst.operands.len() == 3
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && is_pure_scalar_provenance(&inst.provenance)
                {
                    let a = copy_map
                        .get(&inst.operands[0].virtual_register)
                        .copied()
                        .unwrap_or(inst.operands[0].virtual_register);
                    let b = copy_map
                        .get(&inst.operands[1].virtual_register)
                        .copied()
                        .unwrap_or(inst.operands[1].virtual_register);
                    let dst = inst.operands[2].virtual_register;
                    if !multi_def_vregs.contains(&a)
                        && !multi_def_vregs.contains(&b)
                        && !multi_def_vregs.contains(&dst)
                        && !fixed_entry_vregs.contains(&dst)
                    {
                        let key = (a, b);
                        if let Some(&prev) = cached_bva.get(&key) {
                            if prev != dst
                                && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                && vreg_blocks
                                    .get(&dst)
                                    .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                            {
                                copy_map.insert(dst, prev);
                            }
                        } else {
                            cached_bva.insert(key, dst);
                        }
                    }
                } else if let SelectedInstructionKind::Load64 { byte_offset }
                | SelectedInstructionKind::PackedLoad128 { byte_offset } = inst.kind
                {
                    let is_vec128 =
                        matches!(inst.kind, SelectedInstructionKind::PackedLoad128 { .. });
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && is_pure_provenance(&inst.provenance)
                        && let Some(&(slot, base_off)) =
                            frame_slot_ptr.get(&inst.operands[0].virtual_register)
                        && let Some(total_off) = base_off.checked_add(byte_offset)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst) && !fixed_entry_vregs.contains(&dst) {
                            let key = (slot, total_off, is_vec128);
                            if let Some(&prev) = cached_loads.get(&key) {
                                if prev != dst
                                    && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                    && vreg_blocks
                                        .get(&dst)
                                        .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                                {
                                    let root = copy_map.get(&prev).copied().unwrap_or(prev);
                                    copy_map.insert(dst, root);
                                }
                            } else {
                                cached_loads.insert(key, dst);
                            }
                        }
                    }
                } else if let SelectedInstructionKind::Store64 { slot, .. } = inst.kind {
                    cached_loads.retain(|&(s, _, _), _| s != slot);
                } else if pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                    || matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::ZeroBytes
                    )
                {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .first()
                        .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    {
                        cached_loads.retain(|&(s, _, _), _| s != slot);
                    } else {
                        cached_loads.retain(|&(s, _, _), _| !escaped_slots.contains(&s));
                    }
                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .get(spec.in_count)
                        .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    {
                        cached_loads.retain(|&(s, _, _), _| s != slot);
                    } else {
                        cached_loads.retain(|&(s, _, _), _| !escaped_slots.contains(&s));
                    }
                } else if register_op_purity(&inst.kind).is_none()
                    && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                {
                    cached_loads.clear();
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
        // Protect origin instructions of still-used virtual registers so
        // `prune_dead_metadata` never drops a live register whose origin
        // instruction was removed. Once a register is unused, its defining
        // CopyI64/Load/Store is free to be eliminated.
        let protected_origin_insts: HashSet<SelectedInstructionId> = function
            .virtual_registers
            .iter()
            .filter(|r| used.contains(&r.id))
            .filter_map(|r| match r.origin {
                VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
                _ => None,
            })
            .collect();

        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let orig_len = block.instructions.len();
            block.instructions.retain(|inst| {
                if protected_origin_insts.contains(&inst.id) {
                    return true;
                }
                let removable = match register_op_purity(&inst.kind) {
                    Some(true) => is_pure_scalar_provenance(&inst.provenance),
                    Some(false) => is_pure_provenance(&inst.provenance),
                    None => {
                        pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                            && is_pure_provenance(&inst.provenance)
                            && ((!inst.operands.is_empty()
                                && frame_slot_ptr.contains_key(&inst.operands[0].virtual_register))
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
                    ) && (used.contains(&op.virtual_register)
                        || multi_def_vregs.contains(&op.virtual_register))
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
                    &protected_origin_insts,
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
