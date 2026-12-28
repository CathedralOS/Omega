// Constant-propagation, bit-width-known, and immediate-ALU folding pass.

use super::*;

pub(in crate::selected_rewrites::vector_promotion) fn fold_scalar_immediates_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    let multi_def_vregs = MultiDefLookup(is_multi_def);
    let mat_row = environment.constraint(keys.materialize_i64);
    let copy_row = environment.constraint(keys.copy_i64);
    let ext_row = environment.constraint(keys.extend_integer_word);
    let ao_key = keys.address_offset;
    let ao_row = ao_key.and_then(|key| environment.constraint(key));
    let add_imm_row = environment.constraint(keys.add_i64_immediate);
    let sub_imm_row = environment.constraint(keys.subtract_i64_immediate);
    let cmp0_row = environment.constraint(keys.compare_i64_zero);
    let cmp_imm_row = environment.constraint(keys.compare_i64_immediate);
    let architecture = environment.physical().model().architecture;
    let is_x86_64 = architecture == target::Architecture::X86_64;
    let is_aarch64 = architecture == target::Architecture::Aarch64;
    let can_encode_logical_imm = |mask: u64| -> bool {
        (is_x86_64 && i32::try_from(mask as i64).is_ok())
            || (is_aarch64
                && selected_instructions::instructions::aarch64_logical_immediate_encoding(mask)
                    .is_some())
    };

    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let can_rewrite = |row: &RegisterInstructionConstraint,
                       expected_len: usize,
                       existing: &SelectedInstruction|
     -> bool {
        (!has_mem_accesses || !mem_access_insts.contains(existing.id.0))
            && row.operands.len() == expected_len
            && row
                .operands
                .iter()
                .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
            && row_effects_fit(row, existing)
    };
    let def_counts = &mut scratch.def_counts;
    def_counts.clear();
    let block_entry_param_seen = &mut scratch.block_entry_param_seen;
    block_entry_param_seen.clear();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && block_entry_param_seen.insert(reg.id.0))
        {
            let count = def_counts.get_or_insert_with(reg.id, || 0);
            *count = count.saturating_add(1);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let count = def_counts.get_or_insert_with(operand.virtual_register, || 0);
                    *count = count.saturating_add(1);
                }
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            if matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                let count = def_counts.get_or_insert_with(operand.virtual_register, || 0);
                *count = count.saturating_add(1);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && block_entry_param_seen.insert(reg.0)
                {
                    let count = def_counts.get_or_insert_with(reg, || 0);
                    *count = count.saturating_add(1);
                }
            });
        }
    }
    let global_consts = &mut scratch.global_consts;
    global_consts.clear();
    let global_masked_mod64 = &mut scratch.global_masked_mod64;
    global_masked_mod64.clear();
    let mask6_defs = &mut scratch.mask6_defs;
    mask6_defs.clear();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let has_fixed_or_tied = inst.operands.iter().any(|operand| {
                operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || (operand.access != RegisterOperandAccess::Def && operand.early_clobber)
            });
            if has_fixed_or_tied {
                continue;
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Constant and mod-64 mask pre-scan only collects MaterializeI64 and BitwiseAndI64Mask; other instructions are skipped.
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if !multi_def_vregs.contains(&destination)
                        && def_counts.get(&destination).copied() == Some(1)
                        && let Some(constant) = integer_value_to_u64(value)
                    {
                        global_consts.insert(destination, constant);
                    }
                }
                SelectedInstructionKind::BitwiseAndI64Mask { width: 6 }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].class == inst.operands[1].class =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def_vregs.contains(&destination)
                        && !multi_def_vregs.contains(&source)
                        && def_counts.get(&destination).copied() == Some(1)
                        && def_counts.get(&source).copied().unwrap_or(0) <= 1
                    {
                        global_masked_mod64.insert(destination, source);
                        if inst.provenance.edges.is_empty()
                            && !inst.provenance.has_any_obligations()
                        {
                            mask6_defs.insert(destination, (b_idx, i_idx));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let const_defs = &mut scratch.const_defs;
    const_defs.clear();
    let folded_into = &mut scratch.folded_into;
    folded_into.clear();
    let folded_mask6_into = &mut scratch.folded_mask6_into;
    folded_mask6_into.clear();

    let mut consts = std::mem::replace(&mut scratch.consts, VregStampMap::new());
    let mut clean_bits = std::mem::replace(&mut scratch.clean_bits, VregStampMap::new());
    let mut masked_mod64 = std::mem::replace(&mut scratch.masked_mod64, VregStampMap::new());
    let mut linear_offset = std::mem::replace(&mut scratch.linear_offset, VregStampMap::new());
    let mut indexed_bva = std::mem::replace(&mut scratch.indexed_bva, BvaTable::new());

    let mut changed = false;
    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        consts.clear();
        clean_bits.clear();
        masked_mod64.clear();
        linear_offset.clear();
        indexed_bva.clear();
        let mut pending_commuted_compare: Option<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            SelectedInstructionKind,
            RegisterConstraintKey,
            &RegisterInstructionConstraint,
        )> = None;
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            if pending_commuted_compare.is_some()
                && (inst.kind.effect().touches_flags
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty())
            {
                pending_commuted_compare = None;
            }
            let get_const = |register: VirtualRegisterId, consts: &VregStampMap<u64>| {
                consts
                    .get(&register)
                    .or_else(|| global_consts.get(&register))
                    .copied()
            };
            let mut rewrite = |inst: &mut SelectedInstruction,
                               kind: SelectedInstructionKind,
                               key: RegisterConstraintKey,
                               row: &RegisterInstructionConstraint,
                               vregs: &[VirtualRegisterId]| {
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && const_defs.contains_key(&operand.virtual_register)
                        && !vregs.contains(&operand.virtual_register)
                    {
                        folded_into.insert_first(operand.virtual_register, (b_idx, i_idx));
                    }
                }
                inst.kind = kind;
                inst.constraint = key;
                inst.operands = make_operands(row, vregs).into();
                inst.implicit_uses = (row.implicit_uses).as_slice().into();
                inst.implicit_defs = (row.implicit_defs).as_slice().into();
                inst.clobbers = (row.clobbers).as_slice().into();
                changed = true;
            };
            let has_fixed_or_tied = inst.operands.iter().any(|operand| {
                operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || (operand.access != RegisterOperandAccess::Def && operand.early_clobber)
            });
            let is_fixed_count_shift = matches!(
                inst.kind,
                SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                    | SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
            ) && inst.operands.len() == 3
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[2].fixed_view.is_none()
                && inst
                    .operands
                    .iter()
                    .all(|operand| operand.tied_to.is_none())
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber;
            if !has_fixed_or_tied {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted immediate-folding peephole match; unmatched instructions are left unchanged.
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        let destination = inst.operands[0].virtual_register;
                        if !multi_def_vregs.contains(&destination)
                            && inst.provenance.edges.is_empty()
                            && !inst.provenance.has_any_obligations()
                        {
                            const_defs.insert(destination, (b_idx, i_idx));
                        }
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination)
                            && let Some(constant) = integer_value_to_u64(value)
                        {
                            record_const_and_bits(
                                &mut consts,
                                &mut clean_bits,
                                destination,
                                constant,
                            );
                        }
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        let source_bits = clean_bits.get(&source).copied();
                        let source_lin = linear_offset.get(&source).copied();
                        let src_mod64 = masked_mod64.get(&source).copied();
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            if let Some(constant) = source_const {
                                consts.insert(destination, constant);
                            }
                            if let Some(bits) = source_bits {
                                clean_bits.insert(destination, bits);
                            }
                            if let Some(lin) = source_lin {
                                linear_offset.insert(destination, lin);
                            }
                            if let Some(raw) = src_mod64 {
                                masked_mod64.insert(destination, raw);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        let source_lin = linear_offset.get(&source).copied();
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let Some(constant) = source_const
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_add(u64::from(byte_offset));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&destination)
                            && !multi_def_vregs.contains(&source)
                        {
                            let (root, base_off) = source_lin.unwrap_or((source, 0));
                            if let Some(total) = base_off.checked_add(u64::from(byte_offset)) {
                                linear_offset.insert(destination, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        let source_lin = linear_offset.get(&source).copied();
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(imm), Some(row)) =
                            (source_const, integer_value_to_u64(immediate), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_add(imm);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&destination)
                            && !multi_def_vregs.contains(&source)
                            && let Some(imm) = integer_value_to_u64(immediate)
                        {
                            let (root, base_off) = source_lin.unwrap_or((source, 0));
                            if let Some(total) = base_off.checked_add(imm) {
                                linear_offset.insert(destination, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(imm), Some(row)) =
                            (source_const, integer_value_to_u64(immediate), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_sub(imm);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_shl(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        let source_bits = clean_bits.get(&source).copied();
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_shr(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        } else if !multi_def_vregs.contains(&destination) {
                            let remaining_bits = 64u8.saturating_sub(shift);
                            let out_bits = source_bits
                                .unwrap_or(64)
                                .saturating_sub(shift)
                                .min(remaining_bits);
                            clean_bits.insert(destination, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value =
                                ((constant as i64).wrapping_shr(u32::from(shift))) as u64;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.rotate_right(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI32Immediate { shift }
                        if inst.operands.len() == 2 && (1..=31).contains(&shift) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value =
                                u64::from((constant as u32).rotate_right(u32::from(shift)));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        } else if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, 32);
                        }
                        continue;
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant.wrapping_add(i64::from(offset) as u64);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant & mask;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        } else if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, (64 - mask.leading_zeros()) as u8);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseOrI64Immediate { mask }
                    | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                        if inst.operands.len() == 2 =>
                    {
                        let is_or = matches!(
                            inst.kind,
                            SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                        );
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = if is_or {
                                constant | mask
                            } else {
                                constant ^ mask
                            };
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExtractBitsU64 { shift, width }
                        if inst.operands.len() == 2
                            && shift >= 1
                            && width >= 1
                            && u16::from(shift) + u16::from(width) <= 64 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let source_const = get_const(source, &consts);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(constant), Some(row)) = (source_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let shifted = constant >> shift;
                            let folded_value = if width == 64 {
                                shifted
                            } else {
                                shifted & ((1u64 << width) - 1)
                            };
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                        } else if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, width);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2 && (1..=63).contains(&width) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let mask = (1u64 << width) - 1;
                        if let (Some(&constant), Some(row)) = (consts.get(&source), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant & mask;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        let mut kept_mask6 = false;
                        if is_clean_within(&clean_bits, source, width)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[source, destination],
                            );
                        } else if matches!(width, 8 | 16 | 32)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            let zext = match width {
                                8 => SelectedInstructionKind::ZeroExtendU8,
                                16 => SelectedInstructionKind::ZeroExtendU16,
                                _ => SelectedInstructionKind::ZeroExtendU32,
                            };
                            rewrite(inst, zext, keys.copy_i64, row, &[source, destination]);
                        } else if width == 6 {
                            kept_mask6 = true;
                        }
                        let out_bits = clean_bits.get(&source).copied().unwrap_or(64).min(width);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, out_bits);
                            if kept_mask6 && !multi_def_vregs.contains(&source) {
                                masked_mod64.insert(destination, source);
                                if inst.provenance.edges.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                {
                                    mask6_defs.insert(destination, (b_idx, i_idx));
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load8Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|operand| operand.access == RegisterOperandAccess::Def)
                        {
                            let destination = dst_op.virtual_register;
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                clean_bits.insert(destination, 8);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load16Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|operand| operand.access == RegisterOperandAccess::Def)
                        {
                            let destination = dst_op.virtual_register;
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                clean_bits.insert(destination, 16);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                    | SelectedInstructionKind::Load32Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|operand| operand.access == RegisterOperandAccess::Def)
                        {
                            let destination = dst_op.virtual_register;
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                clean_bits.insert(destination, 32);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU8 if inst.operands.len() == 2 => {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if let (Some(&constant), Some(row)) = (consts.get(&source), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant & 0xff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, source, 8)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[source, destination],
                            );
                        }
                        let out_bits = clean_bits.get(&source).copied().unwrap_or(8).min(8);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU16 if inst.operands.len() == 2 => {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if let (Some(&constant), Some(row)) = (consts.get(&source), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant & 0xffff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, source, 16)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[source, destination],
                            );
                        }
                        let out_bits = clean_bits.get(&source).copied().unwrap_or(16).min(16);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU32 if inst.operands.len() == 2 => {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if let (Some(&constant), Some(row)) = (consts.get(&source), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let folded_value = constant & 0xffff_ffff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, source, 32)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[source, destination],
                            );
                        }
                        let out_bits = clean_bits.get(&source).copied().unwrap_or(32).min(32);
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            clean_bits.insert(destination, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&destination) {
                            if width <= 32 {
                                clean_bits.insert(destination, width);
                            }
                            if width == 6 && !multi_def_vregs.contains(&source) {
                                masked_mod64.insert(destination, source);
                                if inst.provenance.edges.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                {
                                    mask6_defs.insert(destination, (b_idx, i_idx));
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let (Some(left_const), Some(right_const), Some(row)) = (
                            get_const(left_register, &consts),
                            get_const(right_register, &consts),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let folded_value = left_const & right_const;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        if left_register == right_register
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[left_register, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                        let pair = get_const(right_register, &consts)
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                get_const(left_register, &consts)
                                    .map(|constant| (right_register, constant))
                            });
                        let mut new_mask6_base = None;
                        if let Some((base, constant)) = pair
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if constant == 0
                                && let Some(mrow) = mat_row
                                && can_rewrite(mrow, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(0),
                                    },
                                    keys.materialize_i64,
                                    mrow,
                                    &[destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&destination) {
                                    consts.insert(destination, 0);
                                    clean_bits.insert(destination, 0);
                                }
                                continue;
                            } else if constant == u64::MAX
                                || (constant > 0
                                    && constant < u64::MAX
                                    && (constant & (constant + 1)) == 0
                                    && is_clean_within(
                                        &clean_bits,
                                        base,
                                        (constant + 1).trailing_zeros() as u8,
                                    ))
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if constant == 0xff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU8,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if constant == 0xffff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU16,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if constant == 0xffff_ffff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU32,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if (1..=0x7fff_ffff).contains(&constant)
                                && (constant & (constant + 1)) == 0
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                let width = (constant + 1).trailing_zeros() as u8;
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseAndI64Mask { width },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, destination],
                                );
                                if width == 6
                                    && !multi_def_vregs.contains(&destination)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    new_mask6_base = Some(base);
                                }
                            } else if can_encode_logical_imm(constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseAndI64Immediate {
                                        mask: constant,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, destination],
                                );
                            }
                        }
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let Some(base) = new_mask6_base {
                            masked_mod64.insert(destination, base);
                            if inst.provenance.edges.is_empty()
                                && !inst.provenance.has_any_obligations()
                            {
                                mask6_defs.insert(destination, (b_idx, i_idx));
                            }
                        }
                        if !multi_def_vregs.contains(&destination)
                            && let Some((_, constant)) = pair
                        {
                            clean_bits.insert(destination, (64 - constant.leading_zeros()) as u8);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseXorI64 if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if left_register == right_register
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(0),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(&mut consts, &mut clean_bits, destination, 0);
                            }
                            continue;
                        }
                        if let (Some(left_const), Some(right_const), Some(row)) = (
                            get_const(left_register, &consts),
                            get_const(right_register, &consts),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let folded_value = left_const ^ right_const;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        let pair = get_const(right_register, &consts)
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                get_const(left_register, &consts)
                                    .map(|constant| (right_register, constant))
                            });
                        if let Some((base, constant)) = pair {
                            if constant == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if can_encode_logical_imm(constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseXorI64Immediate {
                                        mask: constant,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, destination],
                                );
                            }
                        }
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        continue;
                    }
                    SelectedInstructionKind::BitwiseOrI64 if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if left_register == right_register
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[left_register, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                        if let (Some(left_const), Some(right_const), Some(row)) = (
                            get_const(left_register, &consts),
                            get_const(right_register, &consts),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let folded_value = left_const | right_const;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(folded_value)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    folded_value,
                                );
                            }
                            continue;
                        }
                        let pair = get_const(right_register, &consts)
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                get_const(left_register, &consts)
                                    .map(|constant| (right_register, constant))
                            });
                        if let Some((base, constant)) = pair {
                            if constant == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                            } else if constant == u64::MAX
                                && let Some(mrow) = mat_row
                                && can_rewrite(mrow, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                                    },
                                    keys.materialize_i64,
                                    mrow,
                                    &[destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&destination) {
                                    consts.insert(destination, u64::MAX);
                                    clean_bits.insert(destination, 64);
                                }
                                continue;
                            } else if can_encode_logical_imm(constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseOrI64Immediate {
                                        mask: constant,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, destination],
                                );
                            }
                        }
                        clear_dst_facts(
                            destination,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        continue;
                    }
                    SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let (Some(&left_const), Some(&right_const), Some(row)) = (
                            consts.get(&left_register),
                            consts.get(&right_register),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let prod = left_const.wrapping_mul(right_const);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(prod)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    prod,
                                );
                            }
                            continue;
                        }
                        let pair = consts
                            .get(&right_register)
                            .copied()
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                consts
                                    .get(&left_register)
                                    .copied()
                                    .map(|constant| (right_register, constant))
                            });
                        if let Some((base, constant)) = pair
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if constant == 1 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if constant >= 2
                                && constant.is_power_of_two()
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: constant.trailing_zeros() as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let Some(constant) = get_const(right_register, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if constant == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: constant as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let Some(constant) = get_const(right_register, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if constant == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift: constant as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&destination) {
                                    let out_bits = 64u8.saturating_sub(constant as u8);
                                    clean_bits.insert(destination, out_bits);
                                }
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let Some(constant) = get_const(right_register, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if constant == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&constant)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightI64Immediate {
                                        shift: constant as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingSubtractI64 if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if left_register == right_register
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(0),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(&mut consts, &mut clean_bits, destination, 0);
                            }
                            continue;
                        }
                        if let (Some(left_const), Some(right_const), Some(row)) = (
                            get_const(left_register, &consts),
                            get_const(right_register, &consts),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let diff = left_const.wrapping_sub(right_const);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(diff)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    diff,
                                );
                            }
                            continue;
                        }
                        if let Some(constant) = get_const(right_register, &consts) {
                            if constant == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(constant)
                                && let Some(row) = sub_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(constant)),
                                    },
                                    keys.subtract_i64_immediate,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if is_x86_64
                                && let Ok(offset) = i32::try_from(constant.wrapping_neg() as i64)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[left_register, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let (Some(&left_const), Some(&right_const), Some(row)) = (
                            consts.get(&left_register),
                            consts.get(&right_register),
                            mat_row,
                        ) && can_rewrite(row, 1, inst)
                        {
                            let sum = left_const.wrapping_add(right_const);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(sum)),
                                },
                                keys.materialize_i64,
                                row,
                                &[destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination) {
                                record_const_and_bits(
                                    &mut consts,
                                    &mut clean_bits,
                                    destination,
                                    sum,
                                );
                            }
                            continue;
                        }
                        let immediate_pair = get_const(right_register, &consts)
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                get_const(left_register, &consts)
                                    .map(|constant| (right_register, constant))
                            });
                        if let Some((base, constant)) = immediate_pair {
                            if constant == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if architecture == target::Architecture::Aarch64
                                && constant > 4095
                                && matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)
                                && environment.admits_scalar_unsigned_immediate(constant)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                // Keep page-sized scalar sums visible as arithmetic to the DAG.
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate {
                                        offset: constant as i32,
                                    },
                                    keys.add_i64_immediate,
                                    row,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(constant)
                                && let (Some(key), Some(row)) = (ao_key, ao_row)
                                && can_rewrite(row, 2, inst)
                            {
                                let base_lin = linear_offset.get(&base).copied();
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::AddressOffset {
                                        byte_offset: constant as u32,
                                    },
                                    key,
                                    row,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&destination)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    let (root, base_off) = base_lin.unwrap_or((base, 0));
                                    if let Some(total) = base_off.checked_add(constant) {
                                        linear_offset.insert(destination, (root, total));
                                    }
                                }
                                continue;
                            } else if is_x86_64
                                && matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)
                                && let Ok(offset) = i32::try_from(constant as i64)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[base, destination],
                                );
                                clear_dst_facts(
                                    destination,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                        if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                            && !multi_def_vregs.contains(&destination)
                        {
                            // Reassociate `ByteViewAddress(base, idx + C)` into
                            // `AddressOffset(ByteViewAddress(base, idx), C)` when
                            // `ByteViewAddress(base, idx)` is already computed in this block.
                            let reassoc = [
                                (left_register, right_register),
                                (right_register, left_register),
                            ]
                            .into_iter()
                            .find_map(|(ptr_op, idx_op)| {
                                let &(root_idx, linear_off) = linear_offset.get(&idx_op)?;
                                let &base_ptr = indexed_bva.get(&(ptr_op, root_idx))?;
                                Some((base_ptr, linear_off))
                            });
                            if let Some((base_ptr, reassoc_offset)) = reassoc
                                && is_pure_scalar_provenance(&inst.provenance)
                            {
                                if reassoc_offset == 0
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[base_ptr, destination],
                                    );
                                    clear_dst_facts(
                                        destination,
                                        &mut consts,
                                        &mut clean_bits,
                                        &mut masked_mod64,
                                        &mut linear_offset,
                                    );
                                    continue;
                                } else if environment
                                    .admits_scalar_unsigned_immediate(reassoc_offset)
                                    && let (Some(key), Some(row)) = (ao_key, ao_row)
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::AddressOffset {
                                            byte_offset: reassoc_offset as u32,
                                        },
                                        key,
                                        row,
                                        &[base_ptr, destination],
                                    );
                                    clear_dst_facts(
                                        destination,
                                        &mut consts,
                                        &mut clean_bits,
                                        &mut masked_mod64,
                                        &mut linear_offset,
                                    );
                                    linear_offset.insert(destination, (base_ptr, reassoc_offset));
                                    continue;
                                }
                            }
                            if !multi_def_vregs.contains(&left_register)
                                && !multi_def_vregs.contains(&right_register)
                            {
                                indexed_bva
                                    .insert_first((left_register, right_register), destination);
                                indexed_bva
                                    .insert_first((right_register, left_register), destination);
                            }
                        }
                    }
                    SelectedInstructionKind::ExactAddI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        let immediate_pair = get_const(right_register, &consts)
                            .map(|constant| (left_register, constant))
                            .or_else(|| {
                                get_const(left_register, &consts)
                                    .map(|constant| (right_register, constant))
                            });
                        if let Some((base, constant)) = immediate_pair
                            && environment.admits_scalar_unsigned_immediate(constant)
                            && let Some(row) = add_imm_row
                            && can_rewrite(row, 2, inst)
                        {
                            let base_lin = linear_offset.get(&base).copied();
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactAddI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(constant)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.add_i64_immediate,
                                row,
                                &[base, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&destination)
                                && !multi_def_vregs.contains(&base)
                            {
                                let (root, base_off) = base_lin.unwrap_or((base, 0));
                                if let Some(total) = base_off.checked_add(constant) {
                                    linear_offset.insert(destination, (root, total));
                                }
                            }
                            continue;
                        }
                    }
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if let Some(constant) = get_const(right_register, &consts)
                            && environment.admits_scalar_unsigned_immediate(constant)
                            && let Some(row) = sub_imm_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactSubtractI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(constant)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.subtract_i64_immediate,
                                row,
                                &[left_register, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                    }
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        if let Some(constant) = get_const(right_register, &consts) {
                            if constant == 0
                                && let Some(row) = cmp0_row
                                && can_rewrite(row, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Zero,
                                    keys.compare_i64_zero,
                                    row,
                                    &[left_register],
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(constant)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(constant)),
                                    },
                                    keys.compare_i64_immediate,
                                    row,
                                    &[left_register],
                                );
                                continue;
                            } else if is_x86_64
                                && let Ok(signed_imm) = i32::try_from(constant as i64)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                let immediate = if signed_imm >= 0 {
                                    IntegerValue::Unsigned(u128::from(signed_imm as u64))
                                } else {
                                    IntegerValue::Signed(i128::from(signed_imm))
                                };
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Immediate { immediate },
                                    keys.compare_i64_immediate,
                                    row,
                                    &[left_register],
                                );
                                continue;
                            }
                        } else if left_register != right_register
                            && let Some(constant) = get_const(left_register, &consts)
                        {
                            if constant == 0
                                && let Some(row) = cmp0_row
                                && can_rewrite(row, 1, inst)
                            {
                                pending_commuted_compare = Some((
                                    i_idx,
                                    left_register,
                                    right_register,
                                    SelectedInstructionKind::CompareI64Zero,
                                    keys.compare_i64_zero,
                                    row,
                                ));
                            } else if environment.admits_scalar_unsigned_immediate(constant)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                pending_commuted_compare = Some((
                                    i_idx,
                                    left_register,
                                    right_register,
                                    SelectedInstructionKind::CompareI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(constant)),
                                    },
                                    keys.compare_i64_immediate,
                                    row,
                                ));
                            } else if is_x86_64
                                && let Ok(signed_imm) = i32::try_from(constant as i64)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                let immediate = if signed_imm >= 0 {
                                    IntegerValue::Unsigned(u128::from(signed_imm as u64))
                                } else {
                                    IntegerValue::Signed(i128::from(signed_imm))
                                };
                                pending_commuted_compare = Some((
                                    i_idx,
                                    left_register,
                                    right_register,
                                    SelectedInstructionKind::CompareI64Immediate { immediate },
                                    keys.compare_i64_immediate,
                                    row,
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            } else if is_fixed_count_shift {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                if let Some(constant) = get_const(right_register, &consts) {
                    if constant == 0 {
                        if let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[left_register, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                    } else if (1..=63).contains(&constant)
                        && let Some(erow) = ext_row
                        && can_rewrite(erow, 2, inst)
                    {
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "guarded by is_fixed_count_shift matching only the six 64-bit shift kinds"
                        )]
                        let immediate_kind = match inst.kind {
                            SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::ExactShiftLeftI64 { .. } => {
                                Some(SelectedInstructionKind::ShiftLeftI64Immediate {
                                    shift: constant as u8,
                                })
                            }
                            SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::ExactShiftRightU64 { .. } => {
                                Some(SelectedInstructionKind::ShiftRightU64Immediate {
                                    shift: constant as u8,
                                })
                            }
                            SelectedInstructionKind::WrappingShiftRightI64
                            | SelectedInstructionKind::ExactShiftRightI64 { .. } => {
                                Some(SelectedInstructionKind::ShiftRightI64Immediate {
                                    shift: constant as u8,
                                })
                            }
                            _ => None,
                        };
                        if let Some(new_kind) = immediate_kind {
                            let is_shr_u = matches!(
                                new_kind,
                                SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            );
                            rewrite(
                                inst,
                                new_kind,
                                keys.extend_integer_word,
                                erow,
                                &[left_register, destination],
                            );
                            clear_dst_facts(
                                destination,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if is_shr_u && !multi_def_vregs.contains(&destination) {
                                let out_bits = 64u8.saturating_sub(constant as u8);
                                clean_bits.insert(destination, out_bits);
                            }
                            continue;
                        }
                    }
                }
            }
            // Elide redundant `& 63` (`BitwiseAndI64Mask { width: 6 }`) on wrapping 64-bit
            // register shift counts: AArch64 `lslv`/`lsrv`/`asrv` and x86-64 64-bit
            // `shl`/`shr`/`sar` already mask the shift count by `& 63` in hardware.
            // Exact shifts carry a checked proof obligation over the masked count operand,
            // so their count operand identity must stay intact for fact-transport auditing.
            if matches!(
                inst.kind,
                SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::WrappingShiftRightI64
            ) && inst.operands.len() == 3
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[1].early_clobber
                && !inst
                    .operands
                    .iter()
                    .any(|operand| operand.tied_to == Some(1))
            {
                let right_register = inst.operands[1].virtual_register;
                if let Some(&raw_cnt) = masked_mod64
                    .get(&right_register)
                    .or_else(|| global_masked_mod64.get(&right_register))
                    && !multi_def_vregs.contains(&raw_cnt)
                {
                    inst.operands[1].virtual_register = raw_cnt;
                    changed = true;
                    if let Some(&(mask_b, _)) = mask6_defs.get(&right_register)
                        && mask_b == b_idx
                    {
                        folded_mask6_into.insert_first(right_register, (b_idx, i_idx));
                    }
                }
            }
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    consts.remove(&operand.virtual_register);
                    clean_bits.remove(&operand.virtual_register);
                    masked_mod64.remove(&operand.virtual_register);
                    linear_offset.remove(&operand.virtual_register);
                }
            }
        }
        if let Some((cmp_idx, lhs_const, right_register, new_kind, new_key, new_row)) =
            pending_commuted_compare
            && commute_branch_for_swapped_compare(
                &mut block.terminator,
                &block.instructions[cmp_idx].implicit_defs,
            )
        {
            let comparison_instruction = &mut block.instructions[cmp_idx];
            if const_defs.contains_key(&lhs_const) {
                folded_into.insert_first(lhs_const, (b_idx, cmp_idx));
            }
            comparison_instruction.kind = new_kind;
            comparison_instruction.constraint = new_key;
            comparison_instruction.operands = make_operands(new_row, &[right_register]).into();
            comparison_instruction.implicit_uses = (new_row.implicit_uses).as_slice().into();
            comparison_instruction.implicit_defs = (new_row.implicit_defs).as_slice().into();
            comparison_instruction.clobbers = (new_row.clobbers).as_slice().into();
            changed = true;
        }
    }

    if !folded_into.is_empty() || !folded_mask6_into.is_empty() {
        let used = collect_used_vregs(function);
        let settlements: Vec<(SelectedBlockId, usize)> = function
            .boundary_settlements
            .iter()
            .map(|settlement| (settlement.block, settlement.instruction_index as usize))
            .collect();
        let transfer_folded_provenance = |blocks: &mut selected_instructions::SelectedBlocks,
                                          src_b: usize,
                                          src_i: usize,
                                          cons_b: usize,
                                          cons_i: usize| {
            if src_b != cons_b || src_i >= cons_i {
                return;
            }
            let block_id = blocks[cons_b].id;
            let block_insts = &blocks[cons_b].instructions;
            let source_prov = &block_insts[src_i].provenance;
            if !source_prov.edges.is_empty() || source_prov.has_any_obligations() {
                return;
            }
            if !source_prov.work.is_empty() {
                if ((src_i + 1)..=cons_i)
                    .any(|between_index| is_work_motion_barrier(&block_insts[between_index]))
                    || settlements.iter().any(|&(blk, settlement_index)| {
                        blk == block_id && settlement_index >= src_i && settlement_index <= cons_i
                    })
                {
                    return;
                }
                let mut candidate = block_insts[cons_i].provenance.clone();
                merge_provenance_into(&mut candidate, source_prov.clone());
                if !candidate.work_settles_only_claimed_sites() {
                    return;
                }
            }
            let taken = std::mem::take(&mut blocks[src_b].instructions[src_i].provenance);
            merge_provenance_into(&mut blocks[cons_b].instructions[cons_i].provenance, taken);
        };
        for &(const_vreg, (cons_b, cons_i)) in folded_into.sorted_entries() {
            if used.contains(const_vreg.0) || multi_def_vregs.contains(&const_vreg) {
                continue;
            }
            let Some(&(mat_b, mat_i)) = const_defs.get(&const_vreg) else {
                continue;
            };
            transfer_folded_provenance(&mut function.blocks, mat_b, mat_i, cons_b, cons_i);
        }
        for &(mask_vreg, (cons_b, cons_i)) in folded_mask6_into.sorted_entries() {
            if used.contains(mask_vreg.0) || multi_def_vregs.contains(&mask_vreg) {
                continue;
            }
            let Some(&(mask_b, mask_i)) = mask6_defs.get(&mask_vreg) else {
                continue;
            };
            transfer_folded_provenance(&mut function.blocks, mask_b, mask_i, cons_b, cons_i);
        }
    }
    scratch.consts = consts;
    scratch.clean_bits = clean_bits;
    scratch.masked_mod64 = masked_mod64;
    scratch.linear_offset = linear_offset;
    scratch.indexed_bva = indexed_bva;
    changed
}
