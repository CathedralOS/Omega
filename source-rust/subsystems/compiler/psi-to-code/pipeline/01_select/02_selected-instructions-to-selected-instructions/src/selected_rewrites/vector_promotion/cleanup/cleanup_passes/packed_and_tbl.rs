// Packed register fusion, x86 TBL/mul-high passes, and AArch64 128-bit frame-transfer pairing.

use super::*;

/// Post-promotion packed register fusions.
///
/// AArch64 matches the arithmetic and narrowing forms below. x86-64
/// rounds and narrows i32 pairs with shifts of 18 through 31. That
/// range permits packing before the rounding addition.
///
/// The AArch64 forms include:
/// - `PackedMulI32x4Reg(a, b) + PackedAddU32x4Reg(c, prod)` -> `PackedMulAddI32x4Reg(a, b, c)` (`mla.4s`)
/// - `PackedMulI32x4Reg(a, b) + PackedSubI32x4Reg(c, prod)` -> `PackedMulSubI32x4Reg(a, b, c)` (`mls.4s`)
/// - `PackedMulI16x8Reg(a, b) + PackedAddI16x8Reg(c, prod)` -> `PackedMulAddI16x8Reg(a, b, c)` (`mla.8h`)
/// - `PackedMulI16x8Reg(a, b) + PackedSubI16x8Reg(c, prod)` -> `PackedMulSubI16x8Reg(a, b, c)` (`mls.8h`)
/// - `2x PackedWidenU8x8ToI16x8Reg + PackedAddI16x8Reg` -> `PackedWidenAddU8x8ToI16x8Reg` (`uaddl.8h`)
/// - `2x PackedWidenU8x8ToI16x8Reg + PackedMulI16x8Reg` -> `PackedWidenMulU8x8ToU16x8Reg` (`umull.8h`)
/// - `PackedWidenMulU8x8ToU16x8Reg(a, b) + PackedAddI16x8Reg(c, prod)` -> `PackedWidenMulAddU8x8ToU16x8Reg(a, b, c)` (`umlal.8h`)
/// - `2x PackedWidenU8x8ToI16x8Reg + PackedMulAddI16x8Reg` -> `PackedWidenMulAddU8x8ToU16x8Reg` (`umlal.8h`)
/// - `2x PackedRoundingShiftRightArithmeticI32x4Reg { count } + PackedPackI32x4PairToI16x8SaturatingReg`
///   -> `PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count }` (`sqrshrn.4h` + `sqrshrn2.8h`)
/// - `2x PackedShiftRightArithmeticI16x8Reg { count } + PackedNarrowPairI16x8ToU8x16SaturatingReg`
///   -> `PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count }` (`sqshrun.8b` + `sqshrun2.16b`)
/// - `PackedShiftRightArithmeticI16x8Reg { count } + PackedNarrowI16x8ToU8x8SaturatingReg`
///   -> `PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count }` (`sqshrun.8b`)
/// - `2x PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } + PackedConcatU8x8Reg`
///   -> `PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count }` (`sqrshrun.8b` + `sqrshrun2.16b`)
pub(in crate::selected_rewrites::vector_promotion) fn fuse_packed_reg_ops(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let architecture = environment.physical().model().architecture;
    let is_aarch64 = architecture == target::Architecture::Aarch64;
    if !is_aarch64 && architecture != target::Architecture::X86_64 {
        return false;
    }
    let rounding_pack_counts = if is_aarch64 { 1..=16 } else { 18..=31 };
    let clean_row_effects = |row: &RegisterInstructionConstraint, expected_operands: usize| {
        row.operands.len() == expected_operands
            && expected_operands >= 2
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row.operands.iter().all(|operand| {
                operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
            })
            && row.operands[..expected_operands - 1]
                .iter()
                .all(|operand| operand.access == RegisterOperandAccess::Use)
            && row.operands[expected_operands - 1].access == RegisterOperandAccess::Def
            && row.operands.first().is_some_and(|first| {
                row.operands
                    .iter()
                    .all(|operand| operand.class == first.class)
            })
    };
    let inst_is_unconstrained = |inst: &SelectedInstruction, allow_def_early_clobber: bool| {
        inst.operands.len() >= 2
            && inst.implicit_uses.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.operands[..inst.operands.len() - 1]
                .iter()
                .all(|operand| {
                    operand.access == RegisterOperandAccess::Use
                        && operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                })
            && {
                let def_operand = &inst.operands[inst.operands.len() - 1];
                def_operand.access == RegisterOperandAccess::Def
                    && def_operand.fixed_view.is_none()
                    && def_operand.tied_to.is_none()
                    && (allow_def_early_clobber || !def_operand.early_clobber)
            }
            && inst.operands.first().is_some_and(|first| {
                inst.operands
                    .iter()
                    .all(|operand| operand.class == first.class)
            })
    };
    let neon_constraint = |key: Option<RegisterConstraintKey>, expected_operands: usize| {
        key.filter(|_| is_aarch64)
            .and_then(|key| environment.constraint(key))
            .filter(|row| clean_row_effects(row, expected_operands))
    };
    let fma_key = packed_keys.fma_f32x4_reg;
    let fma_row = neon_constraint(fma_key, 4);
    let mla16_key = packed_keys.mul_add_i16x8_reg;
    let mla16_row = neon_constraint(mla16_key, 4);
    let uaddl_key = packed_keys.abs_diff_i16x8_reg;
    let uaddl_row = neon_constraint(uaddl_key, 3);
    let pack_key = packed_keys.round_pack_i32x4_pair_to_i16x8_reg;
    let pack_row = pack_key
        .and_then(|key| environment.constraint(key))
        .filter(|row| clean_row_effects(row, 3));
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg;
    let narrow_pair_row = neon_constraint(narrow_pair_key, 3);
    let narrow_u8x8_key = packed_keys.narrow_u8x8_reg;
    let narrow_u8x8_row = neon_constraint(Some(narrow_u8x8_key), 2);
    if fma_row.is_none()
        && mla16_row.is_none()
        && uaddl_row.is_none()
        && pack_row.is_none()
        && narrow_pair_row.is_none()
        && narrow_u8x8_row.is_none()
    {
        return false;
    }

    if !is_aarch64
        && !function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg {
                        count: 18..=31
                    }
                )
            })
        })
    {
        return false;
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let flag_units = environment
        .constraint(environment.selected_keys().compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let mut pinned_or_implicit_units = StampSet::new();
    let mut unknown_fixed_view = false;
    let record_view_units = |view_id: register_model::RegisterViewId,
                             pinned_units: &mut StampSet,
                             saw_unknown: &mut bool| {
        if let Some(view) = environment.physical().model().view(view_id) {
            for unit in view.units.iter().chain(view.write_units.iter()) {
                pinned_units.insert(u32::from(unit.0));
            }
        } else {
            *saw_unknown = true;
        }
    };
    for virtual_register in &function.virtual_registers {
        if let Some(view_id) = virtual_register.entry_fixed_view {
            record_view_units(
                view_id,
                &mut pinned_or_implicit_units,
                &mut unknown_fixed_view,
            );
        }
    }
    for block in &function.blocks {
        for instruction in block_instructions(block) {
            for operand in &instruction.operands {
                if let Some(view_id) = operand.fixed_view {
                    record_view_units(
                        view_id,
                        &mut pinned_or_implicit_units,
                        &mut unknown_fixed_view,
                    );
                }
            }
            for &unit in &instruction.implicit_uses {
                if !flag_units.contains(&unit) {
                    pinned_or_implicit_units.insert(u32::from(unit.0));
                }
            }
        }
    }
    let clobbers_safe_at = |block: &SelectedBlock,
                            inst_index: usize,
                            new_clobbers: &[register_model::RegisterUnitId]|
     -> bool {
        let existing = &block.instructions[inst_index].clobbers;
        for unit in new_clobbers {
            if existing.contains(unit) {
                continue;
            }
            if !flag_units.contains(unit) {
                if unknown_fixed_view || pinned_or_implicit_units.contains(u32::from(unit.0)) {
                    return false;
                }
                continue;
            }
            let mut killed = false;
            for after in block.instructions[inst_index + 1..]
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                if after.implicit_uses.contains(unit) {
                    return false;
                }
                if after.implicit_defs.contains(unit) || after.clobbers.contains(unit) {
                    killed = true;
                    break;
                }
            }
            if !killed
                && !super::strength_reduce::flags_dead_into_successors(
                    &block.terminator,
                    &flags_live_on_entry,
                )
            {
                return false;
            }
        }
        true
    };
    let can_transfer_producers =
        |instructions: &[SelectedInstruction], producers: &[usize], consumer_idx: usize| -> bool {
            if !instructions[consumer_idx]
                .provenance
                .work_settles_only_claimed_sites()
            {
                return false;
            }
            for &prod_idx in producers {
                if prod_idx >= consumer_idx {
                    return false;
                }
                let prod = &instructions[prod_idx];
                if prod.provenance.has_any_obligations()
                    || !prod.provenance.edges_slice().is_empty()
                    || !prod.provenance.work_settles_only_claimed_sites()
                {
                    return false;
                }
                if !prod.provenance.work_slice().is_empty()
                    && instructions[prod_idx + 1..consumer_idx].iter().any(|mid| {
                        mid.kind.effect().may_trap
                            || mid.kind.is_call_or_barrier()
                            || mid.provenance.has_any_obligations()
                    })
                {
                    return false;
                }
            }
            true
        };
    let registers_redefined_between = |instructions: &[SelectedInstruction],
                                       producer_index: usize,
                                       consumer_index: usize,
                                       source_registers: &[VirtualRegisterId]|
     -> bool {
        instructions[producer_index + 1..consumer_index]
            .iter()
            .any(|instruction| {
                instruction.operands.iter().any(|operand| {
                    matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && source_registers.contains(&operand.virtual_register)
                })
            })
    };
    let transfer_producers =
        |instructions: &mut [SelectedInstruction], producers: &[usize], consumer_idx: usize| {
            for &prod_idx in producers {
                let prod_prov = std::mem::take(&mut instructions[prod_idx].provenance);
                merge_provenance_into(&mut instructions[consumer_idx].provenance, prod_prov);
            }
        };

    let use_counts = collect_vreg_use_counts(function);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut rehomed_origins: Vec<(VirtualRegisterId, SelectedInstructionId, u16)> = Vec::new();
    let mut changed = false;
    let mut mul_defs: StampMap<(usize, VirtualRegisterId, VirtualRegisterId)> = StampMap::new();
    let mut mul16_defs: StampMap<(usize, VirtualRegisterId, VirtualRegisterId)> = StampMap::new();
    let mut umull_defs: StampMap<(usize, VirtualRegisterId, VirtualRegisterId)> = StampMap::new();
    let mut widen_u8x8_defs: StampMap<(usize, VirtualRegisterId)> = StampMap::new();
    let mut widen_high_u8x16_defs: StampMap<(usize, VirtualRegisterId)> = StampMap::new();
    let mut srshr_defs: StampMap<(usize, u8, VirtualRegisterId)> = StampMap::new();
    let mut sshr16_defs: StampMap<(usize, u8, VirtualRegisterId)> = StampMap::new();
    let mut sqrshrun16_defs: StampMap<(usize, u8, VirtualRegisterId)> = StampMap::new();

    for block in &mut function.blocks {
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        if is_aarch64 {
            changed |= super::aarch64_bitops_pack::fold_block(
                block,
                environment,
                packed_keys,
                &use_counts,
                &is_multi_def,
                &clobbers_safe_at,
                &origin_index,
                &mut rehomed_origins,
            );
        }
        mul_defs.clear();
        mul16_defs.clear();
        umull_defs.clear();
        widen_u8x8_defs.clear();
        widen_high_u8x16_defs.clear();
        srshr_defs.clear();
        sshr16_defs.clear();
        sqrshrun16_defs.clear();

        for i_idx in 0..block.instructions.len() {
            // `PackedConcatU8x8Reg` marks its Def operand `early_clobber` on AArch64;
            // fusing it into the paired `sqrshrun` form replaces the constraint with
            // `narrow_pair_row` (which uses q30/q31 scratch verified by `clobbers_safe_at`).
            let allow_def_early_clobber = is_aarch64
                && matches!(
                    block.instructions[i_idx].kind,
                    SelectedInstructionKind::PackedConcatU8x8Reg
                );
            if !inst_is_unconstrained(&block.instructions[i_idx], allow_def_early_clobber) {
                continue;
            }
            let (kind, op_len, op_class) = {
                let inst = &block.instructions[i_idx];
                (inst.kind, inst.operands.len(), inst.operands[0].class)
            };
            let trackable_producer = |inst: &SelectedInstruction,
                                      destination: VirtualRegisterId,
                                      _srcs: &[VirtualRegisterId]|
             -> bool {
                inst.provenance.edges_slice().is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work_settles_only_claimed_sites()
                    && !is_multi_def(destination)
                    && use_counts.get(destination.0).copied() == Some(1)
            };
            // Targeted fused-shift/mask peephole match; unmatched instructions are left unchanged.
            match kind {
                SelectedInstructionKind::PackedMulI32x4Reg if is_aarch64 && op_len == 3 => {
                    let inst = &block.instructions[i_idx];
                    let first_operand = inst.operands[0].virtual_register;
                    let second_operand = inst.operands[1].virtual_register;
                    let destination = inst.operands[2].virtual_register;
                    if trackable_producer(inst, destination, &[first_operand, second_operand]) {
                        mul_defs.insert(destination.0, (i_idx, first_operand, second_operand));
                    }
                }
                SelectedInstructionKind::PackedMulI16x8Reg if is_aarch64 && op_len == 3 => {
                    let (first_operand, second_operand, destination) = {
                        let inst = &block.instructions[i_idx];
                        (
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                            inst.operands[2].virtual_register,
                        )
                    };
                    if first_operand != second_operand
                        && let (Some(key), Some(row)) = (uaddl_key, uaddl_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) = (
                            widen_u8x8_defs.get(first_operand.0),
                            widen_u8x8_defs.get(second_operand.0),
                        )
                        && !registers_redefined_between(&block.instructions, l_idx, i_idx, &[l_src])
                        && !registers_redefined_between(&block.instructions, r_idx, i_idx, &[r_src])
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, destination]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                        }
                        transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                        changed = true;
                        let inst = &block.instructions[i_idx];
                        if trackable_producer(inst, destination, &[l_src, r_src]) {
                            umull_defs.insert(destination.0, (i_idx, l_src, r_src));
                        }
                    } else if trackable_producer(
                        &block.instructions[i_idx],
                        destination,
                        &[first_operand, second_operand],
                    ) {
                        mul16_defs.insert(destination.0, (i_idx, first_operand, second_operand));
                    }
                }
                SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
                    if is_aarch64 && op_len == 3 =>
                {
                    let inst = &block.instructions[i_idx];
                    let first_operand = inst.operands[0].virtual_register;
                    let second_operand = inst.operands[1].virtual_register;
                    let destination = inst.operands[2].virtual_register;
                    if trackable_producer(inst, destination, &[first_operand, second_operand]) {
                        umull_defs.insert(destination.0, (i_idx, first_operand, second_operand));
                    }
                }
                SelectedInstructionKind::PackedMulAddI16x8Reg if is_aarch64 && op_len == 4 => {
                    let (first_operand, second_operand, third_operand, destination) = {
                        let inst = &block.instructions[i_idx];
                        (
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                            inst.operands[2].virtual_register,
                            inst.operands[3].virtual_register,
                        )
                    };
                    if first_operand != second_operand
                        && let (Some(key), Some(row)) = (mla16_key, mla16_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) = (
                            widen_u8x8_defs.get(first_operand.0),
                            widen_u8x8_defs.get(second_operand.0),
                        )
                        && !registers_redefined_between(&block.instructions, l_idx, i_idx, &[l_src])
                        && !registers_redefined_between(&block.instructions, r_idx, i_idx, &[r_src])
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg;
                            inst.constraint = key;
                            inst.operands =
                                make_operands(row, &[l_src, r_src, third_operand, destination])
                                    .into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                        }
                        transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg if is_aarch64 && op_len == 2 => {
                    let inst = &block.instructions[i_idx];
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if trackable_producer(inst, destination, &[source]) {
                        widen_u8x8_defs.insert(destination.0, (i_idx, source));
                    }
                }
                SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
                    if is_aarch64 && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if trackable_producer(inst, destination, &[source]) {
                        widen_high_u8x16_defs.insert(destination.0, (i_idx, source));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { count }
                    if rounding_pack_counts.contains(&count) && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if trackable_producer(inst, destination, &[source]) {
                        srshr_defs.insert(destination.0, (i_idx, count, source));
                    }
                }
                SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                    if is_aarch64 && (1..=8).contains(&count) && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if trackable_producer(inst, destination, &[source]) {
                        sshr16_defs.insert(destination.0, (i_idx, count, source));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                    count,
                } if is_aarch64 && (1..=8).contains(&count) && op_len == 2 => {
                    let inst = &block.instructions[i_idx];
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if trackable_producer(inst, destination, &[source]) {
                        sqrshrun16_defs.insert(destination.0, (i_idx, count, source));
                    }
                }
                SelectedInstructionKind::PackedAddU32x4Reg if op_len == 3 => {
                    if let (Some(key), Some(row)) = (fma_key, fma_row)
                        && row.operands[0].class == op_class
                    {
                        let (lhs, rhs, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        let matched = if let Some(&(mul_idx, first_factor, second_factor)) =
                            mul_defs.get(rhs.0)
                        {
                            Some((mul_idx, first_factor, second_factor, lhs))
                        } else if let Some(&(mul_idx, first_factor, second_factor)) =
                            mul_defs.get(lhs.0)
                        {
                            Some((mul_idx, first_factor, second_factor, rhs))
                        } else {
                            None
                        };
                        if let Some((mul_idx, first_factor, second_factor, addend)) = matched
                            && !origin_index.has_other(block.instructions[i_idx].id, destination)
                            && !registers_redefined_between(
                                &block.instructions,
                                mul_idx,
                                i_idx,
                                &[first_factor, second_factor],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((destination, inst.id, 3));
                                inst.kind = SelectedInstructionKind::PackedMulAddI32x4Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(
                                    row,
                                    &[first_factor, second_factor, addend, destination],
                                )
                                .into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedAddI16x8Reg if is_aarch64 && op_len == 3 => {
                    let (lhs, rhs, destination) = {
                        let inst = &block.instructions[i_idx];
                        (
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                            inst.operands[2].virtual_register,
                        )
                    };
                    if lhs != rhs
                        && let (Some(key), Some(row)) = (uaddl_key, uaddl_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) =
                            (widen_u8x8_defs.get(lhs.0), widen_u8x8_defs.get(rhs.0))
                        && !registers_redefined_between(&block.instructions, l_idx, i_idx, &[l_src])
                        && !registers_redefined_between(&block.instructions, r_idx, i_idx, &[r_src])
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, destination]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                        }
                        transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                        changed = true;
                    } else if lhs != rhs
                        && let (Some(key), Some(row)) = (uaddl_key, uaddl_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) = (
                            widen_high_u8x16_defs.get(lhs.0),
                            widen_high_u8x16_defs.get(rhs.0),
                        )
                        && !registers_redefined_between(&block.instructions, l_idx, i_idx, &[l_src])
                        && !registers_redefined_between(&block.instructions, r_idx, i_idx, &[r_src])
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, destination]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                        }
                        transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                        changed = true;
                    } else if let (Some(key), Some(row)) = (mla16_key, mla16_row)
                        && row.operands[0].class == op_class
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                    {
                        let matched_umull = if let Some(&(mul_idx, first_factor, second_factor)) =
                            umull_defs.get(rhs.0)
                        {
                            Some((mul_idx, first_factor, second_factor, lhs))
                        } else if let Some(&(mul_idx, first_factor, second_factor)) =
                            umull_defs.get(lhs.0)
                        {
                            Some((mul_idx, first_factor, second_factor, rhs))
                        } else {
                            None
                        };
                        if let Some((mul_idx, first_factor, second_factor, addend)) = matched_umull
                            && !origin_index.has_other(block.instructions[i_idx].id, destination)
                            && !registers_redefined_between(
                                &block.instructions,
                                mul_idx,
                                i_idx,
                                &[first_factor, second_factor],
                            )
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((destination, inst.id, 3));
                                inst.kind =
                                    SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(
                                    row,
                                    &[first_factor, second_factor, addend, destination],
                                )
                                .into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                            changed = true;
                        } else {
                            let matched = if let Some(&(mul_idx, first_factor, second_factor)) =
                                mul16_defs.get(rhs.0)
                            {
                                Some((mul_idx, first_factor, second_factor, lhs))
                            } else if let Some(&(mul_idx, first_factor, second_factor)) =
                                mul16_defs.get(lhs.0)
                            {
                                Some((mul_idx, first_factor, second_factor, rhs))
                            } else {
                                None
                            };
                            if let Some((mul_idx, first_factor, second_factor, addend)) = matched
                                && !origin_index
                                    .has_other(block.instructions[i_idx].id, destination)
                                && !registers_redefined_between(
                                    &block.instructions,
                                    mul_idx,
                                    i_idx,
                                    &[first_factor, second_factor],
                                )
                                && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                            {
                                {
                                    let inst = &mut block.instructions[i_idx];
                                    rehomed_origins.push((destination, inst.id, 3));
                                    inst.kind = SelectedInstructionKind::PackedMulAddI16x8Reg;
                                    inst.constraint = key;
                                    inst.operands = make_operands(
                                        row,
                                        &[first_factor, second_factor, addend, destination],
                                    )
                                    .into();
                                    inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                    inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                    inst.clobbers = (row.clobbers.as_slice()).into();
                                }
                                transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                                changed = true;
                            }
                        }
                    }
                }
                SelectedInstructionKind::PackedSubI16x8Reg if is_aarch64 && op_len == 3 => {
                    if let (Some(key), Some(row)) = (mla16_key, mla16_row)
                        && row.operands[0].class == op_class
                    {
                        let (lhs, rhs, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if let Some(&(mul_idx, first_factor, second_factor)) = mul16_defs.get(rhs.0)
                            && !origin_index.has_other(block.instructions[i_idx].id, destination)
                            && !registers_redefined_between(
                                &block.instructions,
                                mul_idx,
                                i_idx,
                                &[first_factor, second_factor],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((destination, inst.id, 3));
                                inst.kind = SelectedInstructionKind::PackedMulSubI16x8Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(
                                    row,
                                    &[first_factor, second_factor, lhs, destination],
                                )
                                .into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                // `sub.4s(minuend, mul.4s(lhs, rhs))` -> `mls.4s`. Wrapping i32 lanes make the
                // fused form bit-exact. Only the subtrahend may be the product: `mls` computes
                // `minuend - lhs * rhs`, never `lhs * rhs - minuend`. Float `fmul` + `fsub`
                // never reach this arm because fusing them would skip an intermediate rounding.
                SelectedInstructionKind::PackedSubI32x4Reg if is_aarch64 && op_len == 3 => {
                    if let (Some(key), Some(row)) = (fma_key, fma_row)
                        && row.operands[0].class == op_class
                    {
                        let (minuend, subtrahend, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if let Some(&(mul_idx, first_factor, second_factor)) =
                            mul_defs.get(subtrahend.0)
                            && !origin_index.has_other(block.instructions[i_idx].id, destination)
                            && !registers_redefined_between(
                                &block.instructions,
                                mul_idx,
                                i_idx,
                                &[first_factor, second_factor],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((destination, inst.id, 3));
                                inst.kind = SelectedInstructionKind::PackedMulSubI32x4Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(
                                    row,
                                    &[first_factor, second_factor, minuend, destination],
                                )
                                .into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg if op_len == 3 => {
                    if let (Some(key), Some(row)) = (pack_key, pack_row)
                        && row.operands[0].class == op_class
                    {
                        let (left, right, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if left != right
                            && let (Some(&(l_idx, l_count, l_src)), Some(&(r_idx, r_count, r_src))) =
                                (srshr_defs.get(left.0), srshr_defs.get(right.0))
                            && l_count == r_count
                            && !registers_redefined_between(
                                &block.instructions,
                                l_idx,
                                i_idx,
                                &[l_src],
                            )
                            && !registers_redefined_between(
                                &block.instructions,
                                r_idx,
                                i_idx,
                                &[r_src],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                inst.kind =
                                    SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
                                        count: l_count,
                                    };
                                inst.constraint = key;
                                inst.operands =
                                    make_operands(row, &[l_src, r_src, destination]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                    if op_len == 3 =>
                {
                    if let (Some(key), Some(row)) = (narrow_pair_key, narrow_pair_row)
                        && row.operands[0].class == op_class
                    {
                        let (left, right, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if left != right
                            && let (Some(&(l_idx, l_count, l_src)), Some(&(r_idx, r_count, r_src))) =
                                (sshr16_defs.get(left.0), sshr16_defs.get(right.0))
                            && l_count == r_count
                            && !registers_redefined_between(
                                &block.instructions,
                                l_idx,
                                i_idx,
                                &[l_src],
                            )
                            && !registers_redefined_between(
                                &block.instructions,
                                r_idx,
                                i_idx,
                                &[r_src],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                inst.kind =
                                    SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                                        count: l_count,
                                    };
                                inst.constraint = key;
                                inst.operands =
                                    make_operands(row, &[l_src, r_src, destination]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg if op_len == 2 => {
                    if let Some(row) = narrow_u8x8_row
                        && row.operands[0].class == op_class
                    {
                        let (source, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                            )
                        };
                        if let Some(&(s_idx, count, raw_src)) = sshr16_defs.get(source.0)
                            && !registers_redefined_between(
                                &block.instructions,
                                s_idx,
                                i_idx,
                                &[raw_src],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[s_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                inst.kind =
                                    SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                                        count,
                                    };
                                inst.constraint = narrow_u8x8_key;
                                inst.operands = make_operands(row, &[raw_src, destination]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[s_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedConcatU8x8Reg if is_aarch64 && op_len == 3 => {
                    if let (Some(key), Some(row)) = (narrow_pair_key, narrow_pair_row)
                        && row.operands[0].class == op_class
                    {
                        let (left, right, destination) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if left != right
                            && let (Some(&(l_idx, l_count, l_src)), Some(&(r_idx, r_count, r_src))) =
                                (sqrshrun16_defs.get(left.0), sqrshrun16_defs.get(right.0))
                            && l_count == r_count
                            && !registers_redefined_between(
                                &block.instructions,
                                l_idx,
                                i_idx,
                                &[l_src],
                            )
                            && !registers_redefined_between(
                                &block.instructions,
                                r_idx,
                                i_idx,
                                &[r_src],
                            )
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                inst.kind =
                                    SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                                        count: l_count,
                                    };
                                inst.constraint = key;
                                inst.operands =
                                    make_operands(row, &[l_src, r_src, destination]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                            changed = true;
                        }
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

    if !rehomed_origins.is_empty() {
        let vregs = &mut std::sync::Arc::make_mut(&mut function.contracts).virtual_registers;
        for (destination, inst_id, new_operand) in rehomed_origins {
            let virtual_register_index = vregs
                .get(destination.0 as usize)
                .is_some_and(|register| register.id == destination)
                .then_some(destination.0 as usize)
                .or_else(|| vregs.iter().position(|register| register.id == destination));
            if let Some(register_index) = virtual_register_index
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut vregs[register_index].origin
                && *instruction == inst_id
            {
                *operand = new_operand;
            }
        }
    }

    changed
}

// Resolve the exact immutable object. An inlined operation is numbered
// in the callee, even when the caller has a literal with the same number.
fn published_literal(
    facts: &target_vocabulary::NativePublicationFacts,
    machine: semantic_vocabulary::MachineId,
    reference: selected_instructions::SelectedImageAddressReference,
) -> Option<&[u8]> {
    published_byte_literal(facts, machine, reference).map(|literal| literal.bytes.as_ref())
}

// The same lookup, keeping the retained alignment for access-legality checks.
pub(in crate::selected_rewrites::vector_promotion) fn published_byte_literal(
    facts: &target_vocabulary::NativePublicationFacts,
    machine: semantic_vocabulary::MachineId,
    reference: selected_instructions::SelectedImageAddressReference,
) -> Option<&target_vocabulary::NativeByteLiteral> {
    use selected_instructions::SelectedImageAddressReference as Image;
    let (owner, operation, place) = match reference {
        Image::ByteLiteral { operation, place } => (machine, operation, place),
        Image::InlinedByteLiteral {
            owner,
            operation,
            place,
        } => (owner, operation, place),
        Image::PrivateFunction { .. }
        | Image::NativeCodeLayout { .. }
        | Image::RetainedEntryStorageStart
        | Image::MachineDescriptor { .. } => return None,
    };
    let literal = facts.function(owner)?.byte_literal(operation)?;
    (literal.place == place).then_some(literal)
}

/// On x86-64, `PackedTblU8x16Reg` lowers to a 6-instruction index-sanitization
/// prefix (setting bit 7 on signed bytes 16..=127 so `vpshufb` zeroes them)
/// followed by `vpshufb`. Split/hoist that sanitization to the defining site
/// of each single-def index vector, and elide it altogether when the index
/// vector is already valid for PSHUFB, including values masked to four bits per byte.
pub(in crate::selected_rewrites::vector_promotion) fn split_x86_tbl_u8x16(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    vec128_class: RegisterClassId,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    (next_inst_id, next_vreg_id, folded_loads): (&mut u32, &mut u32, &mut InstSet),
) -> bool {
    let (Some(sanitize_key), Some(raw_key)) = (
        keys.packed_sanitize_tbl_indices_u8x16_reg,
        keys.packed_tbl_u8x16_raw_reg,
    ) else {
        return false;
    };
    let (Some(sanitize_row), Some(raw_row)) = (
        environment.constraint(sanitize_key),
        environment.constraint(raw_key),
    ) else {
        return false;
    };
    let clean_vec_row = |row: &RegisterInstructionConstraint, expected_len: usize| {
        row.operands.len() == expected_len
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row.operands.iter().all(|operand| {
                operand.fixed_view.is_none()
                    && operand.tied_to.is_none()
                    && operand.class == vec128_class
            })
    };
    if !clean_vec_row(sanitize_row, 2)
        || !sanitize_row.clobbers.is_empty()
        || !clean_vec_row(raw_row, 3)
    {
        return false;
    }
    let tbl_inst_rewritable = |inst: &SelectedInstruction| {
        inst.kind == SelectedInstructionKind::PackedTblU8x16Reg
            && inst.operands.len() == 3
            && inst.implicit_uses.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.operands.iter().all(|operand| {
                operand.fixed_view.is_none()
                    && operand.tied_to.is_none()
                    && operand.class == vec128_class
            })
    };

    let mut tbl_indices: Vec<VirtualRegisterId> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if tbl_inst_rewritable(inst) {
                let index_register = inst.operands[1].virtual_register;
                if !tbl_indices.contains(&index_register) {
                    tbl_indices.push(index_register);
                }
            }
        }
    }
    if tbl_indices.is_empty() {
        return false;
    }
    let mut obligation_read_insts = StampSet::new();
    for access in &function.memory_accesses {
        if super::licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
    }

    let mut const_gpr: StampMap<u64> = StampMap::new();
    let mut literals: StampMap<&[u8]> = StampMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::ImageAddress { reference } = inst.kind
                && let [destination] = inst.operands.as_slice()
                && !is_multi_def(destination.virtual_register)
                && let Some(facts) = publication
                && let Some(reference) = function.payloads.image(reference)
                && let Some(bytes) = published_literal(facts, function.machine, reference)
            {
                literals.insert(destination.virtual_register.0, bytes);
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
            {
                let destination = inst.operands[0].virtual_register;
                if !is_multi_def(destination) {
                    let bits = match value.into_integer_value() {
                        IntegerValue::Unsigned(unsigned_value) => unsigned_value as u64,
                        IntegerValue::Signed(signed_value) => signed_value as u64,
                    };
                    const_gpr.insert(destination.0, bits);
                }
            }
        }
    }

    let bytes_already_valid = |word: u64| {
        word.to_le_bytes()
            .iter()
            .all(|&byte| !(16..128).contains(&byte))
    };

    #[derive(Clone, Copy)]
    enum DefSite {
        AfterInst { block_idx: usize, inst_pos: usize },
        BlockStart { block_idx: usize },
    }

    let mut block_index_by_id: StampMap<usize> = StampMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        block_index_by_id.insert(block.id.0, block_index);
    }
    let entry_idx = block_index_by_id
        .get(function.entry_block.0)
        .copied()
        .unwrap_or(0);

    let mut already_sanitized: StampSet = StampSet::new();
    // A constant byte >= 128 is a valid zero selector, but AND could clear
    // its high bit and leave an invalid index. Only a low-nibble bound
    // survives AND with an arbitrary operand.
    let mut low_nibbles = StampSet::new();
    let mut widening_masks = StampMap::new();
    let high_bits = 0xf0f0_f0f0_f0f0_f0f0u64;
    let mut def_sites: StampMap<DefSite> = StampMap::new();
    for vreg in &function.virtual_registers {
        if is_multi_def(vreg.id) {
            continue;
        }
        match vreg.origin {
            VirtualRegisterOrigin::EntryParameter { .. } => {
                def_sites.insert(
                    vreg.id.0,
                    DefSite::BlockStart {
                        block_idx: entry_idx,
                    },
                );
            }
            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                if let Some(&b_idx) = block_index_by_id.get(block.0) {
                    def_sites.insert(vreg.id.0, DefSite::BlockStart { block_idx: b_idx });
                }
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
    let mut any_seeded = false;
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_pos, inst) in block.instructions.iter().enumerate() {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && !is_multi_def(operand.virtual_register)
                {
                    def_sites.get_or_insert_with(operand.virtual_register.0, || {
                        DefSite::AfterInst {
                            block_idx: b_idx,
                            inst_pos: i_pos,
                        }
                    });
                }
            }
            // Only definitions with known selector bytes can seed these sets.
            match inst.kind {
                SelectedInstructionKind::PackedLoad128 { byte_offset } => {
                    if let [address, destination] = inst.operands.as_slice()
                        && !is_multi_def(destination.virtual_register)
                        && let Some(data) = literals.get(address.virtual_register.0)
                        && let Some(bytes) = data
                            .get(byte_offset as usize..)
                            .and_then(|tail| tail.first_chunk::<16>())
                        && bytes.iter().all(|byte| !(16..128).contains(byte))
                    {
                        already_sanitized.insert(destination.virtual_register.0);
                        // A low-half byte in each even position and a zero
                        // in each odd position extend eight bytes to words.
                        if !inst.provenance.has_any_obligations()
                            && !obligation_read_insts.contains(inst.id.0)
                            && bytes
                                .as_chunks::<2>()
                                .0
                                .iter()
                                .enumerate()
                                .all(|(lane, pair)| usize::from(pair[0]) == lane && pair[1] >= 128)
                        {
                            widening_masks.insert(destination.virtual_register.0, inst.id);
                        }
                        if bytes.iter().all(|&byte| byte < 16) {
                            low_nibbles.insert(destination.virtual_register.0);
                        }
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedMaterializeZero if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if !is_multi_def(destination) {
                        already_sanitized.insert(destination.0);
                        low_nibbles.insert(destination.0);
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedFromGpr64ZeroExtend if inst.operands.len() == 2 => {
                    let low_part = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !is_multi_def(destination)
                        && let Some(&c_lo) = const_gpr.get(low_part.0)
                        && bytes_already_valid(c_lo)
                    {
                        already_sanitized.insert(destination.0);
                        if c_lo & high_bits == 0 {
                            low_nibbles.insert(destination.0);
                        }
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedFromGpr64Pair if inst.operands.len() == 3 => {
                    let low_part = inst.operands[0].virtual_register;
                    let high_part = inst.operands[1].virtual_register;
                    let destination = inst.operands[2].virtual_register;
                    if !is_multi_def(destination)
                        && let (Some(&c_lo), Some(&c_hi)) =
                            (const_gpr.get(low_part.0), const_gpr.get(high_part.0))
                        && bytes_already_valid(c_lo)
                        && bytes_already_valid(c_hi)
                    {
                        already_sanitized.insert(destination.0);
                        if (c_lo | c_hi) & high_bits == 0 {
                            low_nibbles.insert(destination.0);
                        }
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedLoadI16x4ZeroExtend
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedStore128Streaming { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedStore64 { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedStore32 { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
                | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
                | SelectedInstructionKind::PackedStore32Indexed
                | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
                | SelectedInstructionKind::PackedLoad128Indexed { .. }
                | SelectedInstructionKind::PackedStore128Indexed { .. }
                | SelectedInstructionKind::PackedLoad256Indexed { .. }
                | SelectedInstructionKind::PackedStore256Indexed { .. }
                | SelectedInstructionKind::PackedStore64Indexed { .. }
                | SelectedInstructionKind::PackedLoad128Pair { .. }
                | SelectedInstructionKind::PackedStore128Pair { .. }
                | SelectedInstructionKind::PackedLoadInteger512 { .. }
                | SelectedInstructionKind::PackedStoreInteger512 { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedLoad256Frame { .. }
                | SelectedInstructionKind::PackedLoad512Frame { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
                | SelectedInstructionKind::PackedStore256Frame { .. }
                | SelectedInstructionKind::PackedStore512Frame { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. }
                | SelectedInstructionKind::PackedLoad128FramePair { .. }
                | SelectedInstructionKind::PackedStore128FramePair { .. }
                | SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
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
    if any_seeded {
        loop {
            let mut propagated = false;
            for block in &function.blocks {
                for inst in &block.instructions {
                    if inst.kind == SelectedInstructionKind::PackedCopy128Reg
                        && inst.operands.len() == 2
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if !is_multi_def(destination) {
                            if low_nibbles.contains(source.0) {
                                propagated |= low_nibbles.insert(destination.0);
                            }
                            if already_sanitized.contains(source.0) {
                                propagated |= already_sanitized.insert(destination.0);
                            }
                        }
                    } else if inst.kind == SelectedInstructionKind::PackedBitAndU8x16Reg
                        && let [left, right, destination] = inst.operands.as_slice()
                        && !is_multi_def(destination.virtual_register)
                        && (low_nibbles.contains(left.virtual_register.0)
                            || low_nibbles.contains(right.virtual_register.0))
                    {
                        propagated |= low_nibbles.insert(destination.virtual_register.0);
                        propagated |= already_sanitized.insert(destination.virtual_register.0);
                    }
                }
            }
            if !propagated {
                break;
            }
        }
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut sanitized_map: StampMap<VirtualRegisterId> = StampMap::new();
    let mut has_sanitized = false;
    let mut insertions: Vec<(usize, usize, SelectedInstruction)> = Vec::new();
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();

    for tbl_index in tbl_indices {
        if already_sanitized.contains(tbl_index.0) {
            sanitized_map.insert(tbl_index.0, tbl_index);
            has_sanitized = true;
            continue;
        }
        if is_multi_def(tbl_index) {
            continue;
        }
        let Some(&site) = def_sites.get(tbl_index.0) else {
            continue;
        };
        let (b_idx, inst_position) = match site {
            DefSite::AfterInst {
                block_idx,
                inst_pos,
            } => (block_idx, inst_pos + 1),
            DefSite::BlockStart { block_idx } => (block_idx, 0),
        };
        if has_settlements && settled_blocks.contains(function.blocks[b_idx].id.0) {
            continue;
        }
        let san_id = SelectedInstructionId(*next_inst_id);
        *next_inst_id += 1;
        let san_vreg = VirtualRegisterId(*next_vreg_id);
        *next_vreg_id += 1;
        added_vregs.push(VirtualRegister {
            id: san_vreg,
            scalar_type: packed_vector_scalar_type(),
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: san_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let san_inst = SelectedInstruction {
            id: san_id,
            kind: SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg,
            constraint: sanitize_key,
            operands: make_operands(sanitize_row, &[tbl_index, san_vreg]).into(),
            implicit_uses: (sanitize_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sanitize_row.implicit_defs.as_slice()).into(),
            clobbers: (sanitize_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        insertions.push((b_idx, inst_position, san_inst));
        sanitized_map.insert(tbl_index.0, san_vreg);
        has_sanitized = true;
    }

    if !has_sanitized {
        return false;
    }

    let mut changed = false;
    for block in &mut function.blocks {
        for inst in &mut block.instructions {
            if tbl_inst_rewritable(inst)
                && let Some(&mapped_idx) = sanitized_map.get(inst.operands[1].virtual_register.0)
            {
                let table = inst.operands[0].virtual_register;
                let destination = inst.operands[2].virtual_register;
                if let Some(&load) = widening_masks.get(mapped_idx.0)
                    && let Some(key) = keys.packed_widen_u8x8_to_i16x8_reg
                    && let Some(row) = environment.constraint(key)
                    && clean_vec_row(row, 2)
                    && row.clobbers.iter().all(|unit| inst.clobbers.contains(unit))
                {
                    // The full literal window was proved readable above.
                    // Let DCE check remaining uses and transfer provenance.
                    folded_loads.insert(load);
                    inst.kind = SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg;
                    inst.constraint = key;
                    inst.operands = make_operands(row, &[table, destination]).into();
                    inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                    inst.clobbers = (row.clobbers.as_slice()).into();
                    changed = true;
                    continue;
                }
                if raw_row
                    .clobbers
                    .iter()
                    .all(|unit| inst.clobbers.contains(unit))
                {
                    inst.kind = SelectedInstructionKind::PackedTblU8x16RawReg;
                    inst.constraint = raw_key;
                    inst.operands =
                        make_operands(raw_row, &[table, mapped_idx, destination]).into();
                    inst.implicit_uses = (raw_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (raw_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (raw_row.clobbers.as_slice()).into();
                    changed = true;
                }
            }
        }
    }
    if !insertions.is_empty() {
        insertions.reverse();
        if insertions.len() > 1
            && !insertions.is_sorted_by_key(|&(b_idx, inst_position, _)| (b_idx, inst_position))
        {
            insertions.sort_by_key(|&(b_idx, inst_position, _)| (b_idx, inst_position));
        }
        let mut cursor = insertions.into_iter().peekable();
        while let Some(&(block_index, _, _)) = cursor.peek() {
            let existing = &mut function.blocks[block_index].instructions;
            let first = cursor.next().expect("peeked above");
            if cursor
                .peek()
                .is_none_or(|&(next_block, _, _)| next_block != block_index)
            {
                existing.insert(first.1, first.2);
                continue;
            }
            let mut block_ins = vec![(first.1, first.2)];
            while let Some(&(_, inst_position, _)) = cursor
                .peek()
                .filter(|&&(next_block, _, _)| next_block == block_index)
            {
                let (_, _, san_inst) = cursor.next().expect("peeked above");
                block_ins.push((inst_position, san_inst));
            }
            let old_insts = std::mem::take(existing);
            let mut merged = Vec::with_capacity(old_insts.len() + block_ins.len());
            let mut ins_iter = block_ins.into_iter().peekable();
            for (inst_pos, old_inst) in old_insts.into_iter().enumerate() {
                while ins_iter
                    .peek()
                    .is_some_and(|&(inst_position, _)| inst_position == inst_pos)
                {
                    if let Some((_, san_inst)) = ins_iter.next() {
                        merged.push(san_inst);
                    }
                }
                merged.push(old_inst);
            }
            for (_, san_inst) in ins_iter {
                merged.push(san_inst);
            }
            *existing = merged;
        }
    }
    function.virtual_registers.extend(added_vregs);
    changed
}

fn literal_has_no_i16_min(kind: SelectedInstructionKind, bytes: &[u8], base: usize) -> bool {
    // Broadcasts read fewer bytes than the vector they define.
    let Some((false, offset, width)) = kind.pointer_access() else {
        return false;
    };
    let Some(slice) = base
        .checked_add(offset as usize)
        .and_then(|start| bytes.get(start..))
        .and_then(|tail| tail.get(..width))
    else {
        return false;
    };
    slice
        .as_chunks::<2>()
        .0
        .iter()
        .all(|&lane| i16::from_le_bytes(lane) != i16::MIN)
}

#[test]
fn literal_proof_covers_the_entire_vector() {
    let mut bytes = [0; 66];
    let ymm = SelectedInstructionKind::PackedLoad256 { byte_offset: 1 };
    let zmm = SelectedInstructionKind::PackedLoad512 { byte_offset: 1 };
    assert!(literal_has_no_i16_min(zmm, &bytes, 1));
    assert!(!literal_has_no_i16_min(zmm, &bytes[..65], 1));
    bytes[64..].copy_from_slice(&i16::MIN.to_le_bytes());
    assert!(literal_has_no_i16_min(ymm, &bytes, 1));
    assert!(!literal_has_no_i16_min(zmm, &bytes, 1));
}

/// On x86-64, `PackedMulHighRoundScaleI16x{8,16}Reg` emits a 5-instruction
/// sequence (`vpmulhrsw` + 4-insn `-32768 * -32768 -> +32767` saturation fixup)
/// that clobbers `xmm0..3` / `ymm0..3`. Because `(-32768, -32768)` is the ONLY
/// input pair where `vpmulhrsw` differs from saturating Q15 `sqrdmulh`, elide
/// the 4-instruction fixup and clobbers whenever either operand is proven to
/// contain no `i16::MIN` (`-32768`) lane.
pub(in crate::selected_rewrites::vector_promotion) fn elide_x86_mul_high_round_scale_clamp(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return false;
    }
    let has_target = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
                    | SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
            )
        })
    });
    if !has_target {
        return false;
    }
    let raw_128 = keys
        .for_semantic(
            selected_instructions::MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg,
        )
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let raw_256 = keys
        .for_semantic(
            selected_instructions::MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg,
        )
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    if raw_128.is_none() && raw_256.is_none() {
        return false;
    }

    let mut const_gpr: StampMap<u64> = StampMap::new();
    let mut literal_ptrs: StampMap<(&[u8], usize)> = StampMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::ImageAddress { reference } if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if !is_multi_def(destination)
                        && let Some(facts) = publication
                        && let Some(reference) = function.payloads.image(reference)
                        && let Some(bytes) = published_literal(facts, function.machine, reference)
                    {
                        literal_ptrs.insert(destination.0, (bytes, 0));
                    }
                }
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if !is_multi_def(destination) {
                        let bits = match value.into_integer_value() {
                            semantic_vocabulary::IntegerValue::Signed(signed_value) => {
                                signed_value as u64
                            }
                            semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => {
                                unsigned_value as u64
                            }
                        };
                        const_gpr.insert(destination.0, bits);
                    }
                }
                SelectedInstructionKind::WrappingAddI64Immediate { offset }
                    if inst.operands.len() == 2 =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !is_multi_def(destination)
                        && let Some(&(bytes, base_offset)) = literal_ptrs.get(source.0)
                        && let Ok(delta) = usize::try_from(offset)
                        && let Some(new_offset) = base_offset.checked_add(delta)
                        && new_offset <= bytes.len()
                    {
                        literal_ptrs.insert(destination.0, (bytes, new_offset));
                    }
                }
                SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                    if inst.operands.len() == 2 =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    let delta = match immediate.into_integer_value() {
                        semantic_vocabulary::IntegerValue::Signed(value) => {
                            usize::try_from(value).ok()
                        }
                        semantic_vocabulary::IntegerValue::Unsigned(value) => {
                            usize::try_from(value).ok()
                        }
                    };
                    if !is_multi_def(destination)
                        && let Some(&(bytes, base_offset)) = literal_ptrs.get(source.0)
                        && let Some(delta) = delta
                        && let Some(new_offset) = base_offset.checked_add(delta)
                        && new_offset <= bytes.len()
                    {
                        literal_ptrs.insert(destination.0, (bytes, new_offset));
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !is_multi_def(destination) {
                        if let Some(&bits) = const_gpr.get(source.0) {
                            const_gpr.insert(destination.0, bits);
                        }
                        if let Some(&lit) = literal_ptrs.get(source.0) {
                            literal_ptrs.insert(destination.0, lit);
                        }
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

    let mut no_i16_min_vregs = StampSet::new();
    let mut progress = true;
    while progress {
        progress = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                let maybe_safe_dst = match inst.kind {
                    SelectedInstructionKind::PackedMaterializeZero
                    | SelectedInstructionKind::PackedMaterializeZero256
                        if inst.operands.len() == 1 =>
                    {
                        Some(inst.operands[0].virtual_register)
                    }
                    SelectedInstructionKind::PackedBroadcastGpr { lane_bytes, .. }
                    | SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes }
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let safe = match lane_bytes {
                            // Repeated byte `0xbb` forms `0xbbbb`, never `0x8000`.
                            1 => true,
                            2 => const_gpr
                                .get(source.0)
                                .is_some_and(|&bits| (bits as u16) != 0x8000),
                            _ => false,
                        };
                        safe.then_some(destination)
                    }
                    kind @ (selected_instructions::selected_instruction_family!(packed_memory)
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
                    | selected_instructions::selected_instruction_family!(memory)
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
                    )) if inst.operands.len() == 2
                        && kind.vector_metadata().is_some_and(|metadata| {
                            metadata.memory_role == selected_instructions::VectorMemoryRole::Load
                        }) =>
                    {
                        let pointer = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        let safe = literal_ptrs.get(pointer.0).is_some_and(|&(bytes, base)| {
                            literal_has_no_i16_min(kind, bytes, base)
                        });
                        safe.then_some(destination)
                    }
                    SelectedInstructionKind::PackedCopy128Reg
                    | SelectedInstructionKind::PackedCopy256Reg
                    | SelectedInstructionKind::PackedCopy512Reg
                    | SelectedInstructionKind::PackedExtract256Of512Reg { .. }
                    | SelectedInstructionKind::PackedExtractLow128Of256Reg
                    | SelectedInstructionKind::PackedExtractHigh128Of256Reg
                        if inst.operands.len() == 2 =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        no_i16_min_vregs.contains(source.0).then_some(destination)
                    }
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg
                        if inst.operands.len() == 3 =>
                    {
                        let low = inst.operands[0].virtual_register;
                        let high = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        (no_i16_min_vregs.contains(low.0) && no_i16_min_vregs.contains(high.0))
                            .then_some(destination)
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
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        None
                    }
                };
                if let Some(destination) = maybe_safe_dst
                    && !is_multi_def(destination)
                    && !no_i16_min_vregs.contains(destination.0)
                {
                    no_i16_min_vregs.insert(destination.0);
                    progress = true;
                }
            }
        }
    }

    let mut changed = false;
    for block in &mut function.blocks {
        for inst in &mut block.instructions {
            let replacement = match inst.kind {
                SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
                    if inst.operands.len() == 3 =>
                {
                    let left_register = inst.operands[0].virtual_register;
                    let right_register = inst.operands[1].virtual_register;
                    if no_i16_min_vregs.contains(left_register.0)
                        || no_i16_min_vregs.contains(right_register.0)
                    {
                        raw_128.map(|(key, row)| {
                            (
                                SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg,
                                key,
                                row,
                            )
                        })
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
                    if inst.operands.len() == 3 =>
                {
                    let left_register = inst.operands[0].virtual_register;
                    let right_register = inst.operands[1].virtual_register;
                    if no_i16_min_vregs.contains(left_register.0)
                        || no_i16_min_vregs.contains(right_register.0)
                    {
                        raw_256.map(|(key, row)| {
                            (
                                SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg,
                                key,
                                row,
                            )
                        })
                    } else {
                        None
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => None,
            };
            if let Some((new_kind, new_key, new_row)) = replacement
                && new_row.operands.len() == 3
                && new_row.implicit_uses.is_empty()
                && new_row.implicit_defs.is_empty()
            {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                inst.kind = new_kind;
                inst.constraint = new_key;
                inst.operands =
                    make_operands(new_row, &[left_register, right_register, destination]).into();
                inst.implicit_uses = (new_row.implicit_uses.as_slice()).into();
                inst.implicit_defs = (new_row.implicit_defs.as_slice()).into();
                inst.clobbers = (new_row.clobbers.as_slice()).into();
                changed = true;
            }
        }
    }
    changed
}

/// Pair adjacent AArch64 16-byte stack-frame SIMD loads and stores sharing a
/// frame slot at consecutive 16-byte offsets (`off` and `off + 16`) into
/// single 32-byte `ldp q` / `stp q` instructions.
pub(in crate::selected_rewrites::vector_promotion) fn pair_aarch64_packed_128_frame_transfers(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Vec<(SelectedInstructionId, (bool, SelectedInstructionId))> {
    let mut mem_remap_entries = Vec::new();
    if environment.physical().model().architecture != target::Architecture::Aarch64 {
        return mem_remap_entries;
    }
    let load_frame_pair_key = keys.packed_load_128_frame_pair;
    let store_frame_pair_key = keys.packed_store_128_frame_pair;
    let valid_pair_row = |row: &RegisterInstructionConstraint| {
        row.operands.len() == 3 && row.implicit_defs.is_empty() && row.clobbers.is_empty()
    };
    let load_frame_pair_row = load_frame_pair_key
        .and_then(|key| environment.constraint(key))
        .filter(|row| valid_pair_row(row));
    let store_frame_pair_row = store_frame_pair_key
        .and_then(|key| environment.constraint(key))
        .filter(|row| valid_pair_row(row));
    if load_frame_pair_row.is_none() && store_frame_pair_row.is_none() {
        return mem_remap_entries;
    }

    const MAX_PAIR_WINDOW: usize = 12;

    let inst_is_pairable = |inst: &SelectedInstruction| -> bool {
        inst.operands.len() == 2
            && inst.provenance.edges_slice().is_empty()
            && inst.provenance.work_settles_only_claimed_sites()
            && inst.implicit_defs.is_empty()
            && inst.clobbers.is_empty()
            && inst
                .operands
                .iter()
                .all(|operand| operand.fixed_view.is_none() && operand.tied_to.is_none())
    };
    let use_counts = collect_vreg_use_counts(function);
    let mut def_counts: StampMap<u32> = StampMap::new();
    for block in &function.blocks {
        for inst in block_instructions(block) {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
                }
            }
        }
    }
    let mut spill_address_refs: StampSet = StampSet::new();
    let mut scratch_origin_instruction: StampMap<SelectedInstructionId> = StampMap::new();
    for reg in &function.virtual_registers {
        match reg.origin {
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                spill_address_refs.insert(register.0);
            }
            VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
                scratch_origin_instruction.insert(reg.id.0, instruction);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
    let can_drop_scratch =
        |scratch: VirtualRegisterId, removed_id: SelectedInstructionId| -> bool {
            !use_counts.contains_key(scratch.0)
                && !spill_address_refs.contains(scratch.0)
                && (def_counts.get(scratch.0).copied() == Some(1)
                    || scratch_origin_instruction.get(scratch.0).copied() != Some(removed_id))
        };

    let touches_vreg = |inst: &SelectedInstruction, vreg: VirtualRegisterId| -> bool {
        inst.operands
            .iter()
            .any(|operand| operand.virtual_register == vreg)
    };
    let defines_vreg = |inst: &SelectedInstruction, vreg: VirtualRegisterId| -> bool {
        inst.operands.iter().any(|operand| {
            operand.virtual_register == vreg
                && matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                )
        })
    };
    let merge_provenance = |destination: &mut SelectedInstructionProvenance,
                            source: SelectedInstructionProvenance| {
        for value in source.values_slice() {
            if !destination.values_slice().contains(value) {
                destination.extend_values([*value]);
            }
        }
        merge_provenance_into(destination, source);
    };
    let has_ordered_evidence = |inst: &SelectedInstruction| -> bool {
        inst.provenance.has_any_obligations() || !inst.provenance.work_slice().is_empty()
    };

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut any_changed = false;
    let mut vreg_rebinds: Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )> = Vec::new();
    let mut dropped_scratch_vregs: Vec<(VirtualRegisterId, SelectedInstructionId)> = Vec::new();
    for block in &mut function.blocks {
        let len = block.instructions.len();
        if len < 2 || (has_settlements && settled_blocks.contains(block.id.0)) {
            continue;
        }
        let mut consumed = vec![false; len];
        let mut removed = vec![false; len];
        let mut block_changed = false;

        for first_index in 0..len {
            if consumed[first_index]
                || removed[first_index]
                || !inst_is_pairable(&block.instructions[first_index])
            {
                continue;
            }
            // Read-only peephole recognizer for adjacent PackedLoad128Frame/PackedStore128Frame pairs.
            match block.instructions[first_index].kind {
                SelectedInstructionKind::PackedLoad128Frame {
                    slot: slot0,
                    byte_offset: o0,
                } if !matches!(slot0.expand(), FrameStorageSlotId::ActivationBase) => {
                    let (Some(key), Some(row)) = (load_frame_pair_key, load_frame_pair_row) else {
                        continue;
                    };
                    if block.instructions[first_index].operands[0].class != row.operands[0].class
                        || block.instructions[first_index].operands[1].class
                            != row.operands[2].class
                    {
                        continue;
                    }
                    let dst0 = block.instructions[first_index].operands[0].virtual_register;
                    let scratch0 = block.instructions[first_index].operands[1].virtual_register;
                    let limit = (first_index + 1 + MAX_PAIR_WINDOW).min(len);
                    for second_index in (first_index + 1)..limit {
                        if consumed[second_index] || removed[second_index] {
                            continue;
                        }
                        if let SelectedInstructionKind::PackedLoad128Frame {
                            slot: slot1,
                            byte_offset: o1,
                        } = block.instructions[second_index].kind
                            && inst_is_pairable(&block.instructions[second_index])
                            && slot1 == slot0
                            && block.instructions[second_index].operands[0].class
                                == row.operands[1].class
                            && block.instructions[second_index].operands[1].class
                                == row.operands[2].class
                        {
                            let dst1 =
                                block.instructions[second_index].operands[0].virtual_register;
                            let scratch1 =
                                block.instructions[second_index].operands[1].virtual_register;
                            let pair = if o0.checked_add(16) == Some(o1) {
                                Some((o0, dst0, dst1))
                            } else if o1.checked_add(16) == Some(o0) {
                                Some((o1, dst1, dst0))
                            } else {
                                None
                            };
                            let move_has_evidence =
                                has_ordered_evidence(&block.instructions[second_index]);
                            if let Some((low, t0, t1)) = pair
                                && dst0 != dst1
                                && dst1 != scratch0
                                && scratch1 != scratch0
                                && scratch1 != dst0
                                && scratch1 != dst1
                                && can_drop_scratch(scratch1, block.instructions[second_index].id)
                                && (first_index + 1..second_index).all(|between_index| {
                                    if removed[between_index] {
                                        return true;
                                    }
                                    let mid = &block.instructions[between_index];
                                    let eff = mid.kind.effect();
                                    matches!(
                                        eff.memory,
                                        selected_instructions::MemoryEffect::None
                                            | selected_instructions::MemoryEffect::Read
                                    ) && !eff.may_trap
                                        && !mid.kind.is_call_or_barrier()
                                        && (!move_has_evidence || !has_ordered_evidence(mid))
                                        && !touches_vreg(mid, dst1)
                                })
                            {
                                let kept_id = block.instructions[first_index].id;
                                let removed_id = block.instructions[second_index].id;
                                let removed_prov = std::mem::take(
                                    &mut block.instructions[second_index].provenance,
                                );
                                let inst_i = &mut block.instructions[first_index];
                                inst_i.kind = SelectedInstructionKind::PackedLoad128FramePair {
                                    slot: slot0,
                                    byte_offset: low,
                                };
                                inst_i.constraint = key;
                                inst_i.operands = make_operands(row, &[t0, t1, scratch0]).into();
                                inst_i.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst_i.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst_i.clobbers = (row.clobbers.as_slice()).into();
                                merge_provenance(&mut inst_i.provenance, removed_prov);
                                mem_remap_entries.push((removed_id, (true, kept_id)));
                                vreg_rebinds.push((t0, removed_id, kept_id, 0));
                                vreg_rebinds.push((t1, removed_id, kept_id, 1));
                                vreg_rebinds.push((scratch0, removed_id, kept_id, 2));
                                if def_counts.get(scratch1.0).copied() == Some(1) {
                                    dropped_scratch_vregs.push((scratch1, removed_id));
                                }
                                consumed[first_index] = true;
                                consumed[second_index] = true;
                                removed[second_index] = true;
                                block_changed = true;
                                break;
                            }
                        }
                        let eff = block.instructions[second_index].kind.effect();
                        if !matches!(
                            eff.memory,
                            selected_instructions::MemoryEffect::None
                                | selected_instructions::MemoryEffect::Read
                        ) || eff.may_trap
                        {
                            break;
                        }
                    }
                }
                SelectedInstructionKind::PackedStore128Frame {
                    slot: slot0,
                    byte_offset: o0,
                } if !matches!(
                    slot0.expand(),
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. }
                ) =>
                {
                    let (Some(key), Some(row)) = (store_frame_pair_key, store_frame_pair_row)
                    else {
                        continue;
                    };
                    if block.instructions[first_index].operands[0].class != row.operands[0].class
                        || block.instructions[first_index].operands[1].class
                            != row.operands[2].class
                    {
                        continue;
                    }
                    let src0 = block.instructions[first_index].operands[0].virtual_register;
                    let scratch0 = block.instructions[first_index].operands[1].virtual_register;
                    if !can_drop_scratch(scratch0, block.instructions[first_index].id) {
                        continue;
                    }
                    let move_has_evidence = has_ordered_evidence(&block.instructions[first_index]);
                    let limit = (first_index + 1 + MAX_PAIR_WINDOW).min(len);
                    for second_index in (first_index + 1)..limit {
                        if consumed[second_index] || removed[second_index] {
                            continue;
                        }
                        if let SelectedInstructionKind::PackedStore128Frame {
                            slot: slot1,
                            byte_offset: o1,
                        } = block.instructions[second_index].kind
                            && inst_is_pairable(&block.instructions[second_index])
                            && slot1 == slot0
                            && block.instructions[second_index].operands[0].class
                                == row.operands[1].class
                            && block.instructions[second_index].operands[1].class
                                == row.operands[2].class
                        {
                            let src1 =
                                block.instructions[second_index].operands[0].virtual_register;
                            let scratch1 =
                                block.instructions[second_index].operands[1].virtual_register;
                            let pair = if o0.checked_add(16) == Some(o1) {
                                Some((o0, src0, src1))
                            } else if o1.checked_add(16) == Some(o0) {
                                Some((o1, src1, src0))
                            } else {
                                None
                            };
                            if let Some((low, s0, s1)) = pair
                                && src0 != scratch1
                                && scratch0 != src1
                                && scratch0 != scratch1
                                && (first_index + 1..second_index).all(|between_index| {
                                    if removed[between_index] {
                                        return true;
                                    }
                                    let mid = &block.instructions[between_index];
                                    let eff = mid.kind.effect();
                                    eff.memory == selected_instructions::MemoryEffect::None
                                        && !eff.may_trap
                                        && !mid.kind.is_call_or_barrier()
                                        && (!move_has_evidence || !has_ordered_evidence(mid))
                                        && !defines_vreg(mid, src0)
                                })
                            {
                                let kept_id = block.instructions[second_index].id;
                                let removed_id = block.instructions[first_index].id;
                                let removed_prov =
                                    std::mem::take(&mut block.instructions[first_index].provenance);
                                let inst_j = &mut block.instructions[second_index];
                                inst_j.kind = SelectedInstructionKind::PackedStore128FramePair {
                                    slot: slot0,
                                    byte_offset: low,
                                };
                                inst_j.constraint = key;
                                inst_j.operands = make_operands(row, &[s0, s1, scratch1]).into();
                                inst_j.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst_j.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst_j.clobbers = (row.clobbers.as_slice()).into();
                                merge_provenance(&mut inst_j.provenance, removed_prov);
                                mem_remap_entries.push((removed_id, (false, kept_id)));
                                vreg_rebinds.push((scratch1, removed_id, kept_id, 2));
                                if def_counts.get(scratch0.0).copied() == Some(1) {
                                    dropped_scratch_vregs.push((scratch0, removed_id));
                                }
                                consumed[first_index] = true;
                                consumed[second_index] = true;
                                removed[first_index] = true;
                                block_changed = true;
                                break;
                            }
                        }
                        let eff = block.instructions[second_index].kind.effect();
                        if eff.memory != selected_instructions::MemoryEffect::None
                            || eff.may_trap
                            || defines_vreg(&block.instructions[second_index], src0)
                        {
                            break;
                        }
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

        if block_changed {
            let mut instruction_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !removed[instruction_index];
                instruction_index += 1;
                keep
            });
            any_changed = true;
        }
    }
    if !vreg_rebinds.is_empty() || !mem_remap_entries.is_empty() {
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        if !dropped_scratch_vregs.is_empty() {
            contracts.virtual_registers.retain(|reg| {
                !dropped_scratch_vregs.iter().any(|&(vreg_id, removed_id)| {
                    reg.id == vreg_id
                        && matches!(
                            reg.origin,
                            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                                if instruction == removed_id
                        )
                })
            });
        }
        for (vreg_id, removed_id, kept_id, new_operand) in vreg_rebinds {
            if let Some(reg) = contracts
                .virtual_registers
                .iter_mut()
                .find(|register| register.id == vreg_id)
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut reg.origin
                && (*instruction == removed_id || *instruction == kept_id)
            {
                *instruction = kept_id;
                *operand = new_operand;
            }
        }
        let origin_remaps: Vec<(SelectedInstructionId, SelectedInstructionId)> = mem_remap_entries
            .iter()
            .map(|&(removed_id, (_, kept_id))| (removed_id, kept_id))
            .collect();
        selected_instructions::compaction::rebind_origin_instructions(
            &mut contracts.virtual_registers,
            &origin_remaps,
        );
    }
    let _ = any_changed;
    mem_remap_entries
}
