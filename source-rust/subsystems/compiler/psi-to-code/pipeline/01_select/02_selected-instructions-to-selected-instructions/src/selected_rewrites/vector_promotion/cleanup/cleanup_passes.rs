// Specialized post-promotion peephole and CFG cleanup passes (packed register fusion, compare-zero branch fusion, x86 TBL splitting, split store-to-load forwarding, constant-branch folding, redundant extension elimination, and AArch64 128-bit frame-transfer pairing) re-exported through `cleanup.rs`.

use super::cleanup::*;
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

/// Post-promotion packed register fusions.
///
/// AArch64 matches the arithmetic and narrowing forms below. x86-64
/// rounds and narrows i32 pairs with shifts of 18 through 31. That
/// range permits packing before the rounding addition.
///
/// The AArch64 forms include:
/// - `PackedMulI32x4Reg(a, b) + PackedAddU32x4Reg(c, prod)` -> `PackedMulAddI32x4Reg(a, b, c)` (`mla.4s`)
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
pub(super) fn fuse_packed_reg_ops(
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
            && row
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber)
            && row.operands[..expected_operands - 1]
                .iter()
                .all(|o| o.access == RegisterOperandAccess::Use)
            && row.operands[expected_operands - 1].access == RegisterOperandAccess::Def
            && row
                .operands
                .first()
                .is_some_and(|first| row.operands.iter().all(|o| o.class == first.class))
    };
    let inst_is_unconstrained = |inst: &SelectedInstruction| {
        inst.operands.len() >= 2
            && inst.implicit_uses.is_empty()
            && inst.implicit_defs.is_empty()
            && inst
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber)
            && inst.operands[..inst.operands.len() - 1]
                .iter()
                .all(|o| o.access == RegisterOperandAccess::Use)
            && inst.operands[inst.operands.len() - 1].access == RegisterOperandAccess::Def
            && inst
                .operands
                .first()
                .is_some_and(|first| inst.operands.iter().all(|o| o.class == first.class))
    };
    let neon_constraint = |key: Option<RegisterConstraintKey>, expected_operands: usize| {
        key.filter(|_| is_aarch64)
            .and_then(|k| environment.constraint(k))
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
        .and_then(|k| environment.constraint(k))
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
    let clobbers_safe_at = |block: &SelectedBlock,
                            idx: usize,
                            new_clobbers: &[register_model::RegisterUnitId]|
     -> bool {
        let existing = &block.instructions[idx].clobbers;
        for unit in new_clobbers {
            if existing.contains(unit) {
                continue;
            }
            if !flag_units.contains(unit) {
                return false;
            }
            let mut killed = false;
            for after in block.instructions[idx + 1..]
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
                    || !prod.provenance.edges.is_empty()
                    || !prod.provenance.work_settles_only_claimed_sites()
                {
                    return false;
                }
                if !prod.provenance.work.is_empty()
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

        for i_idx in 0..block.instructions.len() {
            if !inst_is_unconstrained(&block.instructions[i_idx]) {
                continue;
            }
            let (kind, op_len, op_class) = {
                let inst = &block.instructions[i_idx];
                (inst.kind, inst.operands.len(), inst.operands[0].class)
            };
            let trackable_producer = |inst: &SelectedInstruction,
                                      dst: VirtualRegisterId,
                                      srcs: &[VirtualRegisterId]|
             -> bool {
                inst.provenance.edges.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work_settles_only_claimed_sites()
                    && !is_multi_def(dst)
                    && srcs.iter().all(|&s| !is_multi_def(s))
                    && use_counts.get(dst.0).copied() == Some(1)
            };
            #[allow(clippy::wildcard_enum_match_arm)]
            // Targeted fused-shift/mask peephole match; unmatched instructions are left unchanged.
            match kind {
                SelectedInstructionKind::PackedMulI32x4Reg if is_aarch64 && op_len == 3 => {
                    let inst = &block.instructions[i_idx];
                    let a = inst.operands[0].virtual_register;
                    let b = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if trackable_producer(inst, dst, &[a, b]) {
                        mul_defs.insert(dst.0, (i_idx, a, b));
                    }
                }
                SelectedInstructionKind::PackedMulI16x8Reg if is_aarch64 && op_len == 3 => {
                    let (a, b, dst) = {
                        let inst = &block.instructions[i_idx];
                        (
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                            inst.operands[2].virtual_register,
                        )
                    };
                    if a != b
                        && let (Some(key), Some(row)) = (uaddl_key, uaddl_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) =
                            (widen_u8x8_defs.get(a.0), widen_u8x8_defs.get(b.0))
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, dst]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                        }
                        transfer_producers(&mut block.instructions, &[l_idx, r_idx], i_idx);
                        changed = true;
                        let inst = &block.instructions[i_idx];
                        if trackable_producer(inst, dst, &[l_src, r_src]) {
                            umull_defs.insert(dst.0, (i_idx, l_src, r_src));
                        }
                    } else if trackable_producer(&block.instructions[i_idx], dst, &[a, b]) {
                        mul16_defs.insert(dst.0, (i_idx, a, b));
                    }
                }
                SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
                    if is_aarch64 && op_len == 3 =>
                {
                    let inst = &block.instructions[i_idx];
                    let a = inst.operands[0].virtual_register;
                    let b = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if trackable_producer(inst, dst, &[a, b]) {
                        umull_defs.insert(dst.0, (i_idx, a, b));
                    }
                }
                SelectedInstructionKind::PackedMulAddI16x8Reg if is_aarch64 && op_len == 4 => {
                    let (a, b, c, dst) = {
                        let inst = &block.instructions[i_idx];
                        (
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                            inst.operands[2].virtual_register,
                            inst.operands[3].virtual_register,
                        )
                    };
                    if a != b
                        && let (Some(key), Some(row)) = (mla16_key, mla16_row)
                        && row.operands[0].class == op_class
                        && let (Some(&(l_idx, l_src)), Some(&(r_idx, r_src))) =
                            (widen_u8x8_defs.get(a.0), widen_u8x8_defs.get(b.0))
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, c, dst]).into();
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
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if trackable_producer(inst, dst, &[src]) {
                        widen_u8x8_defs.insert(dst.0, (i_idx, src));
                    }
                }
                SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
                    if is_aarch64 && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if trackable_producer(inst, dst, &[src]) {
                        widen_high_u8x16_defs.insert(dst.0, (i_idx, src));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { count }
                    if rounding_pack_counts.contains(&count) && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if trackable_producer(inst, dst, &[src]) {
                        srshr_defs.insert(dst.0, (i_idx, count, src));
                    }
                }
                SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                    if is_aarch64 && (1..=8).contains(&count) && op_len == 2 =>
                {
                    let inst = &block.instructions[i_idx];
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if trackable_producer(inst, dst, &[src]) {
                        sshr16_defs.insert(dst.0, (i_idx, count, src));
                    }
                }
                SelectedInstructionKind::PackedAddU32x4Reg if op_len == 3 => {
                    if let (Some(key), Some(row)) = (fma_key, fma_row)
                        && row.operands[0].class == op_class
                    {
                        let (lhs, rhs, dst) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        let matched = if let Some(&(mul_idx, a, b)) = mul_defs.get(rhs.0) {
                            Some((mul_idx, a, b, lhs))
                        } else if let Some(&(mul_idx, a, b)) = mul_defs.get(lhs.0) {
                            Some((mul_idx, a, b, rhs))
                        } else {
                            None
                        };
                        if let Some((mul_idx, a, b, c)) = matched
                            && !origin_index.has_other(block.instructions[i_idx].id, dst)
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((dst, inst.id, 3));
                                inst.kind = SelectedInstructionKind::PackedMulAddI32x4Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(row, &[a, b, c, dst]).into();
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
                    let (lhs, rhs, dst) = {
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
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, dst]).into();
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
                        && clobbers_safe_at(block, i_idx, &row.clobbers)
                        && can_transfer_producers(&block.instructions, &[l_idx, r_idx], i_idx)
                    {
                        {
                            let inst = &mut block.instructions[i_idx];
                            inst.kind = SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, dst]).into();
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
                        let matched_umull = if let Some(&(mul_idx, a, b)) = umull_defs.get(rhs.0) {
                            Some((mul_idx, a, b, lhs))
                        } else if let Some(&(mul_idx, a, b)) = umull_defs.get(lhs.0) {
                            Some((mul_idx, a, b, rhs))
                        } else {
                            None
                        };
                        if let Some((mul_idx, a, b, c)) = matched_umull
                            && !origin_index.has_other(block.instructions[i_idx].id, dst)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((dst, inst.id, 3));
                                inst.kind =
                                    SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(row, &[a, b, c, dst]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[mul_idx], i_idx);
                            changed = true;
                        } else {
                            let matched = if let Some(&(mul_idx, a, b)) = mul16_defs.get(rhs.0) {
                                Some((mul_idx, a, b, lhs))
                            } else if let Some(&(mul_idx, a, b)) = mul16_defs.get(lhs.0) {
                                Some((mul_idx, a, b, rhs))
                            } else {
                                None
                            };
                            if let Some((mul_idx, a, b, c)) = matched
                                && !origin_index.has_other(block.instructions[i_idx].id, dst)
                                && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                            {
                                {
                                    let inst = &mut block.instructions[i_idx];
                                    rehomed_origins.push((dst, inst.id, 3));
                                    inst.kind = SelectedInstructionKind::PackedMulAddI16x8Reg;
                                    inst.constraint = key;
                                    inst.operands = make_operands(row, &[a, b, c, dst]).into();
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
                        let (lhs, rhs, dst) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                                inst.operands[2].virtual_register,
                            )
                        };
                        if let Some(&(mul_idx, a, b)) = mul16_defs.get(rhs.0)
                            && !origin_index.has_other(block.instructions[i_idx].id, dst)
                            && clobbers_safe_at(block, i_idx, &row.clobbers)
                            && can_transfer_producers(&block.instructions, &[mul_idx], i_idx)
                        {
                            {
                                let inst = &mut block.instructions[i_idx];
                                rehomed_origins.push((dst, inst.id, 3));
                                inst.kind = SelectedInstructionKind::PackedMulSubI16x8Reg;
                                inst.constraint = key;
                                inst.operands = make_operands(row, &[a, b, lhs, dst]).into();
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
                        let (left, right, dst) = {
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
                                inst.operands = make_operands(row, &[l_src, r_src, dst]).into();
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
                        let (left, right, dst) = {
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
                                inst.operands = make_operands(row, &[l_src, r_src, dst]).into();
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
                        let (src, dst) = {
                            let inst = &block.instructions[i_idx];
                            (
                                inst.operands[0].virtual_register,
                                inst.operands[1].virtual_register,
                            )
                        };
                        if let Some(&(s_idx, count, raw_src)) = sshr16_defs.get(src.0)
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
                                inst.operands = make_operands(row, &[raw_src, dst]).into();
                                inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                                inst.clobbers = (row.clobbers.as_slice()).into();
                            }
                            transfer_producers(&mut block.instructions, &[s_idx], i_idx);
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    if !rehomed_origins.is_empty() {
        let vregs = &mut std::sync::Arc::make_mut(&mut function.contracts).virtual_registers;
        for (dst, inst_id, new_operand) in rehomed_origins {
            let vreg_idx = vregs
                .get(dst.0 as usize)
                .is_some_and(|v| v.id == dst)
                .then_some(dst.0 as usize)
                .or_else(|| vregs.iter().position(|v| v.id == dst));
            if let Some(idx) = vreg_idx
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut vregs[idx].origin
                && *instruction == inst_id
            {
                *operand = new_operand;
            }
        }
    }

    changed
}

/// Fuse trailing `CompareI64Zero(v)` or `CompareI64Immediate(v, 0)` followed by
/// `ConditionalBranchNonZero` / `ConditionalBranchZero` into a single-instruction
/// `BranchIfNonZeroI64(v)` (`cbnz`) / `BranchIfZeroI64(v)` (`cbz`) when the
/// target supplies `keys.branch_if_zero`.
///
/// Running this at the end of vector promotion catches all zero comparisons
/// created by call inlining, `fold_scalar_immediates`, and
/// `fold_boolean_branches`, while running after `if_convert_diamonds` so
/// scalar diamonds still lower to `SelectI64` (`csel`) first.
pub(super) fn fuse_compare_zero_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    let Some(branch_if_zero_key) = keys.branch_if_zero else {
        return false;
    };
    let Some(constraint_row) = environment.constraint(branch_if_zero_key) else {
        return false;
    };
    if constraint_row.operands.len() != 1
        || constraint_row.operands[0].access != RegisterOperandAccess::Use
        || constraint_row.operands[0].fixed_view.is_some()
        || constraint_row.operands[0].tied_to.is_some()
        || constraint_row.operands[0].early_clobber
        || !constraint_row.clobbers.is_empty()
    {
        return false;
    }
    let expected_class = constraint_row.operands[0].class;
    let has_candidate = function.blocks.iter().any(|block| {
        let is_flag_branch = matches!(
            &block.terminator,
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
        ) || matches!(
            &block.terminator,
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
        );
        if is_flag_branch
            && block.instructions.last().is_some_and(|last| {
                matches!(
                    last.kind,
                    SelectedInstructionKind::CompareI64Zero
                        | SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                        }
                )
            })
        {
            return true;
        }
        let is_cbz_branch = matches!(
            &block.terminator,
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                    && instruction.operands.len() == 1
        ) || matches!(
            &block.terminator,
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                    && instruction.operands.len() == 1
        );
        is_cbz_branch
            && block.instructions.len() >= 2
            && matches!(
                block.instructions[block.instructions.len() - 1].kind,
                SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
            )
            && matches!(
                block.instructions[block.instructions.len() - 2].kind,
                SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                    }
            )
    });
    if !has_candidate {
        return false;
    }
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    if flag_units.is_empty() {
        return false;
    }
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_inst_ids = (function.memory_accesses.len() > 8).then(|| {
        let mut set = StampSet::new();
        for access in &function.memory_accesses {
            set.insert(access.instruction.0);
        }
        set
    });
    let mut any_fused = false;
    let block_count = function.blocks.len();
    for block_idx in 0..block_count {
        let block = &function.blocks[block_idx];
        if !super::strength_reduce::flags_dead_into_successors(
            &block.terminator,
            &flags_live_on_entry,
        ) {
            continue;
        }
        let has_op_continuation = terminator_successors(&block.terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let Some(last) = block.instructions.last() else {
            continue;
        };
        let is_mem_inst = has_mem_accesses
            && if let Some(ref set) = mem_inst_ids {
                set.contains(last.id.0)
            } else {
                function
                    .memory_accesses
                    .iter()
                    .any(|access| access.instruction == last.id)
            };
        if !matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                }
        ) || last.operands.len() != 1
            || last.operands[0].access != RegisterOperandAccess::Use
            || last.operands[0].class != expected_class
            || last.operands[0].fixed_view.is_some()
            || last.operands[0].tied_to.is_some()
            || last.operands[0].early_clobber
            || !last.implicit_uses.is_empty()
            || origin_index.has_any(last.id)
            || last.provenance.has_any_obligations()
            || !last.provenance.edges.is_empty()
            || !last.provenance.work_settles_only_claimed_sites()
            || (has_op_continuation && !last.provenance.work.is_empty())
            || is_mem_inst
        {
            continue;
        }
        let last_index = block.instructions.len() - 1;
        let block_id = block.id;
        if function
            .boundary_settlements
            .iter()
            .any(|s| s.block == block_id && (s.instruction_index as usize) >= last_index)
        {
            continue;
        }
        let src_reg = last.operands[0].virtual_register;
        let vreg_matches_class = function
            .virtual_registers
            .get(src_reg.0 as usize)
            .filter(|reg| reg.id == src_reg)
            .or_else(|| function.virtual_registers.iter().find(|r| r.id == src_reg))
            .is_some_and(|reg| reg.class == expected_class);
        if !vreg_matches_class {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && instruction.provenance.work_settles_only_claimed_sites() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && instruction.provenance.work_settles_only_claimed_sites() =>
            {
                SelectedInstructionKind::BranchIfZeroI64
            }
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => continue,
        };
        let block = &mut function.blocks[block_idx];
        let cmp = block.instructions.pop().expect("checked last above");
        let term = selected_instructions::terminator_instruction_mut(&mut block.terminator);
        term.kind = new_kind;
        term.constraint = branch_if_zero_key;
        term.operands = cmp.operands;
        term.implicit_uses = (constraint_row.implicit_uses.as_slice()).into();
        term.implicit_defs = (constraint_row.implicit_defs.as_slice()).into();
        term.clobbers = (constraint_row.clobbers.as_slice()).into();
        merge_provenance_into(&mut term.provenance, cmp.provenance);
        any_fused = true;
    }

    // Second pass: collapse trailing `[CompareI64Zero(x) | CompareI64Immediate(0)(x),
    // MaterializeBooleanNotEqual(b) | MaterializeBooleanEqual(b)]` feeding
    // `BranchIfZeroI64(b) | BranchIfNonZeroI64(b)` directly into `BranchIf*(x)`
    // when `b` is single-def and single-use and NZCV flags are dead on exit.
    let has_cset_cbz = function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && matches!(
                block.instructions[block.instructions.len() - 1].kind,
                SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
            )
            && matches!(
                block.instructions[block.instructions.len() - 2].kind,
                SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                    }
            )
            && (matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1
            ) || matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1
            ))
    });
    if has_cset_cbz {
        let use_counts = super::cleanup::collect_vreg_use_counts(function);
        let multi_def = super::collect_multi_def_vregs(function);
        for block_idx in 0..block_count {
            let block = &function.blocks[block_idx];
            if block.instructions.len() < 2
                || !super::strength_reduce::flags_dead_into_successors(
                    &block.terminator,
                    &flags_live_on_entry,
                )
            {
                continue;
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only ConditionalBranch/ConditionalBranchZero terminators can fuse with cmp0+cset"
            )]
            let (term_reg, term_is_nonzero) = match &block.terminator {
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1
                        && instruction.clobbers.is_empty()
                        && instruction.provenance.work_settles_only_claimed_sites() =>
                {
                    (instruction.operands[0].virtual_register, true)
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1
                        && instruction.clobbers.is_empty()
                        && instruction.provenance.work_settles_only_claimed_sites() =>
                {
                    (instruction.operands[0].virtual_register, false)
                }
                _ => continue,
            };
            let n = block.instructions.len();
            let cmp = &block.instructions[n - 2];
            let mat = &block.instructions[n - 1];
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only MaterializeBooleanEqual/NotEqual invert or preserve zero-test polarity"
            )]
            let invert = match mat.kind {
                SelectedInstructionKind::MaterializeBooleanNotEqual => false,
                SelectedInstructionKind::MaterializeBooleanEqual => true,
                _ => continue,
            };
            if mat.operands.len() != 1
                || mat.operands[0].access != RegisterOperandAccess::Def
                || mat.operands[0].virtual_register != term_reg
                || mat.operands[0].fixed_view.is_some()
                || mat.operands[0].tied_to.is_some()
                || mat.operands[0].early_clobber
                || !mat.implicit_defs.is_empty()
                || !mat.clobbers.is_empty()
                || mat.provenance.has_any_obligations()
                || !mat.provenance.edges.is_empty()
                || !mat.provenance.work_settles_only_claimed_sites()
                || origin_index.has_other(mat.id, term_reg)
                || use_counts.get(term_reg.0).copied().unwrap_or(0) != 1
                || multi_def.contains(&term_reg)
            {
                continue;
            }
            if !matches!(
                cmp.kind,
                SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                    }
            ) || cmp.operands.len() != 1
                || cmp.operands[0].access != RegisterOperandAccess::Use
                || cmp.operands[0].class != expected_class
                || cmp.operands[0].fixed_view.is_some()
                || cmp.operands[0].tied_to.is_some()
                || cmp.operands[0].early_clobber
                || !cmp.implicit_uses.is_empty()
                || origin_index.has_any(cmp.id)
                || cmp.provenance.has_any_obligations()
                || !cmp.provenance.edges.is_empty()
                || !cmp.provenance.work_settles_only_claimed_sites()
            {
                continue;
            }
            let has_op_continuation = terminator_successors(&block.terminator)
                .iter()
                .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
            if has_op_continuation
                && (!cmp.provenance.work.is_empty() || !mat.provenance.work.is_empty())
            {
                continue;
            }
            let is_mem = |id: SelectedInstructionId| {
                has_mem_accesses
                    && if let Some(ref set) = mem_inst_ids {
                        set.contains(id.0)
                    } else {
                        function.memory_accesses.iter().any(|a| a.instruction == id)
                    }
            };
            if is_mem(cmp.id) || is_mem(mat.id) {
                continue;
            }
            let block_id = block.id;
            if function
                .boundary_settlements
                .iter()
                .any(|s| s.block == block_id && (s.instruction_index as usize) >= n - 2)
            {
                continue;
            }
            let src_reg = cmp.operands[0].virtual_register;
            let vreg_matches_class = function
                .virtual_registers
                .get(src_reg.0 as usize)
                .filter(|reg| reg.id == src_reg)
                .or_else(|| function.virtual_registers.iter().find(|r| r.id == src_reg))
                .is_some_and(|reg| reg.class == expected_class);
            if !vreg_matches_class {
                continue;
            }
            let block = &mut function.blocks[block_idx];
            let mat = block.instructions.pop().expect("checked len >= 2");
            let cmp = block.instructions.pop().expect("checked len >= 2");
            if invert {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "only ConditionalBranch/ConditionalBranchZero reach this invert branch"
                )]
                let inverted = match block.terminator.clone() {
                    SelectedTerminator::ConditionalBranch {
                        mut instruction,
                        when_nonzero,
                        when_zero,
                    } => {
                        debug_assert!(term_is_nonzero);
                        instruction.kind = SelectedInstructionKind::BranchIfZeroI64;
                        instruction.operands = cmp.operands;
                        merge_provenance_into(&mut instruction.provenance, cmp.provenance);
                        merge_provenance_into(&mut instruction.provenance, mat.provenance);
                        SelectedTerminator::ConditionalBranchZero {
                            instruction,
                            when_zero: when_nonzero,
                            when_nonzero: when_zero,
                        }
                    }
                    SelectedTerminator::ConditionalBranchZero {
                        mut instruction,
                        when_zero,
                        when_nonzero,
                    } => {
                        debug_assert!(!term_is_nonzero);
                        instruction.kind = SelectedInstructionKind::BranchIfNonZeroI64;
                        instruction.operands = cmp.operands;
                        merge_provenance_into(&mut instruction.provenance, cmp.provenance);
                        merge_provenance_into(&mut instruction.provenance, mat.provenance);
                        SelectedTerminator::ConditionalBranch {
                            instruction,
                            when_nonzero: when_zero,
                            when_zero: when_nonzero,
                        }
                    }
                    other => other,
                };
                block.terminator = inverted;
            } else {
                let term = selected_instructions::terminator_instruction_mut(&mut block.terminator);
                term.operands = cmp.operands;
                merge_provenance_into(&mut term.provenance, cmp.provenance);
                merge_provenance_into(&mut term.provenance, mat.provenance);
            }
            any_fused = true;
        }
    }
    any_fused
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
pub(super) fn published_byte_literal(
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
pub(super) fn split_x86_tbl_u8x16(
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
            && row
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && o.class == vec128_class)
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
            && inst
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && o.class == vec128_class)
    };

    let mut tbl_indices: Vec<VirtualRegisterId> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if tbl_inst_rewritable(inst) {
                let idx = inst.operands[1].virtual_register;
                if !tbl_indices.contains(&idx) {
                    tbl_indices.push(idx);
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
                && let [dst] = inst.operands.as_slice()
                && !is_multi_def(dst.virtual_register)
                && let Some(facts) = publication
                && let Some(bytes) = published_literal(facts, function.machine, reference)
            {
                literals.insert(dst.virtual_register.0, bytes);
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
            {
                let dst = inst.operands[0].virtual_register;
                if !is_multi_def(dst) {
                    let bits = match value {
                        IntegerValue::Unsigned(v) => v as u64,
                        IntegerValue::Signed(v) => v as u64,
                    };
                    const_gpr.insert(dst.0, bits);
                }
            }
        }
    }

    let bytes_already_valid =
        |word: u64| word.to_le_bytes().iter().all(|&b| !(16..128).contains(&b));

    #[derive(Clone, Copy)]
    enum DefSite {
        AfterInst { block_idx: usize, inst_pos: usize },
        BlockStart { block_idx: usize },
    }

    let mut block_index_by_id: StampMap<usize> = StampMap::new();
    for (i, b) in function.blocks.iter().enumerate() {
        block_index_by_id.insert(b.id.0, i);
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
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && !is_multi_def(op.virtual_register)
                {
                    def_sites.get_or_insert_with(op.virtual_register.0, || DefSite::AfterInst {
                        block_idx: b_idx,
                        inst_pos: i_pos,
                    });
                }
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only definitions with known selector bytes can seed these sets.
            match inst.kind {
                SelectedInstructionKind::PackedLoad128 { byte_offset } => {
                    if let [address, dst] = inst.operands.as_slice()
                        && !is_multi_def(dst.virtual_register)
                        && let Some(data) = literals.get(address.virtual_register.0)
                        && let Some(bytes) = data
                            .get(byte_offset as usize..)
                            .and_then(|tail| tail.first_chunk::<16>())
                        && bytes.iter().all(|b| !(16..128).contains(b))
                    {
                        already_sanitized.insert(dst.virtual_register.0);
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
                            widening_masks.insert(dst.virtual_register.0, inst.id);
                        }
                        if bytes.iter().all(|&b| b < 16) {
                            low_nibbles.insert(dst.virtual_register.0);
                        }
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedMaterializeZero if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        already_sanitized.insert(dst.0);
                        low_nibbles.insert(dst.0);
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedFromGpr64ZeroExtend if inst.operands.len() == 2 => {
                    let lo = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst)
                        && let Some(&c_lo) = const_gpr.get(lo.0)
                        && bytes_already_valid(c_lo)
                    {
                        already_sanitized.insert(dst.0);
                        if c_lo & high_bits == 0 {
                            low_nibbles.insert(dst.0);
                        }
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::PackedFromGpr64Pair if inst.operands.len() == 3 => {
                    let lo = inst.operands[0].virtual_register;
                    let hi = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if !is_multi_def(dst)
                        && let (Some(&c_lo), Some(&c_hi)) =
                            (const_gpr.get(lo.0), const_gpr.get(hi.0))
                        && bytes_already_valid(c_lo)
                        && bytes_already_valid(c_hi)
                    {
                        already_sanitized.insert(dst.0);
                        if (c_lo | c_hi) & high_bits == 0 {
                            low_nibbles.insert(dst.0);
                        }
                        any_seeded = true;
                    }
                }
                _ => {}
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
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !is_multi_def(dst) {
                            if low_nibbles.contains(src.0) {
                                propagated |= low_nibbles.insert(dst.0);
                            }
                            if already_sanitized.contains(src.0) {
                                propagated |= already_sanitized.insert(dst.0);
                            }
                        }
                    } else if inst.kind == SelectedInstructionKind::PackedBitAndU8x16Reg
                        && let [left, right, dst] = inst.operands.as_slice()
                        && !is_multi_def(dst.virtual_register)
                        && (low_nibbles.contains(left.virtual_register.0)
                            || low_nibbles.contains(right.virtual_register.0))
                    {
                        propagated |= low_nibbles.insert(dst.virtual_register.0);
                        propagated |= already_sanitized.insert(dst.virtual_register.0);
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

    for idx in tbl_indices {
        if already_sanitized.contains(idx.0) {
            sanitized_map.insert(idx.0, idx);
            has_sanitized = true;
            continue;
        }
        if is_multi_def(idx) {
            continue;
        }
        let Some(&site) = def_sites.get(idx.0) else {
            continue;
        };
        let (b_idx, pos) = match site {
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
            operands: make_operands(sanitize_row, &[idx, san_vreg]).into(),
            implicit_uses: (sanitize_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sanitize_row.implicit_defs.as_slice()).into(),
            clobbers: (sanitize_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        insertions.push((b_idx, pos, san_inst));
        sanitized_map.insert(idx.0, san_vreg);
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
                let dst = inst.operands[2].virtual_register;
                if let Some(&load) = widening_masks.get(mapped_idx.0)
                    && let Some(key) = keys.packed_widen_u8x8_to_i16x8_reg
                    && let Some(row) = environment.constraint(key)
                    && clean_vec_row(row, 2)
                    && row.clobbers.iter().all(|u| inst.clobbers.contains(u))
                {
                    // The full literal window was proved readable above.
                    // Let DCE check remaining uses and transfer provenance.
                    folded_loads.insert(load);
                    inst.kind = SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg;
                    inst.constraint = key;
                    inst.operands = make_operands(row, &[table, dst]).into();
                    inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                    inst.clobbers = (row.clobbers.as_slice()).into();
                    changed = true;
                    continue;
                }
                if raw_row.clobbers.iter().all(|u| inst.clobbers.contains(u)) {
                    inst.kind = SelectedInstructionKind::PackedTblU8x16RawReg;
                    inst.constraint = raw_key;
                    inst.operands = make_operands(raw_row, &[table, mapped_idx, dst]).into();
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
        if insertions.len() > 1 && !insertions.is_sorted_by_key(|&(b_idx, pos, _)| (b_idx, pos)) {
            insertions.sort_by_key(|&(b_idx, pos, _)| (b_idx, pos));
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
            while let Some(&(_, pos, _)) = cursor
                .peek()
                .filter(|&&(next_block, _, _)| next_block == block_index)
            {
                let (_, _, san_inst) = cursor.next().expect("peeked above");
                block_ins.push((pos, san_inst));
            }
            let old_insts = std::mem::take(existing);
            let mut merged = Vec::with_capacity(old_insts.len() + block_ins.len());
            let mut ins_iter = block_ins.into_iter().peekable();
            for (inst_pos, old_inst) in old_insts.into_iter().enumerate() {
                while ins_iter.peek().is_some_and(|&(pos, _)| pos == inst_pos) {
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
pub(super) fn elide_x86_mul_high_round_scale_clamp(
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
            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::ImageAddress { reference } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst)
                        && let Some(facts) = publication
                        && let Some(bytes) = published_literal(facts, function.machine, reference)
                    {
                        literal_ptrs.insert(dst.0, (bytes, 0));
                    }
                }
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        let bits = match value {
                            semantic_vocabulary::IntegerValue::Signed(signed_value) => {
                                signed_value as u64
                            }
                            semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => {
                                unsigned_value as u64
                            }
                        };
                        const_gpr.insert(dst.0, bits);
                    }
                }
                SelectedInstructionKind::WrappingAddI64Immediate { offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst)
                        && let Some(&(bytes, base_offset)) = literal_ptrs.get(src.0)
                        && let Ok(delta) = usize::try_from(offset)
                        && let Some(new_offset) = base_offset.checked_add(delta)
                        && new_offset <= bytes.len()
                    {
                        literal_ptrs.insert(dst.0, (bytes, new_offset));
                    }
                }
                SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    let delta = match immediate {
                        semantic_vocabulary::IntegerValue::Signed(value) => {
                            usize::try_from(value).ok()
                        }
                        semantic_vocabulary::IntegerValue::Unsigned(value) => {
                            usize::try_from(value).ok()
                        }
                    };
                    if !is_multi_def(dst)
                        && let Some(&(bytes, base_offset)) = literal_ptrs.get(src.0)
                        && let Some(delta) = delta
                        && let Some(new_offset) = base_offset.checked_add(delta)
                        && new_offset <= bytes.len()
                    {
                        literal_ptrs.insert(dst.0, (bytes, new_offset));
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        if let Some(&bits) = const_gpr.get(src.0) {
                            const_gpr.insert(dst.0, bits);
                        }
                        if let Some(&lit) = literal_ptrs.get(src.0) {
                            literal_ptrs.insert(dst.0, lit);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut no_i16_min_vregs = StampSet::new();
    let mut progress = true;
    while progress {
        progress = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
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
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let safe = match lane_bytes {
                            // Repeated byte `0xbb` forms `0xbbbb`, never `0x8000`.
                            1 => true,
                            2 => const_gpr
                                .get(src.0)
                                .is_some_and(|&bits| (bits as u16) != 0x8000),
                            _ => false,
                        };
                        safe.then_some(dst)
                    }
                    kind if inst.operands.len() == 2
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
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        no_i16_min_vregs.contains(src.0).then_some(dst)
                    }
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg
                        if inst.operands.len() == 3 =>
                    {
                        let low = inst.operands[0].virtual_register;
                        let high = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        (no_i16_min_vregs.contains(low.0) && no_i16_min_vregs.contains(high.0))
                            .then_some(dst)
                    }
                    _ => None,
                };
                if let Some(dst) = maybe_safe_dst
                    && !is_multi_def(dst)
                    && !no_i16_min_vregs.contains(dst.0)
                {
                    no_i16_min_vregs.insert(dst.0);
                    progress = true;
                }
            }
        }
    }

    let mut changed = false;
    for block in &mut function.blocks {
        for inst in &mut block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            let replacement = match inst.kind {
                SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
                    if inst.operands.len() == 3 =>
                {
                    let lhs = inst.operands[0].virtual_register;
                    let rhs = inst.operands[1].virtual_register;
                    if no_i16_min_vregs.contains(lhs.0) || no_i16_min_vregs.contains(rhs.0) {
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
                    let lhs = inst.operands[0].virtual_register;
                    let rhs = inst.operands[1].virtual_register;
                    if no_i16_min_vregs.contains(lhs.0) || no_i16_min_vregs.contains(rhs.0) {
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
                _ => None,
            };
            if let Some((new_kind, new_key, new_row)) = replacement
                && new_row.operands.len() == 3
                && new_row.implicit_uses.is_empty()
                && new_row.implicit_defs.is_empty()
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                inst.kind = new_kind;
                inst.constraint = new_key;
                inst.operands = make_operands(new_row, &[lhs, rhs, dst]).into();
                inst.implicit_uses = (new_row.implicit_uses.as_slice()).into();
                inst.implicit_defs = (new_row.implicit_defs.as_slice()).into();
                inst.clobbers = (new_row.clobbers.as_slice()).into();
                changed = true;
            }
        }
    }
    changed
}

#[derive(Clone, Copy)]
enum SplitStore32Val {
    Gpr(VirtualRegisterId),
    Xmm(VirtualRegisterId),
    Zero,
}

/// Same-block store-to-load forwarding for split 32-bit local stores feeding a
/// 64-bit load (`Store32(off) + Store32(off+4) -> Load64(off)` or
/// `PackedStore32(off) + PackedStore32(off+4) -> Load64(off)`).
///
/// Eliminates the ~20-30 cycle x86-64 Store-To-Load Forwarding (STLF) stall on
/// local staging arrays (e.g. `[f32; 2]` stereo outputs in `swr` and `[u32; 4]`
/// pixel blocks in WebP). Returns the non-escaping `LocalStorageSlotId`s that
/// were forwarded so downstream dead-store elimination can drop the dead local
/// 32-bit stores too.
pub(super) fn forward_split_store32_to_load64(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    gpr64_class: RegisterClassId,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    mut on_delete_mem: impl FnMut(SelectedInstructionId),
) -> Vec<LocalStorageSlotId> {
    let mut forwarded_slots: Vec<LocalStorageSlotId> = Vec::new();
    let Some(copy_row) = environment.constraint(keys.copy_i64) else {
        return forwarded_slots;
    };
    let Some(ext_row) = environment.constraint(keys.extend_integer_word) else {
        return forwarded_slots;
    };
    let Some(or_row) = environment.constraint(keys.subtract_i64) else {
        return forwarded_slots;
    };
    let mat_row = environment.constraint(keys.materialize_i64).filter(|row| {
        row.operands.len() == 1
            && row.implicit_uses.is_empty()
            && row.operands[0].fixed_view.is_none()
            && row.operands[0].tied_to.is_none()
            && row.operands[0].class == gpr64_class
    });
    let is_untied = |row: &RegisterInstructionConstraint, expected: usize| {
        row.operands.len() == expected
            && row.implicit_uses.is_empty()
            && row
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
    };
    let gpr_combine_ok = is_untied(copy_row, 2)
        && is_untied(ext_row, 2)
        && is_untied(or_row, 3)
        && copy_row.operands.iter().all(|o| o.class == gpr64_class)
        && ext_row.operands.iter().all(|o| o.class == gpr64_class)
        && or_row.operands.iter().all(|o| o.class == gpr64_class);
    let vec_to_gpr64 = (|| {
        let candidates = [
            (keys.packed_to_gpr64, SelectedInstructionKind::PackedToGpr64),
            (keys.float64_to_bits, SelectedInstructionKind::Float64ToBits),
        ];
        for (opt_key, kind) in candidates {
            if let Some(key) = opt_key
                && let Some(row) = environment.constraint(key)
                && is_untied(row, 2)
                && row.operands[0].class == vec128_class
                && row.operands[1].class == gpr64_class
            {
                return Some((kind, key, row));
            }
        }
        None
    })();
    let vec_to_gpr32 = (|| {
        let f2b_key = keys.float32_to_bits?;
        let f2b_row = environment.constraint(f2b_key)?;
        if !is_untied(f2b_row, 2)
            || f2b_row.operands[0].class != vec128_class
            || f2b_row.operands[1].class != gpr64_class
        {
            return None;
        }
        Some((f2b_key, f2b_row))
    })();
    let vec_hi_to_gpr64 = (|| {
        let hi_key = keys.packed_high_to_gpr64?;
        let hi_row = environment.constraint(hi_key)?;
        if !is_untied(hi_row, 2)
            || hi_row.operands[0].class != vec128_class
            || hi_row.operands[1].class != gpr64_class
        {
            return None;
        }
        Some((hi_key, hi_row))
    })();
    let xmm_combine = (|| {
        let shuf_row = environment.constraint(packed_keys.shuffle_reg)?;
        let (f2b_kind, f2b_key, f2b_row) = vec_to_gpr64?;
        if !is_untied(shuf_row, 3) {
            return None;
        }
        if !shuf_row.operands.iter().all(|o| o.class == vec128_class) {
            return None;
        }
        Some((
            packed_keys.shuffle_reg,
            shuf_row,
            f2b_kind,
            f2b_key,
            f2b_row,
        ))
    })();
    if !gpr_combine_ok
        && xmm_combine.is_none()
        && vec_to_gpr64.is_none()
        && vec_to_gpr32.is_none()
        && vec_hi_to_gpr64.is_none()
    {
        return forwarded_slots;
    }
    let has_store32 = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::Store { byte_size: 4, .. }
                    | SelectedInstructionKind::Store32Frame { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore128Frame { .. }
            )
        })
    });
    if !has_store32 {
        return forwarded_slots;
    }

    // Track local frame pointers (`FrameAddress { slot: Local(s), byte_offset }`,
    // propagated through `CopyI64` and `AddressOffset`).
    let mut frame_ptr: StampMap<(LocalStorageSlotId, u32)> = StampMap::new();
    let mut frame_ptr_count = 0usize;
    for _ in 0..4 {
        let prev_len = frame_ptr_count;
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Only tracks frame pointer provenance through FrameAddress, CopyI64, and AddressOffset.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    } if !inst.operands.is_empty() => {
                        let dst = inst.operands[0].virtual_register;
                        if !is_multi_def(dst) {
                            if !frame_ptr.contains_key(dst.0) {
                                frame_ptr_count += 1;
                            }
                            frame_ptr.insert(dst.0, (slot, byte_offset));
                        }
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let dst = inst.operands[1].virtual_register;
                        if !is_multi_def(dst)
                            && let Some(&orig) = frame_ptr.get(inst.operands[0].virtual_register.0)
                        {
                            if !frame_ptr.contains_key(dst.0) {
                                frame_ptr_count += 1;
                            }
                            frame_ptr.insert(dst.0, orig);
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !is_multi_def(dst)
                            && let Some(&(slot, off)) =
                                frame_ptr.get(inst.operands[0].virtual_register.0)
                            && let Some(sum) = off.checked_add(byte_offset)
                        {
                            if !frame_ptr.contains_key(dst.0) {
                                frame_ptr_count += 1;
                            }
                            frame_ptr.insert(dst.0, (slot, sum));
                        }
                    }
                    _ => {}
                }
            }
        }
        if frame_ptr_count == prev_len {
            break;
        }
    }
    if frame_ptr_count == 0 {
        return forwarded_slots;
    }

    // Determine which local slots never escape (never passed to calls, never
    // returned, never stored into memory, never used in successor edges, and
    // never derived into an untracked register).
    let mut escaped_local: Vec<LocalStorageSlotId> = Vec::new();
    let mut edge_only_escaped: Vec<LocalStorageSlotId> = Vec::new();
    let mut mark_escaped = |slot: LocalStorageSlotId| {
        if !escaped_local.contains(&slot) {
            escaped_local.push(slot);
        }
    };
    let mut mark_edge_escaped = |slot: LocalStorageSlotId| {
        if !edge_only_escaped.contains(&slot) {
            edge_only_escaped.push(slot);
        }
    };
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                ..
            } = inst.kind
                && (inst.operands.is_empty()
                    || !frame_ptr.contains_key(inst.operands[0].virtual_register.0))
            {
                mark_escaped(slot);
            } else if let Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                slot,
                ..
            }) = inst.kind.slot_ref()
            {
                mark_escaped(slot);
            }
            for (pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(slot, _)) = frame_ptr.get(op.virtual_register.0) else {
                    continue;
                };
                let safe_propagated_ptr = pos == 0
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    )
                    && inst.operands.len() == 2
                    && frame_ptr.contains_key(inst.operands[1].virtual_register.0);
                let safe_use = safe_propagated_ptr
                    || (pos == 0
                        && (matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyBytes | SelectedInstructionKind::ZeroBytes
                        ) || pointer_access(&inst.kind).is_some()));
                let safe_copy_src =
                    pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes);
                if !safe_use && !safe_copy_src {
                    mark_escaped(slot);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(slot) = term.kind.local_slot() {
            mark_edge_escaped(slot);
        }
        for op in &term.operands {
            if let Some(&(slot, _)) = frame_ptr.get(op.virtual_register.0) {
                mark_edge_escaped(slot);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, r| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && let Some(&(slot, _)) = frame_ptr.get(r.0)
                {
                    mark_edge_escaped(slot);
                }
            });
            if matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                // EdgeTransfer blocks have already materialized their structural_bindings
                // and structural_case loads as explicit instructions in the block body.
                continue;
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(slot),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(slot),
                        ..
                    } => {
                        mark_edge_escaped(slot);
                    }
                    selected_instructions::SelectedStructuralTransport::Address { .. }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue { .. }
                    | selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case
                && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                    case.source
            {
                mark_edge_escaped(slot);
            }
        }
    }

    let u64_ty =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"));
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let ranges_overlap = |a: u32, alen: u32, b: u32, blen: u32| -> bool {
        let a_end = u64::from(a) + u64::from(alen);
        let b_end = u64::from(b) + u64::from(blen);
        u64::from(a) < b_end && u64::from(b) < a_end
    };

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let mut obligation_read_insts = StampSet::new();
    for access in &function.memory_accesses {
        if super::licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
    }
    let replacement_units_dead_after =
        |remaining: &[SelectedInstruction],
         terminator: &SelectedTerminator,
         original: &SelectedInstruction,
         replacement_rows: &[&RegisterInstructionConstraint]| {
            for row in replacement_rows {
                for unit in row.implicit_defs.iter().chain(row.clobbers.iter()) {
                    if original.implicit_defs.contains(unit) || original.clobbers.contains(unit) {
                        continue;
                    }
                    let mut killed = false;
                    for after in remaining
                        .iter()
                        .chain(std::iter::once(terminator_instruction(terminator)))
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
                        && !(flag_units.contains(unit)
                            && super::strength_reduce::flags_dead_into_successors(
                                terminator,
                                &flags_live_on_entry,
                            ))
                    {
                        return false;
                    }
                }
            }
            true
        };

    let mut zero_gpr_vregs = StampSet::new();
    let mut zero_vec_vregs = StampSet::new();
    let mut has_zero_init = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                } if inst.operands.len() == 1
                    && !is_multi_def(inst.operands[0].virtual_register) =>
                {
                    zero_gpr_vregs.insert(inst.operands[0].virtual_register.0);
                    has_zero_init = true;
                }
                SelectedInstructionKind::PackedMaterializeZero
                    if inst.operands.len() == 1
                        && !is_multi_def(inst.operands[0].virtual_register) =>
                {
                    zero_vec_vregs.insert(inst.operands[0].virtual_register.0);
                    has_zero_init = true;
                }
                _ => {}
            }
        }
    }
    #[derive(Clone, Copy)]
    enum StoredVec64 {
        Low(VirtualRegisterId),
        High(VirtualRegisterId),
    }
    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let block_count = function.blocks.len();
    let has_any_jump = block_count > 1
        && function
            .blocks
            .iter()
            .any(|block| matches!(block.terminator, SelectedTerminator::Jump { .. }));
    let mut pred_count: Vec<usize> = if has_any_jump {
        vec![0; block_count]
    } else {
        Vec::new()
    };
    let mut single_pred_jump: Vec<Option<usize>> = if has_any_jump {
        vec![None; block_count]
    } else {
        Vec::new()
    };
    let mut has_any_single_pred_jump = false;
    let mut block_idx_by_id: StampMap<usize> = StampMap::new();
    if has_any_jump {
        for (idx, block) in function.blocks.iter().enumerate() {
            block_idx_by_id.insert(block.id.0, idx);
        }
        for block in &function.blocks {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&target_idx) = block_idx_by_id.get(succ.block.0) {
                    pred_count[target_idx] += 1;
                }
            }
        }
        for (pred_idx, block) in function.blocks.iter().enumerate() {
            if let SelectedTerminator::Jump {
                instruction: jump_inst,
                successor,
            } = &block.terminator
                && !jump_inst.kind.is_call_or_barrier()
                && let Some(&target_idx) = block_idx_by_id.get(successor.block.0)
                && target_idx != 0
                && target_idx != pred_idx
                && pred_count[target_idx] == 1
            {
                single_pred_jump[target_idx] = Some(pred_idx);
                has_any_single_pred_jump = true;
            }
        }
    }
    let mut visit_order: Vec<usize> = Vec::with_capacity(block_count);
    if has_any_single_pred_jump && block_count > 0 {
        let mut visited: Vec<bool> = vec![false; block_count];
        let mut queue: Vec<usize> = Vec::with_capacity(block_count);
        visited[0] = true;
        queue.push(0);
        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            visit_order.push(cur);
            for succ in terminator_successors(&function.blocks[cur].terminator) {
                if let Some(&next) = block_idx_by_id.get(succ.block.0)
                    && !visited[next]
                {
                    visited[next] = true;
                    queue.push(next);
                }
            }
        }
        for (idx, &was_visited) in visited.iter().enumerate() {
            if !was_visited {
                visit_order.push(idx);
            }
        }
    } else {
        visit_order.extend(0..block_count);
    }
    let mut exit_stores32: Vec<Vec<((LocalStorageSlotId, u32), SplitStore32Val)>> =
        if has_any_single_pred_jump {
            vec![Vec::new(); block_count]
        } else {
            Vec::new()
        };
    let mut is_jump_target_with_single_pred: Vec<bool> = if has_any_single_pred_jump {
        vec![false; block_count]
    } else {
        Vec::new()
    };
    if has_any_single_pred_jump {
        for (target_idx, pred_opt) in single_pred_jump.iter().enumerate() {
            if pred_opt.is_some() {
                is_jump_target_with_single_pred[target_idx] = true;
            }
        }
    }
    let mut stores32: FlatMap<(LocalStorageSlotId, u32), SplitStore32Val> = FlatMap::new();
    let mut stores64_vec: FlatMap<(LocalStorageSlotId, u32), StoredVec64> = FlatMap::new();
    let mut edge_defs: StampSet = StampSet::new();
    for block_idx in visit_order {
        if has_settlements && settled_blocks.contains(function.blocks[block_idx].id.0) {
            continue;
        }
        stores32.clear();
        stores64_vec.clear();
        if has_any_single_pred_jump && let Some(pred_idx) = single_pred_jump[block_idx] {
            let carried = std::mem::take(&mut exit_stores32[pred_idx]);
            if !carried.is_empty() {
                edge_defs.clear();
                let mut has_edge_defs = false;
                if let SelectedTerminator::Jump { successor, .. } =
                    &function.blocks[pred_idx].terminator
                {
                    successor_registers(successor, |role, r| {
                        if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                            edge_defs.insert(r.0);
                            has_edge_defs = true;
                        }
                    });
                }
                for (key, val) in carried {
                    let keep = match val {
                        SplitStore32Val::Zero => true,
                        SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                            !is_multi_def(r) && !(has_edge_defs && edge_defs.contains(r.0))
                        }
                    };
                    if keep {
                        stores32.insert(key, val);
                    }
                }
            }
        }
        let block = &mut function.blocks[block_idx];
        let mut out: Vec<SelectedInstruction> = Vec::with_capacity(block.instructions.len());

        let mut iter = std::mem::take(&mut block.instructions).into_iter();
        while let Some(inst) = iter.next() {
            // 0. Forward `Store { byte_size: 4 }` / `Store32Frame` directly into
            //    a matching same-block `Load32` / `Load32Frame` on a non-escaping
            //    local slot (eliminating 4-byte stack STLF stalls such as
            //    `PackedReduceIntReg` -> `Store32` -> `Load32`).
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
            )]
            let load32_target = match inst.kind {
                SelectedInstructionKind::Load32 { byte_offset }
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.operands[1].class == gpr64_class
                        && !inst.operands[1].early_clobber =>
                {
                    frame_ptr.get(inst.operands[0].virtual_register.0).and_then(
                        |&(slot, base_off)| {
                            Some((
                                slot,
                                base_off.checked_add(byte_offset)?,
                                inst.operands[1].virtual_register,
                            ))
                        },
                    )
                }
                SelectedInstructionKind::Load32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[0].class == gpr64_class
                    && !inst.operands[0].early_clobber =>
                {
                    Some((slot, byte_offset, inst.operands[0].virtual_register))
                }
                _ => None,
            };
            if let Some((slot, off, dst)) = load32_target
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.edges.is_empty()
                && !obligation_read_insts.contains(inst.id.0)
                && !escaped_local.contains(&slot)
                && let Some(&stored) = stores32.get(&(slot, off))
            {
                match stored {
                    SplitStore32Val::Gpr(g_val)
                        if gpr_combine_ok
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[copy_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ZeroExtendU32,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[g_val, dst]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    SplitStore32Val::Zero
                        if let Some(zero_row) = mat_row
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[zero_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(zero_row, &[dst]).into(),
                            implicit_uses: (zero_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (zero_row.implicit_defs.as_slice()).into(),
                            clobbers: (zero_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    SplitStore32Val::Xmm(x_val)
                        if let Some((f2b_key, f2b_row)) = vec_to_gpr32
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[f2b_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::Float32ToBits,
                            constraint: f2b_key,
                            operands: make_operands(f2b_row, &[x_val, dst]).into(),
                            implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                            clobbers: (f2b_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    SplitStore32Val::Xmm(x_val)
                        if gpr_combine_ok
                            && let Some((f2b_kind, f2b_key, f2b_row)) = vec_to_gpr64
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[f2b_row, copy_row],
                            ) =>
                    {
                        let raw_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let raw_reg = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: raw_reg,
                            scalar_type: u64_ty,
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: raw_id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: raw_id,
                            kind: f2b_kind,
                            constraint: f2b_key,
                            operands: make_operands(f2b_row, &[x_val, raw_reg]).into(),
                            implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                            clobbers: (f2b_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ZeroExtendU32,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[raw_reg, dst]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    SplitStore32Val::Gpr(_) | SplitStore32Val::Xmm(_) | SplitStore32Val::Zero => {}
                }
            }

            // 1. Check `Load64 { byte_offset }` / `Load64Frame { slot, byte_offset }`
            //    against two adjacent 32-bit halves (including zero-init halves).
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
            )]
            let load64_target = match inst.kind {
                SelectedInstructionKind::Load64 { byte_offset }
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.operands[1].class == gpr64_class
                        && !inst.operands[1].early_clobber =>
                {
                    frame_ptr.get(inst.operands[0].virtual_register.0).and_then(
                        |&(slot, base_off)| {
                            Some((
                                slot,
                                base_off.checked_add(byte_offset)?,
                                inst.operands[1].virtual_register,
                            ))
                        },
                    )
                }
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[0].class == gpr64_class
                    && !inst.operands[0].early_clobber =>
                {
                    Some((slot, byte_offset, inst.operands[0].virtual_register))
                }
                _ => None,
            };
            if let Some((slot, off, dst)) = load64_target
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.edges.is_empty()
                && !obligation_read_insts.contains(inst.id.0)
                && !escaped_local.contains(&slot)
            {
                // 1a. Forward `PackedStore64` / `PackedStore128` directly into `Load64`
                //     via `Float64ToBits` (low 64b) or `PackedHighToGpr64` (high 64b).
                if let Some(&vec_val) = stores64_vec.get(&(slot, off)) {
                    let direct_move = match vec_val {
                        StoredVec64::Low(v_src) => {
                            vec_to_gpr64.map(|(kind, k, r)| (kind, k, r, v_src))
                        }
                        StoredVec64::High(v_src) => vec_hi_to_gpr64.map(|(k, r)| {
                            (SelectedInstructionKind::PackedHighToGpr64, k, r, v_src)
                        }),
                    };
                    if let Some((kind, move_key, move_row, v_src)) = direct_move
                        && replacement_units_dead_after(
                            iter.as_slice(),
                            &block.terminator,
                            &inst,
                            &[move_row],
                        )
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind,
                            constraint: move_key,
                            operands: make_operands(move_row, &[v_src, dst]).into(),
                            implicit_uses: (move_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (move_row.implicit_defs.as_slice()).into(),
                            clobbers: (move_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                }
            }
            if let Some((slot, off, dst)) = load64_target
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.edges.is_empty()
                && !obligation_read_insts.contains(inst.id.0)
                && !escaped_local.contains(&slot)
                && let Some(off_hi) = off.checked_add(4)
                && let (Some(&lo), Some(&hi)) =
                    (stores32.get(&(slot, off)), stores32.get(&(slot, off_hi)))
            {
                match (lo, hi) {
                    (SplitStore32Val::Zero, SplitStore32Val::Zero)
                        if let Some(zero_row) = mat_row
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[zero_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(zero_row, &[dst]).into(),
                            implicit_uses: (zero_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (zero_row.implicit_defs.as_slice()).into(),
                            clobbers: (zero_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    (SplitStore32Val::Gpr(g_lo), SplitStore32Val::Zero)
                        if gpr_combine_ok
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[copy_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ZeroExtendU32,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[g_lo, dst]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    (SplitStore32Val::Zero, SplitStore32Val::Gpr(g_hi))
                        if gpr_combine_ok
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[ext_row],
                            ) =>
                    {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 32 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(ext_row, &[g_hi, dst]).into(),
                            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
                            clobbers: (ext_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    (SplitStore32Val::Xmm(x_lo), SplitStore32Val::Xmm(x_hi))
                        if let Some((shuf_key, shuf_row, f2b_kind, f2b_key, f2b_row)) =
                            xmm_combine
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[shuf_row, f2b_row],
                            ) =>
                    {
                        let shuf_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let v_pair = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: v_pair,
                            scalar_type: packed_vector_scalar_type(),
                            class: vec128_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: shuf_id,
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: shuf_id,
                            kind: SelectedInstructionKind::PackedShuffleI16x8Reg {
                                lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                            },
                            constraint: shuf_key,
                            operands: make_operands(shuf_row, &[x_lo, x_hi, v_pair]).into(),
                            implicit_uses: (shuf_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (shuf_row.implicit_defs.as_slice()).into(),
                            clobbers: (shuf_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: f2b_kind,
                            constraint: f2b_key,
                            operands: make_operands(f2b_row, &[v_pair, dst]).into(),
                            implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                            clobbers: (f2b_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    (SplitStore32Val::Gpr(g_lo), SplitStore32Val::Gpr(g_hi))
                        if gpr_combine_ok
                            && replacement_units_dead_after(
                                iter.as_slice(),
                                &block.terminator,
                                &inst,
                                &[copy_row, ext_row, or_row],
                            ) =>
                    {
                        let zext_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let t_lo = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: t_lo,
                            scalar_type: u64_ty,
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: zext_id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: zext_id,
                            kind: SelectedInstructionKind::ZeroExtendU32,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[g_lo, t_lo]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        let shl_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let t_hi = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: t_hi,
                            scalar_type: u64_ty,
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: shl_id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: shl_id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 32 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(ext_row, &[g_hi, t_hi]).into(),
                            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
                            clobbers: (ext_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::BitwiseOrI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(or_row, &[t_lo, t_hi, dst]).into(),
                            implicit_uses: (or_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (or_row.implicit_defs.as_slice()).into(),
                            clobbers: (or_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        on_delete_mem(inst.id);
                        if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                            forwarded_slots.push(slot);
                        }
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != dst,
                            SplitStore32Val::Zero => true,
                        });
                        continue;
                    }
                    (SplitStore32Val::Xmm(_), _)
                    | (_, SplitStore32Val::Xmm(_))
                    | (SplitStore32Val::Zero, _)
                    | (_, SplitStore32Val::Zero)
                    | (SplitStore32Val::Gpr(_), SplitStore32Val::Gpr(_)) => {}
                }
            }

            // 2. Update tracked 32-bit local stores on memory writes and register defs.
            if let Some((true, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(&(slot, base_off)) = inst
                    .operands
                    .first()
                    .and_then(|o| frame_ptr.get(o.virtual_register.0))
                {
                    if let Some(off) = base_off.checked_add(byte_offset) {
                        stores32.retain(|&(s, s_off), _| {
                            s != slot || !ranges_overlap(s_off, 4, off, width as u32)
                        });
                        stores64_vec.retain(|&(s, s_off), _| {
                            s != slot || !ranges_overlap(s_off, 8, off, width as u32)
                        });
                        if !escaped_local.contains(&slot)
                            && inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[1].fixed_view.is_none()
                        {
                            let val_reg = inst.operands[1].virtual_register;
                            if !is_multi_def(val_reg) {
                                #[allow(clippy::wildcard_enum_match_arm)]
                                // Only 32-bit GPR and XMM pointer stores populate stores32/stores64_vec; overlapping writes were already invalidated above.
                                match inst.kind {
                                    SelectedInstructionKind::Store { byte_size: 4, .. }
                                        if inst.operands[1].class == gpr64_class =>
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Gpr(val_reg));
                                    }
                                    SelectedInstructionKind::PackedStore32 { .. }
                                        if inst.operands[1].class == vec128_class =>
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Xmm(val_reg));
                                    }
                                    SelectedInstructionKind::PackedStore64 { .. }
                                        if inst.operands[1].class == vec128_class =>
                                    {
                                        stores64_vec.insert((slot, off), StoredVec64::Low(val_reg));
                                    }
                                    SelectedInstructionKind::Store { byte_size: 8, .. }
                                        if has_zero_init && zero_gpr_vregs.contains(val_reg.0) =>
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Zero);
                                        if let Some(off_hi) = off.checked_add(4) {
                                            stores32.insert((slot, off_hi), SplitStore32Val::Zero);
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore128 { .. } => {
                                        if inst.operands[1].class == vec128_class {
                                            stores64_vec
                                                .insert((slot, off), StoredVec64::Low(val_reg));
                                            if let Some(off_hi) = off.checked_add(8) {
                                                stores64_vec.insert(
                                                    (slot, off_hi),
                                                    StoredVec64::High(val_reg),
                                                );
                                            }
                                        }
                                        if has_zero_init && zero_vec_vregs.contains(val_reg.0) {
                                            for delta in [0u32, 4, 8, 12] {
                                                if let Some(half_off) = off.checked_add(delta) {
                                                    stores32.insert(
                                                        (slot, half_off),
                                                        SplitStore32Val::Zero,
                                                    );
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    } else {
                        stores32.retain(|&(s, _), _| s != slot);
                        stores64_vec.retain(|&(s, _), _| s != slot);
                    }
                } else if !edge_only_escaped.is_empty() {
                    stores32.retain(|&(s, _), _| !edge_only_escaped.contains(&s));
                }
            } else if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } = inst.kind
            {
                stores32.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 4, byte_offset, 8)
                });
                stores64_vec.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 8, byte_offset, 8)
                });
                if has_zero_init
                    && !escaped_local.contains(&slot)
                    && inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && zero_gpr_vregs.contains(inst.operands[0].virtual_register.0)
                {
                    stores32.insert((slot, byte_offset), SplitStore32Val::Zero);
                    if let Some(off_hi) = byte_offset.checked_add(4) {
                        stores32.insert((slot, off_hi), SplitStore32Val::Zero);
                    }
                }
            } else if let SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } = inst.kind
            {
                stores32.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 4, byte_offset, 4)
                });
                stores64_vec.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 8, byte_offset, 4)
                });
                if !escaped_local.contains(&slot)
                    && inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].class == gpr64_class
                    && !is_multi_def(inst.operands[0].virtual_register)
                {
                    stores32.insert(
                        (slot, byte_offset),
                        SplitStore32Val::Gpr(inst.operands[0].virtual_register),
                    );
                }
            } else if let SelectedInstructionKind::PackedStore128Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } = inst.kind
            {
                stores32.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 4, byte_offset, 16)
                });
                stores64_vec.retain(|&(s, s_off), _| {
                    s != slot || !ranges_overlap(s_off, 8, byte_offset, 16)
                });
                if has_zero_init
                    && !escaped_local.contains(&slot)
                    && inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && zero_vec_vregs.contains(inst.operands[0].virtual_register.0)
                {
                    for delta in [0u32, 4, 8, 12] {
                        if let Some(half_off) = byte_offset.checked_add(delta) {
                            stores32.insert((slot, half_off), SplitStore32Val::Zero);
                        }
                    }
                }
                if !escaped_local.contains(&slot)
                    && inst.operands.len() == 1
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].class == vec128_class
                    && !is_multi_def(inst.operands[0].virtual_register)
                {
                    let val_reg = inst.operands[0].virtual_register;
                    stores64_vec.insert((slot, byte_offset), StoredVec64::Low(val_reg));
                    if let Some(off_hi) = byte_offset.checked_add(8) {
                        stores64_vec.insert((slot, off_hi), StoredVec64::High(val_reg));
                    }
                }
            } else if let Some(FrameStorageSlotId::Local(slot)) = inst.kind.writes_frame_slot() {
                stores32.retain(|&(s, _), _| s != slot);
                stores64_vec.retain(|&(s, _), _| s != slot);
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::CopyBytes
                    | SelectedInstructionKind::VectorCopyBytes
                    | SelectedInstructionKind::ZeroBytes
                    | SelectedInstructionKind::VectorZeroBytes
            ) {
                let dst_idx = usize::from(matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyBytes | SelectedInstructionKind::VectorCopyBytes
                ));
                if let Some(&(slot, _)) = inst
                    .operands
                    .get(dst_idx)
                    .and_then(|o| frame_ptr.get(o.virtual_register.0))
                {
                    stores32.retain(|&(s, _), _| s != slot);
                    stores64_vec.retain(|&(s, _), _| s != slot);
                }
            } else if let Some(spec) = packed_op_spec(&inst.kind) {
                if let Some(&(slot, _)) = inst
                    .operands
                    .get(spec.in_count)
                    .and_then(|o| frame_ptr.get(o.virtual_register.0))
                {
                    stores32.retain(|&(s, _), _| s != slot);
                    stores64_vec.retain(|&(s, _), _| s != slot);
                }
            } else if register_op_purity(&inst.kind).is_none()
                && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
            {
                stores32.clear();
                stores64_vec.clear();
            }

            // Invalidate any stored value whose virtual register is redefined.
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let def_reg = op.virtual_register;
                    stores32.retain(|_, v| match *v {
                        SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != def_reg,
                        SplitStore32Val::Zero => true,
                    });
                    stores64_vec.retain(|_, v| match *v {
                        StoredVec64::Low(r) | StoredVec64::High(r) => r != def_reg,
                    });
                }
            }
            out.push(inst);
        }

        block.instructions = out;
        if has_any_single_pred_jump
            && !stores32.is_empty()
            && let SelectedTerminator::Jump { successor, .. } = &block.terminator
            && let Some(&target_idx) = block_idx_by_id.get(successor.block.0)
            && is_jump_target_with_single_pred[target_idx]
            && single_pred_jump[target_idx] == Some(block_idx)
        {
            exit_stores32[block_idx] = stores32.iter().map(|(&k, &v)| (k, v)).collect();
        }
    }
    function.virtual_registers.extend(added_vregs);
    forwarded_slots
}

fn eval_select_condition(
    cond: selected_instructions::SelectI64Condition,
    lhs: u64,
    rhs: u64,
) -> bool {
    use selected_instructions::SelectI64Condition as C;
    match cond {
        C::Equal => lhs == rhs,
        C::NotEqual => lhs != rhs,
        C::U64LessThan => lhs < rhs,
        C::I64LessThan => (lhs as i64) < (rhs as i64),
        C::U64GreaterOrEqual => lhs >= rhs,
        C::I64GreaterOrEqual => (lhs as i64) >= (rhs as i64),
        C::U64LessOrEqual => lhs <= rhs,
        C::I64LessOrEqual => (lhs as i64) <= (rhs as i64),
        C::U64GreaterThan => lhs > rhs,
        C::I64GreaterThan => (lhs as i64) > (rhs as i64),
    }
}

/// Fold constant comparisons feeding `SelectI64`, `MaterializeBoolean*`, or
/// conditional branch terminators (as well as `BranchIfZeroI64`/`BranchIfNonZeroI64`
/// on known constants), replacing decided conditional branches with unconditional
/// `Jump`s and pruning blocks that become unreachable from `entry_block`.
///
/// When `preserve_calls` is true (under `SelectedPackedVectorPromotion`, whose
/// structural postcondition requires `calls_and_entry_unchanged`), any branch fold
/// that would make a call-containing block (or a block ordered before `entry_block`)
/// unreachable from `entry_block` is skipped so neither calls nor `entry_block` can
/// change.
fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    by_id: &StampMap<usize>,
    block_id: SelectedBlockId,
) -> Option<usize> {
    if blocks_sorted {
        let candidate = block_id.0 as usize;
        if blocks
            .get(candidate)
            .is_some_and(|block| block.id == block_id)
        {
            return Some(candidate);
        }
        let mut lo = 0usize;
        let mut hi = blocks.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match blocks[mid].id.cmp(&block_id) {
                std::cmp::Ordering::Equal => return Some(mid),
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
            }
        }
        None
    } else {
        by_id.get(block_id.0).copied()
    }
}

fn all_protected_reachable_after_fold(
    blocks: &selected_instructions::SelectedBlocks,
    entry_block: SelectedBlockId,
    folded_idx: usize,
    live_target: SelectedBlockId,
    protected_blocks: &[usize],
) -> bool {
    if protected_blocks.is_empty() {
        return true;
    }
    let blocks_sorted = blocks.iter().is_sorted_by_key(|block| block.id);
    let mut by_id: StampMap<usize> = StampMap::new();
    if !blocks_sorted {
        for (block_index, block) in blocks.iter().enumerate() {
            by_id.insert(block.id.0, block_index);
        }
    }
    let Some(entry_idx) = lookup_block_pos(blocks, blocks_sorted, &by_id, entry_block) else {
        return false;
    };
    let mut reachable = vec![false; blocks.len()];
    let mut stack = vec![entry_idx];
    reachable[entry_idx] = true;
    while let Some(block_index) = stack.pop() {
        if block_index == folded_idx {
            if let Some(next) = lookup_block_pos(blocks, blocks_sorted, &by_id, live_target)
                && !reachable[next]
            {
                reachable[next] = true;
                stack.push(next);
            }
        } else {
            for succ in terminator_successors(&blocks[block_index].terminator) {
                if let Some(next) = lookup_block_pos(blocks, blocks_sorted, &by_id, succ.block)
                    && !reachable[next]
                {
                    reachable[next] = true;
                    stack.push(next);
                }
            }
        }
    }
    protected_blocks.iter().all(|&p| reachable[p])
}

pub(crate) fn fold_constant_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    preserve_calls: bool,
) -> bool {
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if !jump_row.operands.is_empty() {
        return false;
    }
    let copy_row = environment.constraint(keys.copy_i64).filter(|r| {
        r.operands.len() == 2
            && r.implicit_uses.is_empty()
            && r.implicit_defs.is_empty()
            && r.clobbers.is_empty()
            && r.operands
                .iter()
                .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
    });
    let mat_row = environment.constraint(keys.materialize_i64).filter(|r| {
        r.operands.len() == 1
            && r.implicit_uses.is_empty()
            && r.implicit_defs.is_empty()
            && r.clobbers.is_empty()
            && r.operands
                .iter()
                .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
    });

    // Early-exit when no `MaterializeI64` or foldable consumer exists.
    let mut has_materialize = false;
    let mut has_fold_consumer = false;
    for block in &function.blocks {
        if !has_fold_consumer
            && matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            )
        {
            has_fold_consumer = true;
        }
        for inst in &block.instructions {
            if !has_materialize
                && matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
            {
                has_materialize = true;
            }
            if !has_fold_consumer
                && (matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                    || selected_instructions::SelectI64Condition::from_materialize_boolean(
                        inst.kind,
                    )
                    .is_some())
            {
                has_fold_consumer = true;
            }
            if has_materialize && has_fold_consumer {
                break;
            }
        }
        if has_materialize && has_fold_consumer {
            break;
        }
    }
    if !has_materialize || !has_fold_consumer {
        return false;
    }

    // Exclude any register defined at entry, pinned to a fixed view, or defined
    // on any successor edge from global single-def constant tracking.
    let mut non_global_const: StampSet = StampSet::new();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            non_global_const.insert(reg.id.0);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, r| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    non_global_const.insert(r.0);
                }
            });
        }
    }
    let is_non_global_const =
        |v: VirtualRegisterId| is_multi_def(v) || non_global_const.contains(v.0);

    let mut global_consts: StampMap<u64> = StampMap::new();
    let mut has_global_const = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && !is_non_global_const(inst.operands[0].virtual_register)
                && let Some(c) = integer_value_to_u64(value)
            {
                global_consts.insert(inst.operands[0].virtual_register.0, c);
                has_global_const = true;
            }
        }
    }
    // One propagation pass over single-def CopyI64 chains.
    if has_global_const {
        for _ in 0..2 {
            let mut added = false;
            for block in &function.blocks {
                for inst in &block.instructions {
                    if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                        && inst.operands.len() == 2
                        && !is_non_global_const(inst.operands[1].virtual_register)
                        && !global_consts.contains_key(inst.operands[1].virtual_register.0)
                        && let Some(&c) = global_consts.get(inst.operands[0].virtual_register.0)
                    {
                        global_consts.insert(inst.operands[1].virtual_register.0, c);
                        added = true;
                    }
                }
            }
            if !added {
                break;
            }
        }
    }

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }

    let use_counts = collect_vreg_use_counts(function);
    let mut protected_origin_insts: StampSet = StampSet::new();
    for r in &function.virtual_registers {
        if !use_counts.contains_key(r.id.0) {
            continue;
        }
        match r.origin {
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                protected_origin_insts.insert(instruction.0);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {}
        }
    }
    let settlements: Vec<(SelectedBlockId, usize)> = function
        .boundary_settlements
        .iter()
        .map(|s| (s.block, s.instruction_index as usize))
        .collect();

    let protected_blocks: Vec<usize> = if preserve_calls {
        function
            .blocks
            .iter()
            .enumerate()
            .filter_map(|(i, b)| {
                let has_call = block_instructions(b).any(|inst| inst.kind.call_target().is_some());
                (has_call || b.id.0 < function.entry_block.0).then_some(i)
            })
            .collect()
    } else {
        Vec::new()
    };

    let mut changed = false;
    let mut any_branch_folded = false;
    let mut local_consts: StampMap<u64> = StampMap::new();

    for block_idx in 0..function.blocks.len() {
        let pending_fold = {
            let block = &mut function.blocks[block_idx];
            local_consts.clear();
            let mut last_const_cmp: Option<(usize, u64, u64)> = None;
            let mut cmp_has_remaining_reader = false;

            for idx in 0..block.instructions.len() {
                let lookup = |v: VirtualRegisterId, local: &StampMap<u64>| -> Option<u64> {
                    local
                        .get(v.0)
                        .copied()
                        .or_else(|| global_consts.get(v.0).copied())
                };

                let inst = &mut block.instructions[idx];
                // First, if flags are currently known from a constant compare and this
                // instruction reads flags, fold SelectI64 or MaterializeBoolean* in place.
                if let Some((_, lhs, rhs)) = last_const_cmp
                    && !inst.implicit_uses.is_empty()
                {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Any flag reader other than foldable SelectI64/MaterializeBoolean keeps the compare live.
                    match inst.kind {
                        SelectedInstructionKind::SelectI64 { condition }
                            if inst.operands.len() == 3
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()
                                && inst
                                    .operands
                                    .iter()
                                    .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                                && copy_row.is_some_and(|row| {
                                    inst.operands[0].class == row.operands[0].class
                                        && inst.operands[1].class == row.operands[0].class
                                        && inst.operands[2].class == row.operands[1].class
                                }) =>
                        {
                            let row = copy_row.unwrap();
                            let chosen = if eval_select_condition(condition, lhs, rhs) {
                                inst.operands[0].virtual_register
                            } else {
                                inst.operands[1].virtual_register
                            };
                            let dst = inst.operands[2].virtual_register;
                            inst.kind = SelectedInstructionKind::CopyI64;
                            inst.constraint = keys.copy_i64;
                            inst.operands = make_operands(row, &[chosen, dst]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                            if let Some(c) = lookup(chosen, &local_consts) {
                                local_consts.insert(dst.0, c);
                            } else {
                                local_consts.remove(dst.0);
                            }
                            changed = true;
                            continue;
                        }
                        kind if selected_instructions::SelectI64Condition::from_materialize_boolean(
                            kind,
                        )
                        .is_some()
                            && inst.operands.len() == 1
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && mat_row.is_some_and(|row| {
                                inst.operands[0].class == row.operands[0].class
                            }) =>
                        {
                            let cond =
                            selected_instructions::SelectI64Condition::from_materialize_boolean(
                                kind,
                            )
                            .unwrap();
                            let row = mat_row.unwrap();
                            let val = u64::from(eval_select_condition(cond, lhs, rhs));
                            let dst = inst.operands[0].virtual_register;
                            inst.kind = SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(u128::from(val)),
                            };
                            inst.constraint = keys.materialize_i64;
                            inst.operands = make_operands(row, &[dst]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                            local_consts.insert(dst.0, val);
                            changed = true;
                            continue;
                        }
                        _ => {
                            cmp_has_remaining_reader = true;
                        }
                    }
                }

                // Track constant comparisons and flag clobbers.
                #[allow(clippy::wildcard_enum_match_arm)]
                // Any non-compare instruction invalidates last_const_cmp if it writes flags or clobbers units.
                match inst.kind {
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let l = lookup(inst.operands[0].virtual_register, &local_consts);
                        let r = lookup(inst.operands[1].virtual_register, &local_consts);
                        if let (Some(l), Some(r)) = (l, r) {
                            last_const_cmp = Some((idx, l, r));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
                    }
                    SelectedInstructionKind::CompareI64Immediate { immediate }
                        if inst.operands.len() == 1 =>
                    {
                        let l = lookup(inst.operands[0].virtual_register, &local_consts);
                        let r = integer_value_to_u64(immediate);
                        if let (Some(l), Some(r)) = (l, r) {
                            last_const_cmp = Some((idx, l, r));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
                    }
                    SelectedInstructionKind::CompareI64Zero if inst.operands.len() == 1 => {
                        if let Some(l) = lookup(inst.operands[0].virtual_register, &local_consts) {
                            last_const_cmp = Some((idx, l, 0));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
                    }
                    _ => {
                        if !inst.implicit_defs.is_empty() || !inst.clobbers.is_empty() {
                            last_const_cmp = None;
                        }
                    }
                }

                // Track local constant definitions / invalidations.
                #[allow(clippy::wildcard_enum_match_arm)]
                // Non-constant-producing instructions conservatively invalidate all defined operands in local_consts.
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if let Some(c) = integer_value_to_u64(value) {
                            local_consts.insert(dst.0, c);
                        } else {
                            local_consts.remove(dst.0);
                        }
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(c) = lookup(src, &local_consts) {
                            local_consts.insert(dst.0, c);
                        } else {
                            local_consts.remove(dst.0);
                        }
                    }
                    _ => {
                        for op in &inst.operands {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                local_consts.remove(op.virtual_register.0);
                            }
                        }
                    }
                }
            }

            // Check if the block terminator is a conditional branch whose decision is known.
            let decision: Option<(bool, Option<usize>)> = match &block.terminator {
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let v = instruction.operands[0].virtual_register;
                    local_consts
                        .get(v.0)
                        .copied()
                        .or_else(|| global_consts.get(v.0).copied())
                        .map(|c| (c != 0, None))
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let v = instruction.operands[0].virtual_register;
                    local_consts
                        .get(v.0)
                        .copied()
                        .or_else(|| global_consts.get(v.0).copied())
                        .map(|c| (c == 0, None))
                }
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l != r, Some(idx)))
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l == r, Some(idx)))
                }
                SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l < r, Some(idx)))
                }
                SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| ((l as i64) < (r as i64), Some(idx)))
                }
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l >= r, Some(idx)))
                }
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| ((l as i64) >= (r as i64), Some(idx)))
                }
                SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l <= r, Some(idx)))
                }
                SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(idx, l, r)| (l > r, Some(idx)))
                }
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => None,
            };

            decision.and_then(|(take_first, cmp_idx_opt)| {
                let target_info = match &block.terminator {
                    SelectedTerminator::ConditionalBranch {
                        instruction,
                        when_nonzero,
                        when_zero,
                    } => Some((
                        instruction,
                        if take_first { when_nonzero } else { when_zero },
                        if take_first { when_zero } else { when_nonzero },
                    )),
                    SelectedTerminator::ConditionalBranchZero {
                        instruction,
                        when_zero,
                        when_nonzero,
                    } => Some((
                        instruction,
                        if take_first { when_zero } else { when_nonzero },
                        if take_first { when_nonzero } else { when_zero },
                    )),
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                    }
                    | SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                    } => Some((
                        instruction,
                        if take_first { when_less } else { when_not_less },
                        if take_first { when_not_less } else { when_less },
                    )),
                    SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction,
                        when_not_less,
                        when_less,
                    }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                        instruction,
                        when_not_less,
                        when_less,
                    } => Some((
                        instruction,
                        if take_first { when_not_less } else { when_less },
                        if take_first { when_less } else { when_not_less },
                    )),
                    SelectedTerminator::ConditionalBranchU64LessOrEqual {
                        instruction,
                        when_less_or_equal,
                        when_greater,
                    } => Some((
                        instruction,
                        if take_first {
                            when_less_or_equal
                        } else {
                            when_greater
                        },
                        if take_first {
                            when_greater
                        } else {
                            when_less_or_equal
                        },
                    )),
                    SelectedTerminator::ConditionalBranchU64GreaterThan {
                        instruction,
                        when_greater,
                        when_less_or_equal,
                    } => Some((
                        instruction,
                        if take_first {
                            when_greater
                        } else {
                            when_less_or_equal
                        },
                        if take_first {
                            when_less_or_equal
                        } else {
                            when_greater
                        },
                    )),
                    SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. }
                    | SelectedTerminator::Jump { .. }
                    | SelectedTerminator::Return { .. }
                    | SelectedTerminator::TailCall { .. } => None,
                };
                target_info.and_then(|(term_inst, live_succ, dead_succ)| {
                    if live_succ.structural_case.is_some()
                        || dead_succ.structural_case.is_some()
                        || matches!(
                            live_succ.role,
                            SelectedSuccessorRole::CaseDispatchContinuation
                        )
                        || matches!(
                            dead_succ.role,
                            SelectedSuccessorRole::CaseDispatchContinuation
                        )
                    {
                        return None;
                    }
                    let jump_inst = SelectedInstruction {
                        id: term_inst.id,
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: term_inst.provenance.clone(),
                    };
                    let live_succ_owned = live_succ.clone();
                    let live_succ_reads_flags = flag_units.is_empty()
                        || flags_live_on_entry
                            .get(live_succ_owned.block.0 as usize)
                            .copied()
                            .unwrap_or(true);
                    let removable_cmp = cmp_idx_opt.filter(|&cmp_idx| {
                        let cmp_inst = &block.instructions[cmp_idx];
                        let work_barrier_between = !cmp_inst.provenance.work.is_empty()
                            && block.instructions[cmp_idx + 1..].iter().any(|mid| {
                                mid.kind.effect().may_trap
                                    || mid.kind.is_call_or_barrier()
                                    || mid.provenance.has_any_obligations()
                            });
                        !cmp_has_remaining_reader
                            && !live_succ_reads_flags
                            && !work_barrier_between
                            && !protected_origin_insts.contains(cmp_inst.id.0)
                            && (!has_mem_accesses || !mem_access_insts.contains(cmp_inst.id.0))
                            && cmp_inst
                                .operands
                                .iter()
                                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                            && cmp_inst.provenance.edges.is_empty()
                            && !cmp_inst.provenance.has_any_obligations()
                            && cmp_inst.provenance.work_settles_only_claimed_sites()
                            && jump_inst.provenance.work_settles_only_claimed_sites()
                            && (!matches!(
                                live_succ_owned.role,
                                SelectedSuccessorRole::OperationContinuation { .. }
                            ) || cmp_inst.provenance.work.is_empty())
                            && settlements
                                .iter()
                                .all(|&(blk, idx)| blk != block.id || idx < cmp_idx)
                    });
                    Some((jump_inst, live_succ_owned, removable_cmp))
                })
            })
        };

        let Some((mut jump_inst, live_succ_owned, removable_cmp)) = pending_fold else {
            continue;
        };
        if preserve_calls
            && !protected_blocks.is_empty()
            && !all_protected_reachable_after_fold(
                &function.blocks,
                function.entry_block,
                block_idx,
                live_succ_owned.block,
                &protected_blocks,
            )
        {
            continue;
        }
        let block = &mut function.blocks[block_idx];
        if let Some(cmp_idx) = removable_cmp {
            let removed_cmp = block.instructions.remove(cmp_idx);
            merge_provenance_into(&mut jump_inst.provenance, removed_cmp.provenance);
        }
        block.terminator = SelectedTerminator::Jump {
            instruction: jump_inst,
            successor: live_succ_owned,
        };
        changed = true;
        any_branch_folded = true;
    }

    if any_branch_folded {
        // Prune blocks now unreachable from `entry_block`.
        let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
        let mut by_id: StampMap<usize> = StampMap::new();
        if !blocks_sorted {
            for (block_index, block) in function.blocks.iter().enumerate() {
                by_id.insert(block.id.0, block_index);
            }
        }
        let mut reachable = vec![false; function.blocks.len()];
        if let Some(entry_idx) = lookup_block_pos(
            &function.blocks,
            blocks_sorted,
            &by_id,
            function.entry_block,
        ) {
            let mut stack = vec![entry_idx];
            reachable[entry_idx] = true;
            // Also preserve any block named by boundary_settlements (and its successors).
            for settlement in &function.boundary_settlements {
                if let Some(block_index) =
                    lookup_block_pos(&function.blocks, blocks_sorted, &by_id, settlement.block)
                    && !reachable[block_index]
                {
                    reachable[block_index] = true;
                    stack.push(block_index);
                }
            }
            while let Some(block_index) = stack.pop() {
                for succ in terminator_successors(&function.blocks[block_index].terminator) {
                    if let Some(next) =
                        lookup_block_pos(&function.blocks, blocks_sorted, &by_id, succ.block)
                        && !reachable[next]
                    {
                        reachable[next] = true;
                        stack.push(next);
                    }
                }
            }
            if reachable.iter().any(|&r| !r) {
                let mut dead_blocks: StampSet = StampSet::new();
                let mut dead_insts: StampSet = StampSet::new();
                let mut live_vregs: StampSet = StampSet::new();
                let mut live_outgoing_slots: Vec<selected_instructions::OutgoingArgumentSlotId> =
                    Vec::new();
                let mut dead_outgoing_slots: Vec<selected_instructions::OutgoingArgumentSlotId> =
                    Vec::new();
                let mut live_non_tail_call_insts: StampSet = StampSet::new();
                let mut has_live_non_tail_call = false;
                for (idx, block) in function.blocks.iter().enumerate() {
                    if reachable[idx] {
                        for inst in block_instructions(block) {
                            for op in &inst.operands {
                                live_vregs.insert(op.virtual_register.0);
                            }
                            if let Some(access) = inst.kind.frame_slot_access()
                                && let selected_instructions::FrameStorageSlotId::Outgoing(slot) =
                                    access.slot
                                && !live_outgoing_slots.contains(&slot)
                            {
                                live_outgoing_slots.push(slot);
                            }
                            if matches!(
                                inst.kind,
                                SelectedInstructionKind::CallScalar { .. }
                                    | SelectedInstructionKind::CallUnit { .. }
                                    | SelectedInstructionKind::CallAggregate { .. }
                                    | SelectedInstructionKind::InvokeNoNormal { .. }
                                    | SelectedInstructionKind::NormalizedForeignCall { .. }
                            ) {
                                live_non_tail_call_insts.insert(inst.id.0);
                                has_live_non_tail_call = true;
                            }
                        }
                        for succ in terminator_successors(&block.terminator) {
                            successor_registers(succ, |_, r| {
                                live_vregs.insert(r.0);
                            });
                        }
                    } else {
                        dead_blocks.insert(block.id.0);
                        for inst in block_instructions(block) {
                            dead_insts.insert(inst.id.0);
                            if let Some(access) = inst.kind.frame_slot_access()
                                && let selected_instructions::FrameStorageSlotId::Outgoing(slot) =
                                    access.slot
                                && !dead_outgoing_slots.contains(&slot)
                            {
                                dead_outgoing_slots.push(slot);
                            }
                        }
                    }
                }
                for reg in &function.virtual_registers {
                    if let VirtualRegisterOrigin::SpillAddress {
                        instruction,
                        register,
                    } = reg.origin
                        && !dead_insts.contains(instruction.0)
                    {
                        live_vregs.insert(register.0);
                    }
                }
                for slot in &function.local_storage_slots {
                    if let LocalStorageSlotId::Spill { register } = slot.id {
                        live_vregs.insert(register.0);
                    }
                }
                for access in &function.memory_accesses {
                    if !dead_insts.contains(access.instruction.0)
                        && let Some(register) =
                            super::strength_reduce::spill_register_of_memory_access(access.role)
                    {
                        live_vregs.insert(register.0);
                    }
                }
                let origin_escaped = function.virtual_registers.iter().any(|reg| {
                    live_vregs.contains(reg.id.0)
                        && match reg.origin {
                            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                                dead_blocks.contains(block.0)
                            }
                            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                            | VirtualRegisterOrigin::StructuralObservation {
                                instruction, ..
                            }
                            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                                dead_insts.contains(instruction.0)
                            }
                            VirtualRegisterOrigin::ActivationOwner
                            | VirtualRegisterOrigin::EntryParameter { .. }
                            | VirtualRegisterOrigin::StructuralParameter { .. } => false,
                        }
                });
                let drops_protected =
                    preserve_calls && protected_blocks.iter().any(|&p| !reachable[p]);
                // Frame layout rejects outgoing argument slots when no non-tail call survives.
                let outgoing_escaped = !live_outgoing_slots.is_empty() && !has_live_non_tail_call;
                if !origin_escaped && !drops_protected && !outgoing_escaped {
                    let kept: Vec<SelectedBlock> = function
                        .blocks
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| reachable[i])
                        .map(|(_, b)| b.clone())
                        .collect();
                    let calls_before = function.calls.len();
                    let foreign_before = function.normalized_foreign_calls.len();
                    function.blocks = SelectedBlocks::from(kept);
                    function
                        .calls
                        .retain(|c| !dead_insts.contains(c.instruction.0));
                    function
                        .normalized_foreign_calls
                        .retain(|f| !dead_insts.contains(f.instruction.0));
                    function
                        .memory_accesses
                        .retain(|a| !dead_insts.contains(a.instruction.0));
                    if (function.calls.len() != calls_before
                        || function.normalized_foreign_calls.len() != foreign_before)
                        && !function.outgoing_arguments.is_empty()
                    {
                        for access in &function.memory_accesses {
                            if let SelectedMemoryAccessRole::WriteOutgoing { slot }
                            | SelectedMemoryAccessRole::AddressOutgoing { slot } = access.role
                                && !live_outgoing_slots.contains(&slot)
                            {
                                live_outgoing_slots.push(slot);
                            }
                        }
                        let mut live_non_tail_sites: Vec<semantic_vocabulary::InvocationSite> =
                            Vec::new();
                        for call in &function.calls {
                            if !live_non_tail_call_insts.contains(call.instruction.0) {
                                continue;
                            }
                            let site = match call.owner {
                                target_vocabulary::CallSiteOwner::Operation(op)
                                | target_vocabulary::CallSiteOwner::Installation {
                                    operation: op,
                                    ..
                                } => semantic_vocabulary::InvocationSite::Operation(op),
                                target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                                    semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
                                }
                                target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
                                }
                                target_vocabulary::CallSiteOwner::CleanupAction {
                                    edge,
                                    action_ordinal,
                                } => semantic_vocabulary::InvocationSite::Cleanup {
                                    edge,
                                    action_ordinal,
                                },
                            };
                            if !live_non_tail_sites.contains(&site) {
                                live_non_tail_sites.push(site);
                            }
                        }
                        for foreign in &function.normalized_foreign_calls {
                            if !live_non_tail_sites.contains(&foreign.invocation_site) {
                                live_non_tail_sites.push(foreign.invocation_site);
                            }
                        }
                        function.outgoing_arguments.retain(|slot| {
                            live_outgoing_slots.contains(&slot.id)
                                || (!dead_outgoing_slots.contains(&slot.id)
                                    && live_non_tail_sites.contains(&slot.id.invocation_site))
                        });
                    }
                    function.virtual_registers.retain(|reg| match reg.origin {
                        VirtualRegisterOrigin::BlockParameter { block, .. } => {
                            !dead_blocks.contains(block.0)
                        }
                        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                            !dead_insts.contains(instruction.0)
                        }
                        VirtualRegisterOrigin::ActivationOwner
                        | VirtualRegisterOrigin::EntryParameter { .. }
                        | VirtualRegisterOrigin::StructuralParameter { .. } => true,
                    });
                }
            }
        }
    }

    changed
}

/// Eliminates redundant `SignExtendI{8,16,32}`, `ZeroExtendU{8,16,32}`,
/// low-bit `BitwiseAndI64{Immediate,Mask}`, and zero-shift `ExtractBitsU64`
pub(super) fn eliminate_redundant_extensions(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    proved_value_ranges: Option<crate::aegraph::EntryRanges<'_>>,
) -> bool {
    fold_known_widths(
        function,
        environment,
        keys,
        is_multi_def,
        proved_value_ranges,
        false,
    )
}

pub(super) fn fold_known_widths(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    proved_value_ranges: Option<crate::aegraph::EntryRanges<'_>>,
    fold_rotates: bool,
) -> bool {
    let Some(copy_row) = environment.constraint(keys.copy_i64) else {
        return false;
    };
    if copy_row.operands.len() != 2
        || !copy_row.implicit_uses.is_empty()
        || !copy_row.implicit_defs.is_empty()
        || !copy_row.clobbers.is_empty()
        || copy_row
            .operands
            .iter()
            .any(|o| o.tied_to.is_some() || o.fixed_view.is_some())
    {
        return false;
    }

    // Fast pre-scan: skip all tables and fixpoint rounds when no instruction
    // is a candidate for redundant extension, mask, or rotate folding.
    let has_fold_candidate = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::SignExtendI8
                | SelectedInstructionKind::SignExtendI16
                | SelectedInstructionKind::SignExtendI32
                | SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
                | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                | SelectedInstructionKind::ExtractBitsU64 { shift: 0, .. } => true,
                SelectedInstructionKind::BitwiseOrI64 => fold_rotates,
                _ => false,
            }
        })
    });
    if !has_fold_candidate {
        return false;
    }

    let mut non_global: StampSet = StampSet::new();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(
                reg.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. }
            )
        {
            non_global.insert(reg.id.0);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, r| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    non_global.insert(r.0);
                }
            });
        }
    }
    let is_non_global = |v: VirtualRegisterId| is_multi_def(v) || non_global.contains(v.0);

    let signed_bits_of_i64 = |v: i64| -> u8 {
        if v == 0 {
            1
        } else if v > 0 {
            ((64 - v.leading_zeros()) as u8 + 1).min(64)
        } else {
            ((64 - (!v).leading_zeros()) as u8 + 1).min(64)
        }
    };

    let derive_bits = |inst: &SelectedInstruction,
                       get_cb: &dyn Fn(VirtualRegisterId) -> Option<u8>,
                       get_sb: &dyn Fn(VirtualRegisterId) -> Option<u8>|
     -> Option<(VirtualRegisterId, Option<u8>, Option<u8>)> {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Bit-width transfer function only narrows known-width ops; other instructions return None (unknown width).
        match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                let dst = inst.operands[0].virtual_register;
                let v = integer_value_to_u64(value)?;
                let cb = (64 - v.leading_zeros()) as u8;
                let sb = signed_bits_of_i64(v as i64);
                Some((dst, Some(cb), Some(sb)))
            }
            SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                if inst.operands.len() == 1 =>
            {
                Some((inst.operands[0].virtual_register, Some(1), Some(2)))
            }
            SelectedInstructionKind::TrailingZerosU64
            | SelectedInstructionKind::LeadingZerosU64
            | SelectedInstructionKind::CountOnesU64
            | SelectedInstructionKind::Sse42CountOnesU64
                if inst.operands.len() == 2 =>
            {
                Some((inst.operands[1].virtual_register, Some(7), Some(8)))
            }
            SelectedInstructionKind::TrailingZerosU32
            | SelectedInstructionKind::LeadingZerosU32
                if inst.operands.len() == 2 =>
            {
                Some((inst.operands[1].virtual_register, Some(6), Some(7)))
            }
            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                Some((dst, get_cb(src), get_sb(src)))
            }
            SelectedInstructionKind::SelectI64 { .. } if inst.operands.len() == 3 => {
                let t = inst.operands[0].virtual_register;
                let f = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let cb = match (get_cb(t), get_cb(f)) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                let sb = match (get_sb(t), get_sb(f)) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                (cb.is_some() || sb.is_some()).then_some((dst, cb, sb))
            }
            SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load8Frame { .. } => {
                let dst = inst.operands.last()?.virtual_register;
                Some((dst, Some(8), Some(9)))
            }
            SelectedInstructionKind::Load8Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(8), Some(9)))
            }
            SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load16Frame { .. } => {
                let dst = inst.operands.last()?.virtual_register;
                Some((dst, Some(16), Some(17)))
            }
            SelectedInstructionKind::Load16Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(16), Some(17)))
            }
            SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::RotateRightI32Immediate { .. }
            | SelectedInstructionKind::SwapBytesU32
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Load32Frame { .. } => {
                let dst = inst.operands.last()?.virtual_register;
                Some((dst, Some(32), Some(33)))
            }
            SelectedInstructionKind::ExtendIntegerWord(extension) if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                let bits = extension.bits();
                if extension.is_signed() {
                    Some((dst, None, Some(bits)))
                } else {
                    Some((dst, Some(bits), Some((bits + 1).min(64))))
                }
            }
            SelectedInstructionKind::Load32Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(32), Some(33)))
            }
            SelectedInstructionKind::LoadIndexed {
                byte_size, signed, ..
            } if inst.operands.len() == 3 && matches!(byte_size, 1 | 2 | 4) => {
                let dst = inst.operands[2].virtual_register;
                let bits = byte_size * 8;
                if signed {
                    Some((dst, None, Some(bits)))
                } else {
                    Some((dst, Some(bits), Some(bits + 1)))
                }
            }
            SelectedInstructionKind::SignExtendI8 if inst.operands.len() == 2 => {
                Some((inst.operands[1].virtual_register, None, Some(8)))
            }
            SelectedInstructionKind::SignExtendI16 if inst.operands.len() == 2 => {
                Some((inst.operands[1].virtual_register, None, Some(16)))
            }
            SelectedInstructionKind::SignExtendI32 if inst.operands.len() == 2 => {
                Some((inst.operands[1].virtual_register, None, Some(32)))
            }
            SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                if inst.operands.len() == 2 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let mask_cb = (64 - mask.leading_zeros()) as u8;
                let cb = get_cb(src).map_or(mask_cb, |s| s.min(mask_cb));
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width }
                if inst.operands.len() == 2 && width <= 64 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let cb = get_cb(src).map_or(width, |s| s.min(width));
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let cb = match (get_cb(lhs), get_cb(rhs)) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                }?;
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseOrI64 | SelectedInstructionKind::BitwiseXorI64
                if inst.operands.len() == 3 =>
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let cb = get_cb(lhs)?.max(get_cb(rhs)?);
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseOrI64Immediate { mask }
            | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                if inst.operands.len() == 2 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let src_cb = get_cb(src)?;
                let m_cb = (64 - mask.leading_zeros()) as u8;
                let cb = src_cb.max(m_cb);
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::ExtractBitsU64 { shift, width }
                if inst.operands.len() == 2
                    && width >= 1
                    && u16::from(shift) + u16::from(width) <= 64 =>
            {
                let dst = inst.operands[1].virtual_register;
                Some((dst, Some(width), Some((width + 1).min(64))))
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let src_cb = get_cb(src)?;
                let cb = src_cb.checked_add(shift).filter(|&b| b <= 64)?;
                let sb = (cb < 64).then_some(cb + 1);
                Some((dst, Some(cb), sb))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let cb = get_cb(src).unwrap_or(64).saturating_sub(shift);
                Some((dst, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if let Some(cb) = get_cb(src)
                    && cb <= 63
                {
                    let new_cb = cb.saturating_sub(shift);
                    Some((dst, Some(new_cb), Some((new_cb + 1).min(64))))
                } else {
                    let sb = get_sb(src)?.saturating_sub(shift).max(1);
                    Some((dst, None, Some(sb)))
                }
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
                if inst.operands.len() == 3 =>
            {
                // One extra bit covers the carry of a sum or the sign of a
                // difference. Unsigned subtraction can wrap even for small inputs.
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let result_width = |a: u8, b: u8| a.max(b).checked_add(1).filter(|&n| n < 64);
                let sb = get_sb(lhs)
                    .zip(get_sb(rhs))
                    .and_then(|(a, b)| result_width(a, b));
                let cb = if matches!(
                    inst.kind,
                    SelectedInstructionKind::WrappingAddI64
                        | SelectedInstructionKind::ExactAddI64 { .. }
                ) {
                    get_cb(lhs)
                        .zip(get_cb(rhs))
                        .and_then(|(a, b)| result_width(a, b))
                } else {
                    None
                };
                (cb.is_some() || sb.is_some()).then_some((
                    inst.operands[2].virtual_register,
                    cb,
                    sb,
                ))
            }
            SelectedInstructionKind::WrappingAddI64Immediate { offset }
                if inst.operands.len() == 2 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let new_cb = if offset >= 0 {
                    get_cb(src).and_then(|cb| {
                        let off_cb = (64 - (offset as u64).leading_zeros()) as u8;
                        let sum_cb = cb.max(off_cb).saturating_add(1);
                        (sum_cb <= 64).then_some(sum_cb)
                    })
                } else {
                    None
                };
                let new_sb = get_sb(src).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(i64::from(offset));
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((dst, new_cb, new_sb))
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if inst.operands.len() == 2 => {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let new_cb = get_cb(src).and_then(|cb| {
                    let off_cb = (64 - u64::from(byte_offset).leading_zeros()) as u8;
                    let sum_cb = cb.max(off_cb).saturating_add(1);
                    (sum_cb <= 64).then_some(sum_cb)
                });
                let new_sb = get_sb(src).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(i64::from(byte_offset));
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((dst, new_cb, new_sb))
            }
            SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                if inst.operands.len() == 2 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let imm = i64::try_from(match immediate {
                    IntegerValue::Unsigned(v) => i128::try_from(v).ok()?,
                    IntegerValue::Signed(v) => v,
                })
                .ok()?;
                let new_cb = if imm >= 0 {
                    get_cb(src).and_then(|cb| {
                        let off_cb = (64 - (imm as u64).leading_zeros()) as u8;
                        let sum_cb = cb.max(off_cb).saturating_add(1);
                        (sum_cb <= 64).then_some(sum_cb)
                    })
                } else {
                    None
                };
                let new_sb = get_sb(src).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(imm);
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((dst, new_cb, new_sb))
            }
            SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                if inst.operands.len() == 2 =>
            {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let sb = get_sb(src)?;
                let imm = i64::try_from(match immediate {
                    IntegerValue::Unsigned(v) => i128::try_from(v).ok()?,
                    IntegerValue::Signed(v) => v,
                })
                .ok()?
                .checked_neg()?;
                let off_sb = signed_bits_of_i64(imm);
                let new_sb = sb.max(off_sb).saturating_add(1);
                (new_sb <= 63).then_some((dst, None, Some(new_sb)))
            }
            _ => None,
        }
    };

    // Global single-def fixpoint (seeded from Stage 03's proved ValueRange side-table).
    let vreg_cap = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut global_cb: Vec<Option<u8>> = vec![None; vreg_cap];
    let mut global_sb: Vec<Option<u8>> = vec![None; vreg_cap];
    let set_min = |table: &mut Vec<Option<u8>>, id: VirtualRegisterId, b: u8| -> bool {
        let idx = id.0 as usize;
        if idx >= table.len() {
            table.resize(idx + 1, None);
        }
        if table[idx].is_none_or(|old| b < old) {
            table[idx] = Some(b);
            true
        } else {
            false
        }
    };
    if let Some(ranges) = proved_value_ranges {
        let mut record = |id, range: operation_evidence::value_ranges::ValueRange| {
            if let Some(bits) = range.unsigned_bit_width() {
                set_min(&mut global_cb, id, bits);
            }
            if let Some(bits) = range.signed_bit_width() {
                set_min(&mut global_sb, id, bits);
            }
        };
        for register in &function.virtual_registers {
            if !is_multi_def(register.id)
                && matches!(
                    register.scalar_type,
                    semantic_vocabulary::ScalarType::Integer(_)
                )
                && let Some(range) = ranges.incoming(register)
            {
                record(register.id, range);
            }
        }
        ranges.normalized(function, |source, destination, range| {
            if !is_multi_def(source) && !is_non_global(destination) {
                record(destination, range);
            }
        });
    }

    for register in &function.virtual_registers {
        if register.origin.is_entry_defined()
            && let ScalarType::Integer(int) = register.scalar_type
            && int.sign() == IntegerSign::Unsigned
            && let Some(bits) = int.bits()
            && bits <= 32
        {
            let b = bits as u8;
            set_min(&mut global_cb, register.id, b);
            set_min(&mut global_sb, register.id, (b + 1).min(64));
        }
    }
    let has_block_params = function
        .virtual_registers
        .iter()
        .any(|r| matches!(r.origin, VirtualRegisterOrigin::BlockParameter { .. }));
    let mut param_cb_max: Vec<u8> = if has_block_params {
        vec![0; vreg_cap]
    } else {
        Vec::new()
    };
    let mut param_cb_all: Vec<bool> = if has_block_params {
        vec![true; vreg_cap]
    } else {
        Vec::new()
    };
    let mut param_sb_max: Vec<u8> = if has_block_params {
        vec![0; vreg_cap]
    } else {
        Vec::new()
    };
    let mut param_sb_all: Vec<bool> = if has_block_params {
        vec![true; vreg_cap]
    } else {
        Vec::new()
    };
    let mut param_seen: Vec<bool> = if has_block_params {
        vec![false; vreg_cap]
    } else {
        Vec::new()
    };
    for _ in 0..4 {
        let mut added = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                if let Some((dst, cb, sb)) = derive_bits(
                    inst,
                    &|v| global_cb.get(v.0 as usize).copied().flatten(),
                    &|v| global_sb.get(v.0 as usize).copied().flatten(),
                ) && !is_non_global(dst)
                {
                    if let Some(b) = cb {
                        added |= set_min(&mut global_cb, dst, b);
                    }
                    if let Some(b) = sb {
                        added |= set_min(&mut global_sb, dst, b);
                    }
                }
            }
        }
        if has_block_params {
            param_cb_max.fill(0);
            param_cb_all.fill(true);
            param_sb_max.fill(0);
            param_sb_all.fill(true);
            param_seen.fill(false);
            for block in &function.blocks {
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, r| {
                        if matches!(role, EdgeRegister::CaseParameter) {
                            let idx = r.0 as usize;
                            if idx < vreg_cap {
                                param_cb_all[idx] = false;
                                param_sb_all[idx] = false;
                            }
                        }
                    });
                    for binding in &succ.bindings {
                        let selected_instructions::SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        else {
                            continue;
                        };
                        let dst_idx = parameter.0 as usize;
                        if dst_idx >= vreg_cap {
                            continue;
                        }
                        param_seen[dst_idx] = true;
                        match global_cb.get(argument.0 as usize).copied().flatten() {
                            Some(b) => param_cb_max[dst_idx] = param_cb_max[dst_idx].max(b),
                            None => param_cb_all[dst_idx] = false,
                        }
                        match global_sb.get(argument.0 as usize).copied().flatten() {
                            Some(b) => param_sb_max[dst_idx] = param_sb_max[dst_idx].max(b),
                            None => param_sb_all[dst_idx] = false,
                        }
                    }
                }
            }
            for reg in &function.virtual_registers {
                let idx = reg.id.0 as usize;
                if idx < vreg_cap
                    && matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                    && !is_multi_def(reg.id)
                    && param_seen[idx]
                {
                    if param_cb_all[idx] && param_cb_max[idx] <= 64 {
                        added |= set_min(&mut global_cb, reg.id, param_cb_max[idx]);
                    }
                    if param_sb_all[idx] && param_sb_max[idx] <= 64 {
                        added |= set_min(&mut global_sb, reg.id, param_sb_max[idx]);
                    }
                }
            }
        }
        if !added {
            break;
        }
    }

    let copy_in_class = copy_row.operands[0].class;
    let copy_out_class = copy_row.operands[1].class;
    let rotate_row = environment
        .constraint(keys.extend_integer_word)
        .filter(|row| {
            fold_rotates
                && row.operands.len() == 2
                && row.operands[0].access == RegisterOperandAccess::Use
                && row.operands[1].access == RegisterOperandAccess::Def
                && row.operands.iter().all(|operand| {
                    operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && operand.class == copy_in_class
                })
                && row.implicit_uses.is_empty()
                && row.implicit_defs.is_empty()
        });
    let protected_foreign_ops = collect_protected_foreign_ops(function);
    let protected_foreign_inst_ids = collect_protected_foreign_return_transport_inst_ids(function);

    let mut changed = false;
    let mut local_cb: StampMap<u8> = StampMap::new();
    let mut local_sb: StampMap<u8> = StampMap::new();
    for block in &mut function.blocks {
        local_cb.clear();
        local_sb.clear();
        for position in 0..block.instructions.len() {
            let inst = &block.instructions[position];
            let is_protected_foreign = has_protected_foreign_op(inst, &protected_foreign_ops)
                || protected_foreign_inst_ids.binary_search(&inst.id).is_ok();
            // Replace only the combiner. Ordinary dead-code elimination retains
            // shared shifts and transfers provenance from unused intermediates.
            if let Some(row) = rotate_row
                && !is_protected_foreign
                && position >= 3
                && inst.kind == SelectedInstructionKind::BitwiseOrI64
                && let Some((source, shift)) = word_rotate(
                    &block.instructions[position - 3..=position],
                    &global_cb,
                    &is_non_global,
                )
                && row.clobbers.iter().all(|unit| inst.clobbers.contains(unit))
            {
                let destination = inst.operands[2].virtual_register;
                let inst = &mut block.instructions[position];
                inst.kind = SelectedInstructionKind::RotateRightI32Immediate { shift };
                inst.constraint = keys.extend_integer_word;
                inst.operands = make_operands(row, &[source, destination]).into();
                inst.clobbers = (row.clobbers).as_slice().into();
                changed = true;
            }
            let inst = &mut block.instructions[position];
            let can_rewrite_to_copy = !is_protected_foreign
                && inst.operands.len() == 2
                && inst
                    .operands
                    .iter()
                    .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                && inst.operands[0].class == copy_in_class
                && inst.operands[1].class == copy_out_class
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty();

            if can_rewrite_to_copy {
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                let src_cb = local_cb
                    .get(src.0)
                    .copied()
                    .or_else(|| global_cb.get(src.0 as usize).copied().flatten());
                let src_sb = local_sb
                    .get(src.0)
                    .copied()
                    .or_else(|| global_sb.get(src.0 as usize).copied().flatten());

                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted redundant sign/zero-extension and low-bit mask recognizer.
                let redundant = match inst.kind {
                    SelectedInstructionKind::SignExtendI8 => src_sb.is_some_and(|sb| sb <= 8),
                    SelectedInstructionKind::SignExtendI16 => src_sb.is_some_and(|sb| sb <= 16),
                    SelectedInstructionKind::SignExtendI32 => src_sb.is_some_and(|sb| sb <= 32),
                    SelectedInstructionKind::ZeroExtendU8 => src_cb.is_some_and(|cb| cb <= 8),
                    SelectedInstructionKind::ZeroExtendU16 => src_cb.is_some_and(|cb| cb <= 16),
                    SelectedInstructionKind::ZeroExtendU32 => src_cb.is_some_and(|cb| cb <= 32),
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
                        let is_low_mask =
                            mask == u64::MAX || (mask > 0 && (mask & mask.wrapping_add(1)) == 0);
                        is_low_mask && src_cb.is_some_and(|cb| cb <= mask.trailing_ones() as u8)
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if (1..=64).contains(&width) =>
                    {
                        src_cb.is_some_and(|cb| cb <= width)
                    }
                    SelectedInstructionKind::ExtractBitsU64 { shift: 0, width }
                        if (1..=64).contains(&width) =>
                    {
                        src_cb.is_some_and(|cb| cb <= width)
                    }
                    _ => false,
                };

                if redundant {
                    inst.kind = SelectedInstructionKind::CopyI64;
                    inst.constraint = keys.copy_i64;
                    inst.operands = make_operands(copy_row, &[src, dst]).into();
                    inst.implicit_uses = (copy_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (copy_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (copy_row.clobbers.as_slice()).into();
                    if let Some(cb) = src_cb {
                        local_cb.insert(dst.0, cb);
                    } else {
                        local_cb.remove(dst.0);
                    }
                    if let Some(sb) = src_sb {
                        local_sb.insert(dst.0, sb);
                    } else {
                        local_sb.remove(dst.0);
                    }
                    changed = true;
                    continue;
                }
            }

            let derived = derive_bits(
                inst,
                &|v| {
                    local_cb
                        .get(v.0)
                        .copied()
                        .or_else(|| global_cb.get(v.0 as usize).copied().flatten())
                },
                &|v| {
                    local_sb
                        .get(v.0)
                        .copied()
                        .or_else(|| global_sb.get(v.0 as usize).copied().flatten())
                },
            );
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    local_cb.remove(op.virtual_register.0);
                    local_sb.remove(op.virtual_register.0);
                }
            }
            if let Some((dst, cb, sb)) = derived {
                let is_single_def = !is_non_global(dst);
                if let Some(b) = cb {
                    let tight = if is_single_def {
                        global_cb
                            .get(dst.0 as usize)
                            .copied()
                            .flatten()
                            .map_or(b, |g| b.min(g))
                    } else {
                        b
                    };
                    local_cb.insert(dst.0, tight);
                }
                if let Some(b) = sb {
                    let tight = if is_single_def {
                        global_sb
                            .get(dst.0 as usize)
                            .copied()
                            .flatten()
                            .map_or(b, |g| b.min(g))
                    } else {
                        b
                    };
                    local_sb.insert(dst.0, tight);
                }
            }
        }
    }
    changed
}

/// Pair adjacent AArch64 16-byte stack-frame SIMD loads and stores sharing a
/// frame slot at consecutive 16-byte offsets (`off` and `off + 16`) into
/// single 32-byte `ldp q` / `stp q` instructions.
pub(super) fn pair_aarch64_packed_128_frame_transfers(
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
        .and_then(|k| environment.constraint(k))
        .filter(|row| valid_pair_row(row));
    let store_frame_pair_row = store_frame_pair_key
        .and_then(|k| environment.constraint(k))
        .filter(|row| valid_pair_row(row));
    if load_frame_pair_row.is_none() && store_frame_pair_row.is_none() {
        return mem_remap_entries;
    }

    const MAX_PAIR_WINDOW: usize = 12;

    let inst_is_pairable = |inst: &SelectedInstruction| -> bool {
        inst.operands.len() == 2
            && inst.provenance.edges.is_empty()
            && inst.provenance.work_settles_only_claimed_sites()
            && inst.implicit_defs.is_empty()
            && inst.clobbers.is_empty()
            && inst
                .operands
                .iter()
                .all(|op| op.fixed_view.is_none() && op.tied_to.is_none())
    };
    let use_counts = collect_vreg_use_counts(function);
    let mut def_counts: StampMap<u32> = StampMap::new();
    for block in &function.blocks {
        for inst in block_instructions(block) {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                }
            }
        }
    }
    let mut spill_address_refs: StampSet = StampSet::new();
    let mut scratch_origin_inst: StampMap<SelectedInstructionId> = StampMap::new();
    for reg in &function.virtual_registers {
        match reg.origin {
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                spill_address_refs.insert(register.0);
            }
            VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
                scratch_origin_inst.insert(reg.id.0, instruction);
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
                    || scratch_origin_inst.get(scratch.0).copied() != Some(removed_id))
        };

    let touches_vreg = |inst: &SelectedInstruction, vreg: VirtualRegisterId| -> bool {
        inst.operands.iter().any(|op| op.virtual_register == vreg)
    };
    let defines_vreg = |inst: &SelectedInstruction, vreg: VirtualRegisterId| -> bool {
        inst.operands.iter().any(|op| {
            op.virtual_register == vreg
                && matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                )
        })
    };
    let merge_provenance = |dst: &mut SelectedInstructionProvenance,
                            src: SelectedInstructionProvenance| {
        for v in &src.values {
            if !dst.values.contains(v) {
                dst.values.push(*v);
            }
        }
        merge_provenance_into(dst, src);
    };
    let has_ordered_evidence = |inst: &SelectedInstruction| -> bool {
        inst.provenance.has_any_obligations() || !inst.provenance.work.is_empty()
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

        for i in 0..len {
            if consumed[i] || removed[i] || !inst_is_pairable(&block.instructions[i]) {
                continue;
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Read-only peephole recognizer for adjacent PackedLoad128Frame/PackedStore128Frame pairs.
            match block.instructions[i].kind {
                SelectedInstructionKind::PackedLoad128Frame {
                    slot: slot0,
                    byte_offset: o0,
                } if !matches!(slot0, FrameStorageSlotId::ActivationBase) => {
                    let (Some(key), Some(row)) = (load_frame_pair_key, load_frame_pair_row) else {
                        continue;
                    };
                    if block.instructions[i].operands[0].class != row.operands[0].class
                        || block.instructions[i].operands[1].class != row.operands[2].class
                    {
                        continue;
                    }
                    let dst0 = block.instructions[i].operands[0].virtual_register;
                    let scratch0 = block.instructions[i].operands[1].virtual_register;
                    let limit = (i + 1 + MAX_PAIR_WINDOW).min(len);
                    for j in (i + 1)..limit {
                        if consumed[j] || removed[j] {
                            continue;
                        }
                        if let SelectedInstructionKind::PackedLoad128Frame {
                            slot: slot1,
                            byte_offset: o1,
                        } = block.instructions[j].kind
                            && inst_is_pairable(&block.instructions[j])
                            && slot1 == slot0
                            && block.instructions[j].operands[0].class == row.operands[1].class
                            && block.instructions[j].operands[1].class == row.operands[2].class
                        {
                            let dst1 = block.instructions[j].operands[0].virtual_register;
                            let scratch1 = block.instructions[j].operands[1].virtual_register;
                            let pair = if o0.checked_add(16) == Some(o1) {
                                Some((o0, dst0, dst1))
                            } else if o1.checked_add(16) == Some(o0) {
                                Some((o1, dst1, dst0))
                            } else {
                                None
                            };
                            let move_has_evidence = has_ordered_evidence(&block.instructions[j]);
                            if let Some((low, t0, t1)) = pair
                                && dst0 != dst1
                                && dst1 != scratch0
                                && scratch1 != scratch0
                                && scratch1 != dst0
                                && scratch1 != dst1
                                && can_drop_scratch(scratch1, block.instructions[j].id)
                                && (i + 1..j).all(|k| {
                                    if removed[k] {
                                        return true;
                                    }
                                    let mid = &block.instructions[k];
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
                                let kept_id = block.instructions[i].id;
                                let removed_id = block.instructions[j].id;
                                let removed_prov =
                                    std::mem::take(&mut block.instructions[j].provenance);
                                let inst_i = &mut block.instructions[i];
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
                                consumed[i] = true;
                                consumed[j] = true;
                                removed[j] = true;
                                block_changed = true;
                                break;
                            }
                        }
                        let eff = block.instructions[j].kind.effect();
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
                    slot0,
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. }
                ) =>
                {
                    let (Some(key), Some(row)) = (store_frame_pair_key, store_frame_pair_row)
                    else {
                        continue;
                    };
                    if block.instructions[i].operands[0].class != row.operands[0].class
                        || block.instructions[i].operands[1].class != row.operands[2].class
                    {
                        continue;
                    }
                    let src0 = block.instructions[i].operands[0].virtual_register;
                    let scratch0 = block.instructions[i].operands[1].virtual_register;
                    if !can_drop_scratch(scratch0, block.instructions[i].id) {
                        continue;
                    }
                    let move_has_evidence = has_ordered_evidence(&block.instructions[i]);
                    let limit = (i + 1 + MAX_PAIR_WINDOW).min(len);
                    for j in (i + 1)..limit {
                        if consumed[j] || removed[j] {
                            continue;
                        }
                        if let SelectedInstructionKind::PackedStore128Frame {
                            slot: slot1,
                            byte_offset: o1,
                        } = block.instructions[j].kind
                            && inst_is_pairable(&block.instructions[j])
                            && slot1 == slot0
                            && block.instructions[j].operands[0].class == row.operands[1].class
                            && block.instructions[j].operands[1].class == row.operands[2].class
                        {
                            let src1 = block.instructions[j].operands[0].virtual_register;
                            let scratch1 = block.instructions[j].operands[1].virtual_register;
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
                                && (i + 1..j).all(|k| {
                                    if removed[k] {
                                        return true;
                                    }
                                    let mid = &block.instructions[k];
                                    let eff = mid.kind.effect();
                                    eff.memory == selected_instructions::MemoryEffect::None
                                        && !eff.may_trap
                                        && !mid.kind.is_call_or_barrier()
                                        && (!move_has_evidence || !has_ordered_evidence(mid))
                                        && !defines_vreg(mid, src0)
                                })
                            {
                                let kept_id = block.instructions[j].id;
                                let removed_id = block.instructions[i].id;
                                let removed_prov =
                                    std::mem::take(&mut block.instructions[i].provenance);
                                let inst_j = &mut block.instructions[j];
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
                                consumed[i] = true;
                                consumed[j] = true;
                                removed[i] = true;
                                block_changed = true;
                                break;
                            }
                        }
                        let eff = block.instructions[j].kind.effect();
                        if eff.memory != selected_instructions::MemoryEffect::None
                            || eff.may_trap
                            || defines_vreg(&block.instructions[j], src0)
                        {
                            break;
                        }
                    }
                }
                _ => {}
            }
        }

        if block_changed {
            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !removed[idx];
                idx += 1;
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
                .find(|r| r.id == vreg_id)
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

// Inlining can expose constant complementary shifts after instruction selection.
// The left half is narrowed *before* the OR. The right half needs an independent
// proof that the high bits of the 64-bit carrier cannot shift into the result.
fn word_rotate(
    window: &[SelectedInstruction],
    clean_bits: &[Option<u8>],
    is_non_global: &impl Fn(VirtualRegisterId) -> bool,
) -> Option<(VirtualRegisterId, u8)> {
    use SelectedInstructionKind as Kind;
    let [first, second, narrow, combine] = window else {
        return None;
    };
    if combine.kind != Kind::BitwiseOrI64 || narrow.kind != Kind::ZeroExtendU32 {
        return None;
    }
    let (right, left) = if matches!(first.kind, Kind::ShiftRightU64Immediate { .. }) {
        (first, second)
    } else {
        (second, first)
    };
    let Kind::ShiftRightU64Immediate { shift } = right.kind else {
        return None;
    };
    let Kind::ShiftLeftI64Immediate { shift: complement } = left.kind else {
        return None;
    };
    if !(1..32).contains(&shift) || complement != 32 - shift {
        return None;
    }
    let [source, low] = right.operands.as_slice() else {
        return None;
    };
    let [other, raw] = left.operands.as_slice() else {
        return None;
    };
    let [input, high] = narrow.operands.as_slice() else {
        return None;
    };
    let [first_half, second_half, _] = combine.operands.as_slice() else {
        return None;
    };
    let register = source.virtual_register;
    let halves = [first_half.virtual_register, second_half.virtual_register];
    if register != other.virtual_register
        || input.virtual_register != raw.virtual_register
        || (halves != [low.virtual_register, high.virtual_register]
            && halves != [high.virtual_register, low.virtual_register])
        || [source, low, raw, high]
            .iter()
            .any(|operand| is_non_global(operand.virtual_register))
        || clean_bits.get(register.0 as usize).copied().flatten()? > 32
        || window.iter().any(|instruction| {
            !instruction.implicit_defs.is_empty()
                || !instruction.implicit_uses.is_empty()
                || instruction.operands.iter().any(|operand| {
                    operand.fixed_view.is_some()
                        || operand.tied_to.is_some()
                        || operand.early_clobber
                })
        })
    {
        return None;
    }
    Some((register, shift))
}

fn is_u32_mask_kind(kind: SelectedInstructionKind) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::ZeroExtendU32 => true,
        SelectedInstructionKind::BitwiseAndI64Mask { width } => width == 32,
        SelectedInstructionKind::BitwiseAndI64Immediate { mask } => mask == 0xffff_ffff,
        _ => false,
    }
}

fn compute_proved_u32_clean(
    function: &SelectedFunction,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> Vec<bool> {
    let vreg_count = function.virtual_registers.len();
    let mut clean = vec![false; vreg_count];
    // Seed entry parameters with provably unsigned <= 32-bit scalar types
    // (narrow scalar ABI inputs are normalized before full-register uses).
    for vreg in &function.virtual_registers {
        let idx = vreg.id.0 as usize;
        if idx >= vreg_count {
            continue;
        }
        if vreg.origin.is_entry_defined()
            && matches!(
                vreg.scalar_type,
                ScalarType::Integer(it)
                    if it.sign() == IntegerSign::Unsigned
                        && it.bits().is_some_and(|bits| bits <= 32)
            )
        {
            clean[idx] = true;
        }
    }
    let mut changed = true;
    for _ in 0..8 {
        if !changed {
            break;
        }
        changed = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
                )]
                let (dst_opt, is_clean) = match inst.kind {
                    SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::RotateRightI32Immediate { .. }
                    | SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                        if inst
                            .operands
                            .last()
                            .is_some_and(|o| o.access == RegisterOperandAccess::Def) =>
                    {
                        (inst.operands.last().map(|o| o.virtual_register), true)
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if width <= 32
                            && inst.operands.len() == 2
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        (Some(inst.operands[1].virtual_register), true)
                    }
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if mask <= 0xffff_ffff
                            && inst.operands.len() == 2
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        (Some(inst.operands[1].virtual_register), true)
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if shift >= 32
                            && inst.operands.len() == 2
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        (Some(inst.operands[1].virtual_register), true)
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        let fits = match value {
                            IntegerValue::Unsigned(v) => v <= u128::from(u32::MAX),
                            IntegerValue::Signed(v) => v >= 0 && v <= i128::from(u32::MAX),
                        };
                        (Some(inst.operands[0].virtual_register), fits)
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let src = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            src < vreg_count && clean[src],
                        )
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                        if inst.operands.len() == 3
                            && inst.operands[2].access == RegisterOperandAccess::Def =>
                    {
                        let lhs = inst.operands[0].virtual_register.0 as usize;
                        let rhs = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            lhs < vreg_count && rhs < vreg_count && clean[lhs] && clean[rhs],
                        )
                    }
                    SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3
                            && inst.operands[2].access == RegisterOperandAccess::Def =>
                    {
                        let lhs = inst.operands[0].virtual_register.0 as usize;
                        let rhs = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            (lhs < vreg_count && clean[lhs]) || (rhs < vreg_count && clean[rhs]),
                        )
                    }
                    _ => (None, false),
                };
                if is_clean
                    && let Some(dst) = dst_opt
                    && !is_multi_def(dst)
                    && let idx = dst.0 as usize
                    && idx < vreg_count
                    && !clean[idx]
                {
                    clean[idx] = true;
                    changed = true;
                }
            }
        }
        // Propagate through block parameters only when ALL incoming edge values are clean.
        let mut param_all_clean = vec![true; vreg_count];
        let mut param_seen = vec![false; vreg_count];
        for block in &function.blocks {
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    let selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    else {
                        continue;
                    };
                    let dst_idx = parameter.0 as usize;
                    if dst_idx >= vreg_count {
                        continue;
                    }
                    let src_clean =
                        (argument.0 as usize) < vreg_count && clean[argument.0 as usize];
                    param_seen[dst_idx] = true;
                    if !src_clean {
                        param_all_clean[dst_idx] = false;
                    }
                }
            }
        }
        for vreg in &function.virtual_registers {
            let idx = vreg.id.0 as usize;
            if idx < vreg_count
                && matches!(vreg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && param_seen[idx]
                && param_all_clean[idx]
                && !clean[idx]
            {
                clean[idx] = true;
                changed = true;
            }
        }
    }
    clean
}

/// Fuse complementary immediate shifts exposed after inlining and scalar
/// constant folding inside a single basic block:
///   `(x << l) | (x >> r)` (also `^` or wrapping `+`)
/// into `RotateRightI64Immediate { shift: r }(x)` when `l + r == 64`, or
/// into `RotateRightI32Immediate { shift: r }(x)` when `l + r == 32` and `x` is
/// provably zero-extended to `<= 32` bits (with optional `ZeroExtendU32` /
/// `& 0xffff_ffff` on the left shift or on the combiner result).
///
/// Works on both x86-64 (`rorq`/`rorl`) and AArch64 (`extr`), leaving any
/// now-dead shift/mask instructions for `dce_and_copy_prop_with_scratch`.
pub(super) fn fuse_rotate_right_in_place(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let Some(ror_row) = environment.constraint(keys.extend_integer_word) else {
        return false;
    };
    if ror_row.operands.len() != 2
        || ror_row.operands[0].access != RegisterOperandAccess::Use
        || ror_row.operands[1].access != RegisterOperandAccess::Def
        || ror_row.operands[0].class != ror_row.operands[1].class
        || ror_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
        || !ror_row.implicit_uses.is_empty()
    {
        return false;
    }
    let expected_class = ror_row.operands[0].class;

    let block_has_candidate = |block: &SelectedBlock| -> bool {
        let mut saw_shl = false;
        let mut saw_shr = false;
        let mut saw_comb = false;
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                    if (1..=63).contains(&shift) =>
                {
                    saw_shl = true;
                }
                SelectedInstructionKind::ShiftRightU64Immediate { shift }
                    if (1..=63).contains(&shift) =>
                {
                    saw_shr = true;
                }
                SelectedInstructionKind::BitwiseOrI64
                | SelectedInstructionKind::BitwiseXorI64
                | SelectedInstructionKind::WrappingAddI64
                    if saw_shl && saw_shr =>
                {
                    saw_comb = true;
                    break;
                }
                _ => {}
            }
        }
        saw_shl && saw_shr && saw_comb
    };
    if !function.blocks.iter().any(block_has_candidate) {
        return false;
    }

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let u32_clean = compute_proved_u32_clean(function, &is_multi_def);
    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut mem_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_insts.insert(access.instruction.0);
    }
    let mut shl_defs: StampMap<(usize, VirtualRegisterId, u8)> = StampMap::new();
    let mut shr_defs: StampMap<(usize, VirtualRegisterId, u8)> = StampMap::new();
    let mut any_changed = false;

    for block in &mut function.blocks {
        if (has_settlements && settled_blocks.contains(block.id.0)) || !block_has_candidate(block) {
            continue;
        }
        shl_defs.clear();
        shr_defs.clear();
        let len = block.instructions.len();
        for idx in 0..len {
            let (kind, id, op_len, has_bad_flags, src0, src1, dst_opt) = {
                let inst = &block.instructions[idx];
                let bad = !inst.implicit_uses.is_empty()
                    || mem_insts.contains(inst.id.0)
                    || inst.operands.iter().any(|o| {
                        o.fixed_view.is_some()
                            || o.tied_to.is_some()
                            || o.class != expected_class
                            || (o.access != RegisterOperandAccess::Def && o.early_clobber)
                    });
                (
                    inst.kind,
                    inst.id,
                    inst.operands.len(),
                    bad,
                    inst.operands.first().map(|o| o.virtual_register),
                    inst.operands.get(1).map(|o| o.virtual_register),
                    inst.operands.last().map(|o| o.virtual_register),
                )
            };
            let _ = id;
            let mut matched: Option<(VirtualRegisterId, SelectedInstructionKind)> = None;
            if !has_bad_flags
                && op_len == 3
                && matches!(
                    kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                )
                && let (Some(a), Some(b)) = (src0, src1)
                && block.instructions[idx].provenance.edges.is_empty()
                && !block.instructions[idx].provenance.has_any_obligations()
                && !block.instructions[idx].operands[2].early_clobber
                && block.instructions[idx].operands[0].access == RegisterOperandAccess::Use
                && block.instructions[idx].operands[1].access == RegisterOperandAccess::Use
                && block.instructions[idx].operands[2].access == RegisterOperandAccess::Def
            {
                let pair = match (shl_defs.get(a.0), shr_defs.get(b.0)) {
                    (Some(&shl), Some(&shr)) => Some((shl, shr)),
                    _ => match (shl_defs.get(b.0), shr_defs.get(a.0)) {
                        (Some(&shl), Some(&shr)) => Some((shl, shr)),
                        _ => None,
                    },
                };
                if let Some(((shl_idx, shl_src, l), (shr_idx, shr_src, r))) = pair
                    && shl_src == shr_src
                    && !is_multi_def(shl_src)
                {
                    let sum = u16::from(l) + u16::from(r);
                    let src_ok_clean = (sum == 64 && (1..=63).contains(&r))
                        || (sum == 32
                            && (1..=31).contains(&r)
                            && (shl_src.0 as usize) < u32_clean.len()
                            && u32_clean[shl_src.0 as usize]);
                    // Allow `ror_row.implicit_defs` / `ror_row.clobbers` (e.g. `rflags`) only
                    // when already written/clobbered by the combiner or provably dead after it.
                    let unit_safe_to_write = |unit: &register_model::RegisterUnitId| -> bool {
                        if block.instructions[idx].implicit_defs.contains(unit)
                            || block.instructions[idx].clobbers.contains(unit)
                        {
                            return true;
                        }
                        let mut killed = false;
                        for after in block.instructions[idx + 1..]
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
                        killed
                            || (flag_units.contains(unit)
                                && super::strength_reduce::flags_dead_into_successors(
                                    &block.terminator,
                                    &flags_live_on_entry,
                                ))
                    };
                    let row_defs_ok = ror_row
                        .implicit_defs
                        .iter()
                        .chain(ror_row.clobbers.iter())
                        .all(unit_safe_to_write);
                    let implicit_safe = row_defs_ok
                        && block.instructions[idx].implicit_defs.iter().all(|unit| {
                            ror_row.implicit_defs.contains(unit) || unit_safe_to_write(unit)
                        });
                    if src_ok_clean && implicit_safe {
                        // Ensure `shl_src` is not redefined between the earlier shift and here.
                        let start = shl_idx.min(shr_idx) + 1;
                        let redefined = (start..idx).any(|p| {
                            block.instructions[p]
                                .operands
                                .iter()
                                .any(|op| op.access.writes() && op.virtual_register == shl_src)
                        });
                        if !redefined {
                            let new_kind = if sum == 64 {
                                SelectedInstructionKind::RotateRightI64Immediate { shift: r }
                            } else {
                                SelectedInstructionKind::RotateRightI32Immediate { shift: r }
                            };
                            matched = Some((shl_src, new_kind));
                        }
                    }
                }
            }

            if let Some((ror_src, new_kind)) = matched {
                let dst = dst_opt.expect("combiner has 3 operands");
                let inst = &mut block.instructions[idx];
                inst.kind = new_kind;
                inst.constraint = keys.extend_integer_word;
                inst.operands = make_operands(ror_row, &[ror_src, dst]).into();
                inst.implicit_uses = (ror_row.implicit_uses.as_slice()).into();
                inst.implicit_defs = (ror_row.implicit_defs.as_slice()).into();
                inst.clobbers = (ror_row.clobbers.as_slice()).into();
                any_changed = true;
            }

            // Record shift definitions (and propagate `shl_defs` through `ZeroExtendU32` /
            // 32-bit masks so `(word << (32 - r)) & 0xffff_ffff | (word >> r)` fuses!).
            let inst_ref = &block.instructions[idx];
            if !has_bad_flags && op_len == 2 {
                let op0 = inst_ref.operands[0].virtual_register;
                let op1 = inst_ref.operands[1].virtual_register;
                if inst_ref.operands[0].access == RegisterOperandAccess::Use
                    && inst_ref.operands[1].access == RegisterOperandAccess::Def
                    && !is_multi_def(op1)
                {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
                    )]
                    match inst_ref.kind {
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                            if (1..=63).contains(&shift) && !is_multi_def(op0) =>
                        {
                            shl_defs.insert(op1.0, (idx, op0, shift));
                        }
                        SelectedInstructionKind::ShiftRightU64Immediate { shift }
                            if (1..=63).contains(&shift) && !is_multi_def(op0) =>
                        {
                            shr_defs.insert(op1.0, (idx, op0, shift));
                        }
                        _ if is_u32_mask_kind(inst_ref.kind) => {
                            if let Some(&(s_idx, s_src, l)) = shl_defs.get(op0.0)
                                && l < 32
                            {
                                shl_defs.insert(op1.0, (s_idx, s_src, l));
                            }
                        }
                        SelectedInstructionKind::CopyI64 => {
                            if let Some(&entry) = shl_defs.get(op0.0) {
                                shl_defs.insert(op1.0, entry);
                            }
                            if let Some(&entry) = shr_defs.get(op0.0) {
                                shr_defs.insert(op1.0, entry);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    any_changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{SelectedFunctionContracts, SelectedSuccessor};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target::NativeTarget;

    #[test]
    fn fuse_compare_zero_branches_respects_cross_block_flag_readers() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let flag_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |succ_reads_flags: bool| {
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: (flag_units.clone()).into(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![if succ_reads_flags {
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: keys.materialize_boolean,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                } else {
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (flag_units.clone()).into(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            };
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2].into(),
            }
        };

        let mut func_live = make_func(true);
        assert!(
            !fuse_compare_zero_branches(&mut func_live, &env, &keys),
            "must not fuse CompareI64Zero into cbnz when a successor reads NZCV on entry"
        );
        assert_eq!(func_live.blocks[0].instructions.len(), 1);

        let mut func_dead = make_func(false);
        assert!(
            fuse_compare_zero_branches(&mut func_dead, &env, &keys),
            "should fuse CompareI64Zero into cbnz when successors do not read NZCV"
        );
        assert!(func_dead.blocks[0].instructions.is_empty());
    }

    #[test]
    fn fold_constant_branches_keeps_compare_when_live_successor_reads_flags() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let flag_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |live_succ_reads_flags: bool| {
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (flag_units.clone()).into(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![if live_succ_reads_flags {
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: keys.materialize_boolean,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                } else {
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (flag_units.clone()).into(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            };
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(4),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2].into(),
            }
        };

        let mut func_live = make_func(true);
        assert!(fold_constant_branches(
            &mut func_live,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert!(
            func_live.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
            "must preserve constant compare when the surviving successor reads flags on entry"
        );

        let mut func_dead = make_func(false);
        assert!(fold_constant_branches(
            &mut func_dead,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert!(
            !func_dead.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
            "should remove constant compare when the surviving successor overwrites flags first"
        );
    }

    #[test]
    fn forward_split_store32_to_load64_enforces_x86_flags_constraint_and_obligation_reads() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
        let flag_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let local_place = semantic_vocabulary::PlaceId::new(1).unwrap();
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: local_place,
        };
        let frame_address_key = keys.frame_address.unwrap();
        let store_key = keys.store.unwrap();
        let load64_key = keys.load64.unwrap();

        let build_fn = |with_live_flags: bool, with_obligation_read: bool| {
            let v_lo = VirtualRegisterId(0);
            let v_hi = VirtualRegisterId(1);
            let v_ptr = VirtualRegisterId(2);
            let v_dst = VirtualRegisterId(3);
            let mut instructions = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot),
                        byte_offset: 0,
                    },
                    constraint: frame_address_key,
                    operands: make_operands(env.constraint(frame_address_key).unwrap(), &[v_ptr])
                        .into(),
                    implicit_uses: (env
                        .constraint(frame_address_key)
                        .unwrap()
                        .implicit_uses
                        .clone())
                    .into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Store {
                        byte_size: 4,
                        byte_offset: 0,
                    },
                    constraint: store_key,
                    operands: make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_lo])
                        .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Store {
                        byte_size: 4,
                        byte_offset: 4,
                    },
                    constraint: store_key,
                    operands: make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_hi])
                        .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            if with_live_flags {
                instructions.push(SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: make_operands(
                        env.constraint(keys.compare_i64_zero).unwrap(),
                        &[v_lo],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: (flag_units.clone()).into(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: make_operands(env.constraint(load64_key).unwrap(), &[v_ptr, v_dst])
                    .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
            let (blocks, terminator_block0) = if with_live_flags {
                let term = SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                };
                let b1 = SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(7),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(3).unwrap(),
                    },
                };
                (vec![b1], term)
            } else {
                let term = SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                };
                (vec![], term)
            };
            let mut all_blocks = vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: terminator_block0,
            }];
            all_blocks.extend(blocks);
            let memory_accesses = if with_obligation_read {
                vec![selected_instructions::SelectedMemoryAccess {
                    instruction: SelectedInstructionId(5),
                    origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                        BlockId::new(1).unwrap(),
                    ),
                    place: local_place,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::ReadByteSpan {
                        length: ValueId::new(1).unwrap(),
                        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                }]
            } else {
                vec![]
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses,
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_lo,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_hi,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_ptr,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_dst,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(5),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: all_blocks.into(),
            }
        };

        // 1. Dead flags: forwards cleanly and uses keys.copy_i64 for ZeroExtendU32
        //    (matching `keys.for_semantic(MachineSemanticKind::ZeroExtendU32)`).
        let mut func_ok = build_fn(false, false);
        let mut next_inst = 20;
        let mut next_vreg = 20;
        let mut deleted = Vec::new();
        let forwarded = forward_split_store32_to_load64(
            &mut func_ok,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted.push(id),
        );
        assert_eq!(forwarded, vec![local_slot]);
        assert_eq!(deleted, vec![SelectedInstructionId(5)]);
        let zext = func_ok.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == SelectedInstructionKind::ZeroExtendU32)
            .expect("ZeroExtendU32 should be emitted");
        assert_eq!(
            zext.constraint, keys.copy_i64,
            "ZeroExtendU32 must use copy_i64 to match the ISA machine-effect catalog"
        );
        assert_eq!(
            keys.for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU32),
            Some(zext.constraint)
        );
        let catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
            env.target(),
            env.constraints(),
        )
        .unwrap();
        assert!(
            catalog
                .catalog()
                .declarations
                .iter()
                .any(|decl| decl.semantic
                    == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && decl.constraint == zext.constraint),
            "machine-effect catalog must declare (ZeroExtendU32, {:?})",
            zext.constraint
        );
        assert_eq!(
            zext.clobbers,
            env.constraint(keys.copy_i64).unwrap().clobbers
        );

        // 2. Live condition_flags across Load64 on x86-64: must refuse forwarding.
        let mut func_flags = build_fn(true, false);
        let mut next_inst = 20;
        let mut next_vreg = 20;
        let mut deleted = Vec::new();
        let forwarded = forward_split_store32_to_load64(
            &mut func_flags,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted.push(id),
        );
        assert!(
            forwarded.is_empty() && deleted.is_empty(),
            "must refuse split store32->load64 forwarding when replacement clobbers live flags"
        );
        assert!(
            func_flags.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        );

        // 3. Obligation read: must refuse deleting the Load64.
        let mut func_obligation = build_fn(false, true);
        let mut next_inst = 20;
        let mut next_vreg = 20;
        let mut deleted = Vec::new();
        let forwarded = forward_split_store32_to_load64(
            &mut func_obligation,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted.push(id),
        );
        assert!(
            forwarded.is_empty() && deleted.is_empty(),
            "must refuse forwarding obligation-bearing Load64"
        );
    }

    #[test]
    fn pair_aarch64_packed_128_frame_transfers_rejects_offset_saturation_and_used_scratch() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let load_key = keys.packed_load_128_frame.unwrap();
        let load_row = env.constraint(load_key).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let vec_class = load_row.operands[0].class;
        let gpr = load_row.operands[1].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot = FrameStorageSlotId::Local(local_slot);

        let build_loads = |off0: u32, off1: u32, use_scratch1: bool| {
            let d0 = VirtualRegisterId(0);
            let s0 = VirtualRegisterId(1);
            let d1 = VirtualRegisterId(2);
            let s1 = VirtualRegisterId(3);
            let s1_copy = VirtualRegisterId(4);
            let mut instructions = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::PackedLoad128Frame {
                        slot,
                        byte_offset: off0,
                    },
                    constraint: load_key,
                    operands: make_operands(load_row, &[d0, s0]).into(),
                    implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedLoad128Frame {
                        slot,
                        byte_offset: off1,
                    },
                    constraint: load_key,
                    operands: make_operands(load_row, &[d1, s1]).into(),
                    implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let mut vregs = vec![
                VirtualRegister {
                    id: d0,
                    class: vec_class,
                    scalar_type: packed_vector_scalar_type(),
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: s0,
                    class: gpr,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: d1,
                    class: vec_class,
                    scalar_type: packed_vector_scalar_type(),
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: s1,
                    class: gpr,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if use_scratch1 {
                instructions.push(SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: make_operands(copy_row, &[s1, s1_copy]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
                vregs.push(VirtualRegister {
                    id: s1_copy,
                    class: gpr,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 32,
                        alignment: 16,
                        reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        // 1. Offset saturation near u32::MAX must not falsely pair identical/overlapping offsets.
        let mut func_sat = build_loads(u32::MAX, u32::MAX, false);
        assert!(
            pair_aarch64_packed_128_frame_transfers(&mut func_sat, &env, &keys).is_empty(),
            "must not pair u32::MAX with u32::MAX via saturating_add(16)"
        );
        let mut func_sat_overlap = build_loads(u32::MAX - 8, u32::MAX, false);
        assert!(
            pair_aarch64_packed_128_frame_transfers(&mut func_sat_overlap, &env, &keys).is_empty(),
            "must not pair overlapping u32::MAX - 8 and u32::MAX via saturating_add(16)"
        );

        // 2. Live scratch1 on removed load must block pairing.
        let mut func_used_scratch = build_loads(0, 16, true);
        assert!(
            pair_aarch64_packed_128_frame_transfers(&mut func_used_scratch, &env, &keys).is_empty(),
            "must refuse pairing when the removed load's scratch register has downstream uses"
        );

        // 3. Valid adjacent loads with unused scratch1 pair cleanly and drop dead scratch1.
        let mut func_ok = build_loads(0, 16, false);
        let remaps = pair_aarch64_packed_128_frame_transfers(&mut func_ok, &env, &keys);
        assert_eq!(
            remaps,
            vec![(SelectedInstructionId(2), (true, SelectedInstructionId(1)))]
        );
        assert_eq!(func_ok.blocks[0].instructions.len(), 1);
        assert!(matches!(
            func_ok.blocks[0].instructions[0].kind,
            SelectedInstructionKind::PackedLoad128FramePair { byte_offset: 0, .. }
        ));
        assert!(
            !func_ok
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(3)),
            "removed load's dead scratch vreg should be dropped rather than left with a stale origin"
        );
    }

    #[test]
    fn pair_aarch64_packed_128_frame_transfers_preserves_inlined_obligations_coalesces_work_and_respects_barriers()
     {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let load_key = keys.packed_load_128_frame.unwrap();
        let load_row = env.constraint(load_key).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let vec_class = load_row.operands[0].class;
        let gpr = load_row.operands[1].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot = FrameStorageSlotId::Local(local_slot);
        let op1 = semantic_vocabulary::OperationId::new(10).unwrap();
        let ob1 = semantic_vocabulary::ObligationId::new(1).unwrap();
        let ob2 = semantic_vocabulary::ObligationId::new(2).unwrap();
        let callee = MachineId::new(7).unwrap();

        let make_func = |intervening_obligation: bool| {
            let mut prov0 = SelectedInstructionProvenance::default();
            prov0.operations.push(op1);
            prov0
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                    units: 3,
                });
            prov0.push_inlined_obligation(callee, ob1);

            let mut prov1 = SelectedInstructionProvenance::default();
            prov1.operations.push(op1);
            prov1.values.push(ValueId::new(9).unwrap());
            prov1
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                    units: 3,
                });
            prov1.push_inlined_obligation(callee, ob2);

            let mut instructions = vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedLoad128Frame {
                    slot,
                    byte_offset: 0,
                },
                constraint: load_key,
                operands: make_operands(load_row, &[VirtualRegisterId(0), VirtualRegisterId(1)])
                    .into(),
                implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: prov0,
            }];
            if intervening_obligation {
                let mut mid_prov = SelectedInstructionProvenance::default();
                mid_prov.push_inlined_obligation(
                    callee,
                    semantic_vocabulary::ObligationId::new(3).unwrap(),
                );
                instructions.push(SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: make_operands(
                        copy_row,
                        &[VirtualRegisterId(4), VirtualRegisterId(5)],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: mid_prov,
                });
            }
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedLoad128Frame {
                    slot,
                    byte_offset: 16,
                },
                constraint: load_key,
                operands: make_operands(load_row, &[VirtualRegisterId(2), VirtualRegisterId(3)])
                    .into(),
                implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: prov1,
            });

            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 32,
                        alignment: 16,
                        reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(3),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(4),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(5),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        // Adjacent loads pair cleanly: work units for op1 coalesce (3 + 3 = 6),
        // inlined_obligations from both loads survive, and values survive.
        let mut func_ok = make_func(false);
        let remaps = pair_aarch64_packed_128_frame_transfers(&mut func_ok, &env, &keys);
        assert_eq!(remaps.len(), 1);
        let paired = &func_ok.blocks[0].instructions[0];
        assert!(matches!(
            paired.kind,
            SelectedInstructionKind::PackedLoad128FramePair { byte_offset: 0, .. }
        ));
        assert!(paired.provenance.work_settles_only_claimed_sites());
        assert_eq!(paired.provenance.work.len(), 1);
        assert_eq!(paired.provenance.work[0].units, 6);
        assert!(
            paired
                .provenance
                .inlined_obligations()
                .contains(&(callee, ob1))
        );
        assert!(
            paired
                .provenance
                .inlined_obligations()
                .contains(&(callee, ob2))
        );
        assert!(paired.provenance.values.contains(&ValueId::new(9).unwrap()));

        // Intervening obligation-bearing instruction must block hoisting load 2 past it.
        let mut func_barrier = make_func(true);
        assert!(
            pair_aarch64_packed_128_frame_transfers(&mut func_barrier, &env, &keys).is_empty(),
            "must not hoist obligation/work-bearing load past an intervening obligation"
        );
    }

    #[test]
    fn fuse_packed_reg_ops_and_bitops_pack_respect_settlements_obligations_barriers_and_pins() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let xor_key = packed_keys.bit_xor_u32x4_reg.unwrap();
        let and_key = packed_keys.bit_and_i16x8_reg;
        let xor_row = env.constraint(xor_key).unwrap();
        let and_row = env.constraint(and_key).unwrap();
        let vec_class = xor_row.operands[0].class;
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let vec_view = env
            .physical()
            .model()
            .classes
            .iter()
            .find(|c| c.id == vec_class)
            .unwrap()
            .views[0];
        let op1 = semantic_vocabulary::OperationId::new(5).unwrap();
        let callee = MachineId::new(3).unwrap();
        let ob1 = semantic_vocabulary::ObligationId::new(1).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |settled: bool,
                     producer_inlined_ob: bool,
                     work_across_barrier: bool,
                     pin_consumer: bool| {
            let v_a = VirtualRegisterId(0);
            let v_b = VirtualRegisterId(1);
            let v_m = VirtualRegisterId(2);
            let v_diff = VirtualRegisterId(3);
            let v_masked = VirtualRegisterId(4);
            let v_out = VirtualRegisterId(5);
            let v_g0 = VirtualRegisterId(6);
            let v_g1 = VirtualRegisterId(7);

            let mut xor_prov = SelectedInstructionProvenance::default();
            if producer_inlined_ob {
                xor_prov.push_inlined_obligation(callee, ob1);
            }
            if work_across_barrier {
                xor_prov.operations.push(op1);
                xor_prov
                    .work
                    .push(operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                        units: 2,
                    });
            }

            let mut instructions = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::PackedBitXorU32x4Reg,
                    constraint: xor_key,
                    operands: make_operands(xor_row, &[v_a, v_b, v_diff]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: xor_prov,
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedBitAndI16x8Reg,
                    constraint: and_key,
                    operands: make_operands(and_row, &[v_diff, v_m, v_masked]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            if work_across_barrier {
                let mut barrier_prov = SelectedInstructionProvenance::default();
                barrier_prov.push_inlined_obligation(callee, ob1);
                instructions.push(SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: make_operands(copy_row, &[v_g0, v_g1]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: barrier_prov,
                });
            }
            let mut consumer_ops = make_operands(xor_row, &[v_masked, v_b, v_out]);
            if pin_consumer {
                consumer_ops[2].fixed_view = Some(vec_view);
            }
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::PackedBitXorU32x4Reg,
                constraint: xor_key,
                operands: (consumer_ops).into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });

            let boundary_settlements = if settled {
                vec![selected_instructions::SelectedBoundarySettlement {
                    block: SelectedBlockId(0),
                    instruction_index: 1,
                    settlement:
                        selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                            edge: EdgeId::new(1).unwrap(),
                            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                            ),
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            source: ValueId::new(1).unwrap(),
                        },
                }]
            } else {
                vec![]
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements,
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_a,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_b,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_m,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(3).unwrap(),
                                parameter_index: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_diff,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_masked,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_out,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(4),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_g0,
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(4).unwrap(),
                                parameter_index: 3,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_g1,
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        // Positive case: fuses cleanly to PackedBitSelectI16x8Reg and rehomes
        // destination InstructionScratch operand index from 2 to 3.
        let mut func_ok = build(false, false, false, false);
        assert!(fuse_packed_reg_ops(
            &mut func_ok,
            &env,
            &packed_keys,
            |_| false
        ));
        assert_eq!(
            func_ok.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::PackedBitSelectI16x8Reg
        );
        assert_eq!(
            func_ok
                .virtual_registers
                .iter()
                .find(|v| v.id == VirtualRegisterId(5))
                .unwrap()
                .origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 3,
            }
        );

        // Negative cases: settled block, producer with inlined obligations,
        // work moving across an obligation barrier, and fixed_view consumer.
        for (label, settled, ob, barrier, pin) in [
            ("settled block", true, false, false, false),
            ("producer has inlined obligation", false, true, false, false),
            ("work crosses obligation barrier", false, false, true, false),
            ("consumer operand has fixed_view", false, false, false, true),
        ] {
            let mut func = build(settled, ob, barrier, pin);
            assert!(
                !fuse_packed_reg_ops(&mut func, &env, &packed_keys, |_| false),
                "must refuse packed bitops fusion when {label}"
            );
            assert_eq!(
                func.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::PackedBitXorU32x4Reg,
                "consumer kind must remain unchanged when {label}"
            );
        }

        // Negative: work must not cross an AtomicFence barrier in aarch64_bitops_pack.
        let mut func_fence = build(false, false, true, false);
        func_fence.blocks[0].instructions[2] = SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::AtomicFence,
            constraint: keys.jump,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert!(
            !fuse_packed_reg_ops(&mut func_fence, &env, &packed_keys, |_| false),
            "bitops pack must not move work settlements across AtomicFence"
        );

        // Negative: early_clobber on consumer operand blocks fusion.
        let mut func_ec = build(false, false, false, false);
        func_ec.blocks[0].instructions.last_mut().unwrap().operands[2].early_clobber = true;
        assert!(
            !fuse_packed_reg_ops(&mut func_ec, &env, &packed_keys, |_| false),
            "bitops pack must refuse early_clobber consumer operand"
        );

        // Negative: another referenced vreg anchored on the 3-op consumer blocks 3->4 rewrite.
        let mut func_other = build(false, false, false, false);
        std::sync::Arc::make_mut(&mut func_other.contracts).virtual_registers[0].origin =
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 0,
            };
        assert!(
            !fuse_packed_reg_ops(&mut func_other, &env, &packed_keys, |_| false),
            "bitops pack must refuse 3-op -> 4-op rewrite when another vreg is anchored on consumer"
        );
    }

    #[test]
    fn fuse_packed_reg_ops_mul_add_rehomes_scratch_origin_and_guards_early_clobber() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let mul_key = packed_keys.mul_i32x4_reg.unwrap();
        let add_key = packed_keys.add_u32x4_reg.unwrap();
        let fma_key = packed_keys.fma_f32x4_reg.unwrap();
        let mul_row = env.constraint(mul_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let fma_row = env.constraint(fma_key).unwrap();
        let vec_class = mul_row.operands[0].class;

        let build = |anchor_other: bool, early_clobber_consumer: bool| {
            let v_a = VirtualRegisterId(0);
            let v_b = VirtualRegisterId(1);
            let v_c = VirtualRegisterId(2);
            let v_prod = VirtualRegisterId(3);
            let v_out = VirtualRegisterId(4);
            let mut add_ops = make_operands(add_row, &[v_c, v_prod, v_out]);
            if early_clobber_consumer {
                add_ops[2].early_clobber = true;
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_a,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: if anchor_other {
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(2),
                                    operand: 0,
                                }
                            } else {
                                VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(1).unwrap(),
                                    parameter_index: 0,
                                }
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_b,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_c,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(3).unwrap(),
                                parameter_index: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_prod,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_out,
                            class: vec_class,
                            scalar_type: packed_vector_scalar_type(),
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::PackedMulI32x4Reg,
                            constraint: mul_key,
                            operands: make_operands(mul_row, &[v_a, v_b, v_prod]).into(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::PackedAddU32x4Reg,
                            constraint: add_key,
                            operands: (add_ops).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (fma_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut ok = build(false, false);
        assert!(fuse_packed_reg_ops(&mut ok, &env, &packed_keys, |_| false));
        assert_eq!(
            ok.blocks[0].instructions[1].kind,
            SelectedInstructionKind::PackedMulAddI32x4Reg
        );
        assert_eq!(
            ok.virtual_registers[4].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 3,
            },
            "3-op -> 4-op PackedMulAddI32x4Reg fusion must rehome dst InstructionScratch operand 2 -> 3"
        );

        let mut anchored = build(true, false);
        assert!(
            !fuse_packed_reg_ops(&mut anchored, &env, &packed_keys, |_| false),
            "must refuse 3-op -> 4-op fusion when another vreg is anchored on consumer"
        );

        let mut ec = build(false, true);
        assert!(
            !fuse_packed_reg_ops(&mut ec, &env, &packed_keys, |_| false),
            "must refuse fusion when consumer operand has early_clobber"
        );
    }

    #[test]
    fn fold_constant_branches_protects_spill_slot_vregs_and_inlined_obligations() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let gpr = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let callee = MachineId::new(2).unwrap();
        let ob = semantic_vocabulary::ObligationId::new(1).unwrap();

        let make_func = |cmp_has_inlined_ob: bool, dead_vreg_in_spill_slot: bool| {
            let mut cmp_prov = SelectedInstructionProvenance::default();
            if cmp_has_inlined_ob {
                cmp_prov.push_inlined_obligation(callee, ob);
            }
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mat_row, &[VirtualRegisterId(0)]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: Default::default(),
                        provenance: cmp_prov,
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (cmp_row.implicit_defs.as_slice()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            };
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(99),
                    },
                    constraint: keys.materialize_i64,
                    operands: make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            let local_storage_slots = if dead_vreg_in_spill_slot {
                vec![selected_instructions::SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(1),
                    },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(1),
                        },
                    ),
                }]
            } else {
                vec![]
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots,
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(5),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2].into(),
            }
        };

        // Positive case: folds branch, removes compare, prunes dead block & dead vreg.
        let mut func_ok = make_func(false, false);
        assert!(fold_constant_branches(
            &mut func_ok,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert_eq!(func_ok.blocks.len(), 2);
        assert_eq!(func_ok.blocks[0].instructions.len(), 1);

        // Compare carrying an inlined obligation must NOT be removed (branch still folds to Jump).
        let mut func_ob = make_func(true, false);
        assert!(fold_constant_branches(
            &mut func_ob,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert!(matches!(
            func_ob.blocks[0].terminator,
            SelectedTerminator::Jump { .. }
        ));
        assert!(
            func_ob.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
            "must not remove CompareI64Zero that carries inlined_obligations"
        );

        // Dead block defining a vreg referenced by LocalStorageSlotId::Spill must NOT be pruned.
        let mut func_spill = make_func(false, true);
        assert!(fold_constant_branches(
            &mut func_spill,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert!(
            func_spill
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(1)),
            "must not drop virtual register referenced by LocalStorageSlotId::Spill"
        );

        // fuse_compare_zero_branches must also refuse CompareI64Zero with inlined_obligations,
        // while fusing the clean twin into BranchIfNonZeroI64.
        let mut func_cbnz_ob = make_func(true, false);
        assert!(
            !fuse_compare_zero_branches(&mut func_cbnz_ob, &env, &keys),
            "must not fuse CompareI64Zero that carries inlined_obligations"
        );
        let mut func_cbnz_ok = make_func(false, false);
        assert!(
            fuse_compare_zero_branches(&mut func_cbnz_ok, &env, &keys),
            "clean CompareI64Zero should fuse into BranchIfNonZeroI64"
        );

        // Negative: CompareI64Zero with implicit_uses or early_clobber Use must not fuse.
        let mut func_cbnz_imp_use = make_func(false, false);
        func_cbnz_imp_use.blocks[0].instructions[1]
            .implicit_uses
            .push(env.constraint(keys.compare_i64).unwrap().implicit_defs[0]);
        assert!(
            !fuse_compare_zero_branches(&mut func_cbnz_imp_use, &env, &keys),
            "must not drop implicit_uses when fusing CompareI64Zero into BranchIfNonZeroI64"
        );
        let mut func_cbnz_early = make_func(false, false);
        func_cbnz_early.blocks[0].instructions[1].operands[0].early_clobber = true;
        assert!(
            !fuse_compare_zero_branches(&mut func_cbnz_early, &env, &keys),
            "must not fuse CompareI64Zero with early_clobber Use operand"
        );

        // Negative: work on CompareI64Zero must not cross an intervening AtomicFence barrier
        // when fold_constant_branches folds the branch into Jump.
        let mut func_work_fence = make_func(false, false);
        let op_id = semantic_vocabulary::OperationId::new(7).unwrap();
        func_work_fence.blocks[0].instructions[1]
            .provenance
            .operations
            .push(op_id);
        func_work_fence.blocks[0].instructions[1]
            .provenance
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units: 1,
            });
        func_work_fence.blocks[0]
            .instructions
            .push(SelectedInstruction {
                id: SelectedInstructionId(99),
                kind: SelectedInstructionKind::AtomicFence,
                constraint: keys.jump,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        assert!(fold_constant_branches(
            &mut func_work_fence,
            &env,
            &keys,
            |_| false,
            false
        ));
        assert!(
            func_work_fence.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
            "CompareI64Zero carrying work must not be deleted across AtomicFence"
        );
    }

    #[test]
    fn fold_known_widths_elides_zero_extend_u32_after_rotate_and_swap_bytes() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let gpr = copy_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v_src = VirtualRegisterId(0);
        let v_rot = VirtualRegisterId(1);
        let v_rot_zext = VirtualRegisterId(2);
        let v_swap = VirtualRegisterId(3);
        let v_swap_zext = VirtualRegisterId(4);
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: v_src,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_rot,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_rot_zext,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_swap,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_swap_zext,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::RotateRightI32Immediate { shift: 7 },
                        constraint: keys.extend_integer_word,
                        operands: make_operands(ext_row, &[v_src, v_rot]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ZeroExtendU32,
                        constraint: keys.copy_i64,
                        operands: make_operands(copy_row, &[v_rot, v_rot_zext]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::SwapBytesU32,
                        constraint: keys.extend_integer_word,
                        operands: make_operands(ext_row, &[v_src, v_swap]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ZeroExtendU32,
                        constraint: keys.copy_i64,
                        operands: make_operands(copy_row, &[v_swap, v_swap_zext]).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        assert!(fold_known_widths(
            &mut function,
            &env,
            &keys,
            |_| false,
            None,
            false,
        ));
        assert_eq!(
            function.blocks[0].instructions[1].kind,
            SelectedInstructionKind::CopyI64,
            "ZeroExtendU32 after RotateRightI32Immediate must fold to CopyI64"
        );
        assert_eq!(
            function.blocks[0].instructions[3].kind,
            SelectedInstructionKind::CopyI64,
            "ZeroExtendU32 after SwapBytesU32 must fold to CopyI64"
        );
    }

    #[test]
    fn fold_known_widths_propagates_block_parameter_widths_and_fails_closed() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr = copy_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

        let build = |right_is_u64: bool| {
            let v_cond = VirtualRegisterId(0);
            let v_u32 = VirtualRegisterId(1);
            let v_other = VirtualRegisterId(2);
            let v_param = VirtualRegisterId(3);
            let v_zext = VirtualRegisterId(4);
            let binding =
                |argument: VirtualRegisterId| selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        parameter: ValueId::new(9).unwrap(),
                        argument: ValueId::new(10).unwrap(),
                        scalar_type: u64_ty,
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter: v_param,
                    },
                };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_cond,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_u32,
                            class: gpr,
                            scalar_type: u32_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_other,
                            class: gpr,
                            scalar_type: if right_is_u64 { u64_ty } else { u32_ty },
                            origin: if right_is_u64 {
                                VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(3).unwrap(),
                                    parameter_index: 2,
                                }
                            } else {
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(1),
                                    operand: 0,
                                }
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_param,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                block: SelectedBlockId(1),
                                source_value: ValueId::new(9).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_zext,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: if right_is_u64 {
                            vec![]
                        } else {
                            vec![SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(42),
                                },
                                constraint: keys.materialize_i64,
                                operands: make_operands(mat_row, &[v_other]).into(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            }]
                        },
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(10),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: keys.conditional_branch,
                                operands: vec![selected_instructions::SelectedOperand {
                                    operand: 0,
                                    virtual_register: v_cond,
                                    class: gpr,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                }]
                                .into(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![binding(v_u32)],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                            when_zero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![binding(v_other)],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ZeroExtendU32,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[v_param, v_zext]).into(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        let mut narrow = build(false);
        assert!(fold_known_widths(
            &mut narrow,
            &env,
            &keys,
            |_| false,
            None,
            false,
        ));
        assert_eq!(
            narrow.blocks[1].instructions[0].kind,
            SelectedInstructionKind::CopyI64,
            "BlockParameter with all <=32-bit unsigned incoming args must fold ZeroExtendU32"
        );

        let mut wide = build(true);
        assert!(!fold_known_widths(
            &mut wide,
            &env,
            &keys,
            |_| false,
            None,
            false,
        ));
        assert_eq!(
            wide.blocks[1].instructions[0].kind,
            SelectedInstructionKind::ZeroExtendU32,
            "BlockParameter with an unknown u64 incoming arg must keep ZeroExtendU32"
        );
    }

    #[test]
    fn forward_split_store32_to_load64_forwards_edge_only_escaped_and_across_jump_edge() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let local_place = semantic_vocabulary::PlaceId::new(1).unwrap();
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: local_place,
        };
        let frame_address_key = keys.frame_address.unwrap();
        let store_key = keys.store.unwrap();
        let load64_key = keys.load64.unwrap();

        let make_func = |with_unknown_store: bool, split_across_jump: bool| {
            let v_zero = VirtualRegisterId(0);
            let v_tag = VirtualRegisterId(1);
            let v_ptr = VirtualRegisterId(2);
            let v_dst = VirtualRegisterId(3);
            let v_ext = VirtualRegisterId(4);
            let mut b0_insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    constraint: keys.materialize_i64,
                    operands: make_operands(
                        env.constraint(keys.materialize_i64).unwrap(),
                        &[v_zero],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot),
                        byte_offset: 0,
                    },
                    constraint: frame_address_key,
                    operands: make_operands(env.constraint(frame_address_key).unwrap(), &[v_ptr])
                        .into(),
                    implicit_uses: (env
                        .constraint(frame_address_key)
                        .unwrap()
                        .implicit_uses
                        .clone())
                    .into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Store {
                        byte_size: 8,
                        byte_offset: 0,
                    },
                    constraint: store_key,
                    operands: make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_zero])
                        .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Store {
                        byte_size: 4,
                        byte_offset: 0,
                    },
                    constraint: store_key,
                    operands: make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_tag])
                        .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let load_inst = SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                constraint: load64_key,
                operands: vec![selected_instructions::SelectedOperand {
                    operand: 0,
                    virtual_register: v_dst,
                    class: gpr,
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };
            if with_unknown_store {
                b0_insts.push(SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Store {
                        byte_size: 8,
                        byte_offset: 0,
                    },
                    constraint: store_key,
                    operands: make_operands(env.constraint(store_key).unwrap(), &[v_ext, v_zero])
                        .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            let ret_term = SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(7),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(2).unwrap(),
            };
            let blocks = if split_across_jump {
                let b0 = SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: b0_insts,
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(8),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::EdgeTransferContinuation,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: Some(
                                selected_instructions::SelectedStructuralCaseEdge {
                                    source:
                                        selected_instructions::SelectedCaseDispatchSource::Local {
                                            slot: local_slot,
                                        },
                                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                                    case_tag: 1,
                                    payloads: vec![],
                                    cleanup_actions: vec![],
                                },
                            ),
                            work: vec![],
                        },
                    },
                };
                let b1 = SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: BlockId::new(2).unwrap(),
                    },
                    instructions: vec![load_inst],
                    terminator: ret_term,
                };
                vec![b0, b1]
            } else {
                b0_insts.push(load_inst);
                let b0 = SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: b0_insts,
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(8),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: Some(
                                selected_instructions::SelectedStructuralCaseEdge {
                                    source:
                                        selected_instructions::SelectedCaseDispatchSource::Local {
                                            slot: local_slot,
                                        },
                                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                                    case_tag: 1,
                                    payloads: vec![],
                                    cleanup_actions: vec![],
                                },
                            ),
                            work: vec![],
                        },
                    },
                };
                let b1 = SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: ret_term,
                };
                vec![b0, b1]
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_zero,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_tag,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_ptr,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_dst,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(6),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_ext,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: blocks.into(),
            }
        };

        // 1. Same-block forwarding on an edge_only_escaped slot succeeds but does NOT return it for DSE.
        let mut func_same = make_func(false, false);
        let mut next_inst = 100;
        let mut next_vreg = 100;
        let mut deleted = Vec::new();
        let dse_slots = forward_split_store32_to_load64(
            &mut func_same,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted.push(id),
        );
        assert!(
            dse_slots.is_empty(),
            "edge_only_escaped slot must not be returned for DSE"
        );
        assert_eq!(deleted, vec![SelectedInstructionId(6)]);
        assert!(
            func_same.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32)
        );

        // 2. Negative: unrelated non-local pointer store invalidates the edge_only_escaped slot.
        let mut func_clob = make_func(true, false);
        let mut deleted_clob = Vec::new();
        let _ = forward_split_store32_to_load64(
            &mut func_clob,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted_clob.push(id),
        );
        assert!(
            deleted_clob.is_empty(),
            "unrelated pointer store must invalidate edge_only_escaped slot"
        );

        // 3. Single-predecessor Jump edge carries stores32 into EdgeTransfer block.
        let mut func_edge = make_func(false, true);
        let mut deleted_edge = Vec::new();
        let dse_edge = forward_split_store32_to_load64(
            &mut func_edge,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_inst,
            &mut next_vreg,
            |id| deleted_edge.push(id),
        );
        assert_eq!(
            dse_edge,
            vec![local_slot],
            "EdgeTransferContinuation slot has materialized loads so it is eligible for DSE"
        );
        assert_eq!(deleted_edge, vec![SelectedInstructionId(6)]);
        assert_eq!(
            func_edge.blocks[1].instructions[0].kind,
            SelectedInstructionKind::ZeroExtendU32,
            "single-predecessor Jump edge must forward split stores into EdgeTransfer load"
        );
    }

    #[test]
    fn forward_local_store32_and_packed_stores_to_scalar_loads_on_aarch64() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let vec_ty = packed_vector_scalar_type();
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let frame_key = keys.frame_address.unwrap();
        let store_key = keys.store.unwrap();
        let load32_key = keys.load32.unwrap();
        let load64_key = keys.load64.unwrap();
        let pstore64_key = keys.packed_store_64.unwrap();
        let pstore32_key = keys.packed_store_32.unwrap();
        let ret_key = keys.return_unit;

        let make_func = |store_inst: SelectedInstruction, load_inst: SelectedInstruction| {
            let v_ptr = VirtualRegisterId(0);
            let v_gpr_in = VirtualRegisterId(1);
            let v_vec_in = VirtualRegisterId(2);
            let v_dst = VirtualRegisterId(3);
            let block = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(local_slot),
                            byte_offset: 0,
                        },
                        constraint: frame_key,
                        operands: make_operands(env.constraint(frame_key).unwrap(), &[v_ptr])
                            .into(),
                        implicit_uses: (env.constraint(frame_key).unwrap().implicit_uses.clone())
                            .into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    store_inst,
                    load_inst,
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 16,
                        alignment: 16,
                        reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_ptr,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_gpr_in,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_vec_in,
                            class: vec128,
                            scalar_type: vec_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_dst,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![block].into(),
            }
        };

        // 1. Store(4) -> Load32 forwards directly to ZeroExtendU32.
        let mut f_s32 = make_func(
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                constraint: store_key,
                operands: make_operands(
                    env.constraint(store_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: make_operands(
                    env.constraint(load32_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        let (mut next_i, mut next_v) = (10u32, 10u32);
        let fwd = forward_split_store32_to_load64(
            &mut f_s32,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_i,
            &mut next_v,
            |_| {},
        );
        assert_eq!(fwd, vec![local_slot]);
        assert!(
            f_s32.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32),
            "Store(4) -> Load32 must forward to ZeroExtendU32"
        );

        // 2. PackedStore64 -> Load64 forwards directly to PackedToGpr64 on AArch64.
        let mut f_p64 = make_func(
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
                constraint: pstore64_key,
                operands: make_operands(
                    env.constraint(pstore64_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: make_operands(
                    env.constraint(load64_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        let fwd64 = forward_split_store32_to_load64(
            &mut f_p64,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_i,
            &mut next_v,
            |_| {},
        );
        assert_eq!(fwd64, vec![local_slot]);
        assert!(
            f_p64.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::PackedToGpr64),
            "PackedStore64 -> Load64 must forward to PackedToGpr64 on AArch64"
        );

        // 3. PackedStore32 -> Load32 forwards to PackedToGpr64 + ZeroExtendU32 on AArch64.
        let mut f_p32 = make_func(
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
                constraint: pstore32_key,
                operands: make_operands(
                    env.constraint(pstore32_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: make_operands(
                    env.constraint(load32_key).unwrap(),
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        let fwd32 = forward_split_store32_to_load64(
            &mut f_p32,
            &env,
            &keys,
            &packed_keys,
            vec128,
            gpr,
            |_| false,
            &mut next_i,
            &mut next_v,
            |_| {},
        );
        assert_eq!(fwd32, vec![local_slot]);
        assert!(
            f_p32.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::PackedToGpr64)
                && f_p32.blocks[0]
                    .instructions
                    .iter()
                    .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32),
            "PackedStore32 -> Load32 must forward to PackedToGpr64 + ZeroExtendU32 on AArch64"
        );
    }

    #[test]
    fn fuse_compare_zero_branches_collapses_cset_cbnz_pair_and_respects_multi_use() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let cset_row = env.constraint(keys.materialize_boolean).unwrap();
        let cbz_key = keys.branch_if_zero.unwrap();
        let cbz_row = env.constraint(cbz_key).unwrap();

        let make_func = |extra_use_in_succ: bool| {
            let v_in = VirtualRegisterId(0);
            let v_bool = VirtualRegisterId(1);
            let v_out = VirtualRegisterId(2);
            let succ_insts = if extra_use_in_succ {
                vec![SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: make_operands(
                        env.constraint(keys.copy_i64).unwrap(),
                        &[v_bool, v_out],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                }]
            } else {
                vec![]
            };
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: make_operands(cmp_row, &[v_in]).into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: keys.materialize_boolean,
                        operands: make_operands(cset_row, &[v_bool]).into(),
                        implicit_uses: (cset_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cset_row.implicit_defs.as_slice()).into(),
                        clobbers: (cset_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::BranchIfNonZeroI64,
                        constraint: cbz_key,
                        operands: make_operands(cbz_row, &[v_bool]).into(),
                        implicit_uses: (cbz_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cbz_row.implicit_defs.as_slice()).into(),
                        clobbers: (cbz_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let ret_block = |id: u32, src: u64, inst_id: u32, edge: u64, insts| SelectedBlock {
                id: SelectedBlockId(id),
                origin: SelectedBlockOrigin::Source(BlockId::new(src).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(inst_id),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(edge).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_in,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_bool,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_out,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(10),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    b0,
                    ret_block(1, 2, 4, 3, succ_insts),
                    ret_block(2, 3, 5, 4, vec![]),
                ]
                .into(),
            }
        };

        // Positive: single-use `cmp0 + cset eq + cbnz` collapses to `cbz` on `v_in` with swapped targets.
        let mut f_ok = make_func(false);
        assert!(fuse_compare_zero_branches(&mut f_ok, &env, &keys));
        assert!(f_ok.blocks[0].instructions.is_empty());
        assert!(matches!(
            &f_ok.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                && instruction.operands[0].virtual_register == VirtualRegisterId(0)
                && when_zero.block == SelectedBlockId(1)
                && when_nonzero.block == SelectedBlockId(2)
        ));

        // Negative: when `v_bool` is also read in a successor, do not delete `cset`.
        let mut f_multi = make_func(true);
        assert!(!fuse_compare_zero_branches(&mut f_multi, &env, &keys));
        assert_eq!(f_multi.blocks[0].instructions.len(), 2);
    }
}
