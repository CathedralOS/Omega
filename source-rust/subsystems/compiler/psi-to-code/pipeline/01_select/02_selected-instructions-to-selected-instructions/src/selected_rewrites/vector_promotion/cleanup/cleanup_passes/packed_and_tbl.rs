//! Post-promotion packed-register fusions, x86-64 TBL index sanitization and
//! Q15 saturating multiply-high clamp elision, and AArch64 128-bit frame
//! transfer pairing (`ldp q` / `stp q`).

use super::*;

fn rewrite_instruction_row(
    instruction: &mut SelectedInstruction,
    kind: SelectedInstructionKind,
    constraint: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    operands: &[VirtualRegisterId],
) {
    instruction.kind = kind;
    instruction.constraint = constraint;
    instruction.operands = make_operands(row, operands).into();
    instruction.implicit_uses = row.implicit_uses.as_slice().into();
    instruction.implicit_defs = row.implicit_defs.as_slice().into();
    instruction.clobbers = row.clobbers.as_slice().into();
}

fn can_transfer_producers(
    instructions: &[SelectedInstruction],
    producers: &[usize],
    consumer_index: usize,
) -> bool {
    if !instructions[consumer_index]
        .provenance
        .work_settles_only_claimed_sites()
    {
        return false;
    }
    for &producer_index in producers {
        if producer_index >= consumer_index {
            return false;
        }
        let producer = &instructions[producer_index];
        if producer.provenance.has_any_obligations()
            || !producer.provenance.edges_slice().is_empty()
            || !producer.provenance.work_settles_only_claimed_sites()
        {
            return false;
        }
        if !producer.provenance.work_slice().is_empty()
            && instructions[producer_index + 1..consumer_index]
                .iter()
                .any(|mid| {
                    mid.kind.effect().may_trap
                        || mid.kind.is_call_or_barrier()
                        || mid.provenance.has_any_obligations()
                })
        {
            return false;
        }
    }
    true
}

fn registers_redefined_between(
    instructions: &[SelectedInstruction],
    producer_index: usize,
    consumer_index: usize,
    source_registers: &[VirtualRegisterId],
) -> bool {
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
}

fn transfer_producers(
    instructions: &mut [SelectedInstruction],
    producers: &[usize],
    consumer_index: usize,
) {
    for &producer_index in producers {
        let producer_provenance = std::mem::take(&mut instructions[producer_index].provenance);
        merge_provenance_into(
            &mut instructions[consumer_index].provenance,
            producer_provenance,
        );
    }
}

fn try_fuse_pair_producers(
    block: &mut SelectedBlock,
    consumer_index: usize,
    operand_class: RegisterClassId,
    target_row: Option<(RegisterConstraintKey, &RegisterInstructionConstraint)>,
    producers: [(usize, VirtualRegisterId); 2],
    (fused_kind, fused_operands): (SelectedInstructionKind, &[VirtualRegisterId]),
    clobbers_safe_at: &impl Fn(&SelectedBlock, usize, &[register_model::RegisterUnitId]) -> bool,
) -> bool {
    let Some((key, row)) = target_row else {
        return false;
    };
    let [(left_index, left_source), (right_index, right_source)] = producers;
    if row.operands[0].class != operand_class
        || registers_redefined_between(
            &block.instructions,
            left_index,
            consumer_index,
            &[left_source],
        )
        || registers_redefined_between(
            &block.instructions,
            right_index,
            consumer_index,
            &[right_source],
        )
        || !clobbers_safe_at(block, consumer_index, &row.clobbers)
        || !can_transfer_producers(
            &block.instructions,
            &[left_index, right_index],
            consumer_index,
        )
    {
        return false;
    }
    rewrite_instruction_row(
        &mut block.instructions[consumer_index],
        fused_kind,
        key,
        row,
        fused_operands,
    );
    transfer_producers(
        &mut block.instructions,
        &[left_index, right_index],
        consumer_index,
    );
    true
}

fn try_fuse_widen_pair(
    block: &mut SelectedBlock,
    consumer_index: usize,
    operand_class: RegisterClassId,
    target_row: Option<(RegisterConstraintKey, &RegisterInstructionConstraint)>,
    widen_defs: &StampMap<(usize, VirtualRegisterId)>,
    fused_kind: SelectedInstructionKind,
    clobbers_safe_at: &impl Fn(&SelectedBlock, usize, &[register_model::RegisterUnitId]) -> bool,
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    let (left, right, third, destination) = {
        let instruction = &block.instructions[consumer_index];
        let operand_count = instruction.operands.len();
        (
            instruction.operands[0].virtual_register,
            instruction.operands[1].virtual_register,
            (operand_count == 4).then(|| instruction.operands[2].virtual_register),
            instruction.operands[operand_count - 1].virtual_register,
        )
    };
    if left == right {
        return None;
    }
    let (&(left_index, left_source), &(right_index, right_source)) =
        (widen_defs.get(left.0)?, widen_defs.get(right.0)?);
    let fused_operands_3 = [left_source, right_source, destination];
    let fused_operands_4 = [
        left_source,
        right_source,
        third.unwrap_or(destination),
        destination,
    ];
    let fused_operands: &[VirtualRegisterId] = if third.is_some() {
        &fused_operands_4
    } else {
        &fused_operands_3
    };
    try_fuse_pair_producers(
        block,
        consumer_index,
        operand_class,
        target_row,
        [(left_index, left_source), (right_index, right_source)],
        (fused_kind, fused_operands),
        clobbers_safe_at,
    )
    .then_some((left_source, right_source))
}

fn try_fuse_counted_pair(
    block: &mut SelectedBlock,
    consumer_index: usize,
    operand_class: RegisterClassId,
    target_row: Option<(RegisterConstraintKey, &RegisterInstructionConstraint)>,
    counted_defs: &StampMap<(usize, u8, VirtualRegisterId)>,
    build_kind: impl FnOnce(u8) -> SelectedInstructionKind,
    clobbers_safe_at: &impl Fn(&SelectedBlock, usize, &[register_model::RegisterUnitId]) -> bool,
) -> bool {
    let (left, right, destination) = {
        let instruction = &block.instructions[consumer_index];
        (
            instruction.operands[0].virtual_register,
            instruction.operands[1].virtual_register,
            instruction.operands[2].virtual_register,
        )
    };
    if left == right {
        return false;
    }
    let (
        Some(&(left_index, left_count, left_source)),
        Some(&(right_index, right_count, right_source)),
    ) = (counted_defs.get(left.0), counted_defs.get(right.0))
    else {
        return false;
    };
    left_count == right_count
        && try_fuse_pair_producers(
            block,
            consumer_index,
            operand_class,
            target_row,
            [(left_index, left_source), (right_index, right_source)],
            (
                build_kind(left_count),
                &[left_source, right_source, destination],
            ),
            clobbers_safe_at,
        )
}

fn try_fuse_mul_accumulate(
    block: &mut SelectedBlock,
    consumer_index: usize,
    operand_class: RegisterClassId,
    target_row: Option<(RegisterConstraintKey, &RegisterInstructionConstraint)>,
    mul_defs: &StampMap<(usize, VirtualRegisterId, VirtualRegisterId)>,
    (commutative, fused_kind): (bool, SelectedInstructionKind),
    (origin_index, rehomed_origins, clobbers_safe_at): (
        &selected_instructions::compaction::OriginInstructionIndex,
        &mut Vec<(VirtualRegisterId, SelectedInstructionId, u16)>,
        &impl Fn(&SelectedBlock, usize, &[register_model::RegisterUnitId]) -> bool,
    ),
) -> bool {
    let Some((key, row)) = target_row else {
        return false;
    };
    if row.operands[0].class != operand_class {
        return false;
    }
    let (left, right, destination, consumer_id) = {
        let instruction = &block.instructions[consumer_index];
        (
            instruction.operands[0].virtual_register,
            instruction.operands[1].virtual_register,
            instruction.operands[2].virtual_register,
            instruction.id,
        )
    };
    let matched = if let Some(&(mul_index, first_factor, second_factor)) = mul_defs.get(right.0) {
        Some((mul_index, first_factor, second_factor, left))
    } else if commutative
        && let Some(&(mul_index, first_factor, second_factor)) = mul_defs.get(left.0)
    {
        Some((mul_index, first_factor, second_factor, right))
    } else {
        None
    };
    let Some((mul_index, first_factor, second_factor, accumulator)) = matched else {
        return false;
    };
    if origin_index.has_other(consumer_id, destination)
        || registers_redefined_between(
            &block.instructions,
            mul_index,
            consumer_index,
            &[first_factor, second_factor],
        )
        || !clobbers_safe_at(block, consumer_index, &row.clobbers)
        || !can_transfer_producers(&block.instructions, &[mul_index], consumer_index)
    {
        return false;
    }
    rehomed_origins.push((destination, consumer_id, 3));
    rewrite_instruction_row(
        &mut block.instructions[consumer_index],
        fused_kind,
        key,
        row,
        &[first_factor, second_factor, accumulator, destination],
    );
    transfer_producers(&mut block.instructions, &[mul_index], consumer_index);
    true
}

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
        key.filter(|_| is_aarch64).and_then(|key| {
            environment
                .constraint(key)
                .filter(|row| clean_row_effects(row, expected_operands))
                .map(|row| (key, row))
        })
    };
    let fma_target = neon_constraint(packed_keys.fma_f32x4_reg, 4);
    let mla16_target = neon_constraint(packed_keys.mul_add_i16x8_reg, 4);
    let uaddl_target = neon_constraint(packed_keys.abs_diff_i16x8_reg, 3);
    let pack_target = packed_keys
        .round_pack_i32x4_pair_to_i16x8_reg
        .and_then(|key| {
            environment
                .constraint(key)
                .filter(|row| clean_row_effects(row, 3))
                .map(|row| (key, row))
        });
    let narrow_pair_target = neon_constraint(packed_keys.narrow_pair_i16x8_to_u8x16_reg, 3);
    let narrow_u8x8_target = neon_constraint(Some(packed_keys.narrow_u8x8_reg), 2);
    if fma_target.is_none()
        && mla16_target.is_none()
        && uaddl_target.is_none()
        && pack_target.is_none()
        && narrow_pair_target.is_none()
        && narrow_u8x8_target.is_none()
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

        for instruction_index in 0..block.instructions.len() {
            // `PackedConcatU8x8Reg` marks its Def operand `early_clobber` on AArch64;
            // fusing it into the paired `sqrshrun` form replaces the constraint with
            // `narrow_pair_target` (which uses q30/q31 scratch verified by `clobbers_safe_at`).
            let allow_def_early_clobber = is_aarch64
                && matches!(
                    block.instructions[instruction_index].kind,
                    SelectedInstructionKind::PackedConcatU8x8Reg
                );
            if !inst_is_unconstrained(
                &block.instructions[instruction_index],
                allow_def_early_clobber,
            ) {
                continue;
            }
            let (kind, operand_count, operand_class) = {
                let instruction = &block.instructions[instruction_index];
                (
                    instruction.kind,
                    instruction.operands.len(),
                    instruction.operands[0].class,
                )
            };
            let trackable_producer =
                |instruction: &SelectedInstruction, destination: VirtualRegisterId| -> bool {
                    instruction.provenance.edges_slice().is_empty()
                        && !instruction.provenance.has_any_obligations()
                        && instruction.provenance.work_settles_only_claimed_sites()
                        && !is_multi_def(destination)
                        && use_counts.get(destination.0).copied() == Some(1)
                };
            match kind {
                SelectedInstructionKind::PackedMulI32x4Reg if is_aarch64 && operand_count == 3 => {
                    let instruction = &block.instructions[instruction_index];
                    let first_operand = instruction.operands[0].virtual_register;
                    let second_operand = instruction.operands[1].virtual_register;
                    let destination = instruction.operands[2].virtual_register;
                    if trackable_producer(instruction, destination) {
                        mul_defs.insert(
                            destination.0,
                            (instruction_index, first_operand, second_operand),
                        );
                    }
                }
                SelectedInstructionKind::PackedMulI16x8Reg if is_aarch64 && operand_count == 3 => {
                    let (first_operand, second_operand, destination) = {
                        let instruction = &block.instructions[instruction_index];
                        (
                            instruction.operands[0].virtual_register,
                            instruction.operands[1].virtual_register,
                            instruction.operands[2].virtual_register,
                        )
                    };
                    if let Some((left_source, right_source)) = try_fuse_widen_pair(
                        block,
                        instruction_index,
                        operand_class,
                        uaddl_target,
                        &widen_u8x8_defs,
                        SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg,
                        &clobbers_safe_at,
                    ) {
                        changed = true;
                        if trackable_producer(&block.instructions[instruction_index], destination) {
                            umull_defs.insert(
                                destination.0,
                                (instruction_index, left_source, right_source),
                            );
                        }
                    } else if trackable_producer(
                        &block.instructions[instruction_index],
                        destination,
                    ) {
                        mul16_defs.insert(
                            destination.0,
                            (instruction_index, first_operand, second_operand),
                        );
                    }
                }
                SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
                    if is_aarch64 && operand_count == 3 =>
                {
                    let instruction = &block.instructions[instruction_index];
                    let first_operand = instruction.operands[0].virtual_register;
                    let second_operand = instruction.operands[1].virtual_register;
                    let destination = instruction.operands[2].virtual_register;
                    if trackable_producer(instruction, destination) {
                        umull_defs.insert(
                            destination.0,
                            (instruction_index, first_operand, second_operand),
                        );
                    }
                }
                SelectedInstructionKind::PackedMulAddI16x8Reg
                    if is_aarch64 && operand_count == 4 =>
                {
                    if try_fuse_widen_pair(
                        block,
                        instruction_index,
                        operand_class,
                        mla16_target,
                        &widen_u8x8_defs,
                        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
                        &clobbers_safe_at,
                    )
                    .is_some()
                    {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
                    if is_aarch64 && operand_count == 2 =>
                {
                    let instruction = &block.instructions[instruction_index];
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    if trackable_producer(instruction, destination) {
                        widen_u8x8_defs.insert(destination.0, (instruction_index, source));
                    }
                }
                SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
                    if is_aarch64 && operand_count == 2 =>
                {
                    let instruction = &block.instructions[instruction_index];
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    if trackable_producer(instruction, destination) {
                        widen_high_u8x16_defs.insert(destination.0, (instruction_index, source));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { count }
                    if rounding_pack_counts.contains(&count) && operand_count == 2 =>
                {
                    let instruction = &block.instructions[instruction_index];
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    if trackable_producer(instruction, destination) {
                        srshr_defs.insert(destination.0, (instruction_index, count, source));
                    }
                }
                SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                    if is_aarch64 && (1..=8).contains(&count) && operand_count == 2 =>
                {
                    let instruction = &block.instructions[instruction_index];
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    if trackable_producer(instruction, destination) {
                        sshr16_defs.insert(destination.0, (instruction_index, count, source));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                    count,
                } if is_aarch64 && (1..=8).contains(&count) && operand_count == 2 => {
                    let instruction = &block.instructions[instruction_index];
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    if trackable_producer(instruction, destination) {
                        sqrshrun16_defs.insert(destination.0, (instruction_index, count, source));
                    }
                }
                SelectedInstructionKind::PackedAddU32x4Reg if operand_count == 3 => {
                    if try_fuse_mul_accumulate(
                        block,
                        instruction_index,
                        operand_class,
                        fma_target,
                        &mul_defs,
                        (true, SelectedInstructionKind::PackedMulAddI32x4Reg),
                        (&origin_index, &mut rehomed_origins, &clobbers_safe_at),
                    ) {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedAddI16x8Reg
                    if is_aarch64 && operand_count == 3 =>
                {
                    if try_fuse_widen_pair(
                        block,
                        instruction_index,
                        operand_class,
                        uaddl_target,
                        &widen_u8x8_defs,
                        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg,
                        &clobbers_safe_at,
                    )
                    .is_some()
                        || try_fuse_widen_pair(
                            block,
                            instruction_index,
                            operand_class,
                            uaddl_target,
                            &widen_high_u8x16_defs,
                            SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg,
                            &clobbers_safe_at,
                        )
                        .is_some()
                        || try_fuse_mul_accumulate(
                            block,
                            instruction_index,
                            operand_class,
                            mla16_target,
                            &umull_defs,
                            (true, SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg),
                            (&origin_index, &mut rehomed_origins, &clobbers_safe_at),
                        )
                        || try_fuse_mul_accumulate(
                            block,
                            instruction_index,
                            operand_class,
                            mla16_target,
                            &mul16_defs,
                            (true, SelectedInstructionKind::PackedMulAddI16x8Reg),
                            (&origin_index, &mut rehomed_origins, &clobbers_safe_at),
                        )
                    {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedSubI16x8Reg
                    if is_aarch64 && operand_count == 3 =>
                {
                    if try_fuse_mul_accumulate(
                        block,
                        instruction_index,
                        operand_class,
                        mla16_target,
                        &mul16_defs,
                        (false, SelectedInstructionKind::PackedMulSubI16x8Reg),
                        (&origin_index, &mut rehomed_origins, &clobbers_safe_at),
                    ) {
                        changed = true;
                    }
                }
                // `sub.4s(minuend, mul.4s(lhs, rhs))` -> `mls.4s`. Wrapping i32 lanes make the
                // fused form bit-exact. Only the subtrahend may be the product: `mls` computes
                // `minuend - lhs * rhs`, never `lhs * rhs - minuend`. Float `fmul` + `fsub`
                // never reach this arm because fusing them would skip an intermediate rounding.
                SelectedInstructionKind::PackedSubI32x4Reg
                    if is_aarch64 && operand_count == 3 =>
                {
                    if try_fuse_mul_accumulate(
                        block,
                        instruction_index,
                        operand_class,
                        fma_target,
                        &mul_defs,
                        (false, SelectedInstructionKind::PackedMulSubI32x4Reg),
                        (&origin_index, &mut rehomed_origins, &clobbers_safe_at),
                    ) {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
                    if operand_count == 3 =>
                {
                    if try_fuse_counted_pair(
                        block,
                        instruction_index,
                        operand_class,
                        pack_target,
                        &srshr_defs,
                        |count| {
                            SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
                                count,
                            }
                        },
                        &clobbers_safe_at,
                    ) {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                    if operand_count == 3 =>
                {
                    if try_fuse_counted_pair(
                        block,
                        instruction_index,
                        operand_class,
                        narrow_pair_target,
                        &sshr16_defs,
                        |count| {
                            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                                count,
                            }
                        },
                        &clobbers_safe_at,
                    ) {
                        changed = true;
                    }
                }
                SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
                    if operand_count == 2 =>
                {
                    if let Some((key, row)) = narrow_u8x8_target
                        && row.operands[0].class == operand_class
                    {
                        let (source, destination) = {
                            let instruction = &block.instructions[instruction_index];
                            (
                                instruction.operands[0].virtual_register,
                                instruction.operands[1].virtual_register,
                            )
                        };
                        if let Some(&(shift_index, count, raw_source)) = sshr16_defs.get(source.0)
                            && !registers_redefined_between(
                                &block.instructions,
                                shift_index,
                                instruction_index,
                                &[raw_source],
                            )
                            && clobbers_safe_at(block, instruction_index, &row.clobbers)
                            && can_transfer_producers(
                                &block.instructions,
                                &[shift_index],
                                instruction_index,
                            )
                        {
                            rewrite_instruction_row(
                                &mut block.instructions[instruction_index],
                                SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                                    count,
                                },
                                key,
                                row,
                                &[raw_source, destination],
                            );
                            transfer_producers(
                                &mut block.instructions,
                                &[shift_index],
                                instruction_index,
                            );
                            changed = true;
                        }
                    }
                }
                SelectedInstructionKind::PackedConcatU8x8Reg
                    if is_aarch64 && operand_count == 3 =>
                {
                    if try_fuse_counted_pair(
                        block,
                        instruction_index,
                        operand_class,
                        narrow_pair_target,
                        &sqrshrun16_defs,
                        |count| {
                            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                                count,
                            }
                        },
                        &clobbers_safe_at,
                    ) {
                        changed = true;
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
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        for (destination, inst_id, new_operand) in rehomed_origins {
            if let Some(register_index) = contracts.vreg_index(destination)
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut contracts.virtual_registers[register_index].origin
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
                if let Some(&block_index) = block_index_by_id.get(block.0) {
                    def_sites.insert(
                        vreg.id.0,
                        DefSite::BlockStart {
                            block_idx: block_index,
                        },
                    );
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
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (instruction_position, inst) in block.instructions.iter().enumerate() {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && !is_multi_def(operand.virtual_register)
                {
                    def_sites.get_or_insert_with(operand.virtual_register.0, || {
                        DefSite::AfterInst {
                            block_idx: block_index,
                            inst_pos: instruction_position,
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
                        && let Some(&low_constant) = const_gpr.get(low_part.0)
                        && bytes_already_valid(low_constant)
                    {
                        already_sanitized.insert(destination.0);
                        if low_constant & high_bits == 0 {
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
                        && let (Some(&low_constant), Some(&high_constant)) =
                            (const_gpr.get(low_part.0), const_gpr.get(high_part.0))
                        && bytes_already_valid(low_constant)
                        && bytes_already_valid(high_constant)
                    {
                        already_sanitized.insert(destination.0);
                        if (low_constant | high_constant) & high_bits == 0 {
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
        let (block_index, inst_position) = match site {
            DefSite::AfterInst {
                block_idx,
                inst_pos,
            } => (block_idx, inst_pos + 1),
            DefSite::BlockStart { block_idx } => (block_idx, 0),
        };
        if has_settlements && settled_blocks.contains(function.blocks[block_index].id.0) {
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
        insertions.push((block_index, inst_position, san_inst));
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
                    rewrite_instruction_row(
                        inst,
                        SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                        key,
                        row,
                        &[table, destination],
                    );
                    changed = true;
                    continue;
                }
                if raw_row
                    .clobbers
                    .iter()
                    .all(|unit| inst.clobbers.contains(unit))
                {
                    rewrite_instruction_row(
                        inst,
                        SelectedInstructionKind::PackedTblU8x16RawReg,
                        raw_key,
                        raw_row,
                        &[table, mapped_idx, destination],
                    );
                    changed = true;
                }
            }
        }
    }
    if !insertions.is_empty() {
        insertions.reverse();
        if insertions.len() > 1
            && !insertions
                .is_sorted_by_key(|&(block_index, inst_position, _)| (block_index, inst_position))
        {
            insertions.sort_by_key(|&(block_index, inst_position, _)| (block_index, inst_position));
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
                rewrite_instruction_row(
                    inst,
                    new_kind,
                    new_key,
                    new_row,
                    &[left_register, right_register, destination],
                );
                changed = true;
            }
        }
    }
    changed
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameTransferDirection {
    Load,
    Store,
}

fn inst_is_pairable_frame_transfer(instruction: &SelectedInstruction) -> bool {
    instruction.operands.len() == 2
        && instruction.provenance.edges_slice().is_empty()
        && instruction.provenance.work_settles_only_claimed_sites()
        && instruction.implicit_defs.is_empty()
        && instruction.clobbers.is_empty()
        && instruction
            .operands
            .iter()
            .all(|operand| operand.fixed_view.is_none() && operand.tied_to.is_none())
}

fn touches_vreg(instruction: &SelectedInstruction, register: VirtualRegisterId) -> bool {
    instruction
        .operands
        .iter()
        .any(|operand| operand.virtual_register == register)
}

fn defines_vreg(instruction: &SelectedInstruction, register: VirtualRegisterId) -> bool {
    instruction.operands.iter().any(|operand| {
        operand.virtual_register == register
            && matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            )
    })
}

fn merge_paired_provenance(
    destination: &mut SelectedInstructionProvenance,
    source: SelectedInstructionProvenance,
) {
    for value in source.values_slice() {
        if !destination.values_slice().contains(value) {
            destination.extend_values([*value]);
        }
    }
    merge_provenance_into(destination, source);
}

fn has_ordered_evidence(instruction: &SelectedInstruction) -> bool {
    instruction.provenance.has_any_obligations() || !instruction.provenance.work_slice().is_empty()
}

/// Attempts to pair `block.instructions[first_index]` with a consecutive 16-byte
/// frame transfer in the same slot within `MAX_PAIR_WINDOW` instructions.
/// Loads hoist the second transfer to `first_index` (allowing intervening reads);
/// stores sink the first transfer to `second_index` (requiring memory-free gaps).
fn try_pair_frame_transfer(
    block: &mut SelectedBlock,
    first_index: usize,
    direction: FrameTransferDirection,
    target_row: Option<(RegisterConstraintKey, &RegisterInstructionConstraint)>,
    (consumed, removed): (&mut [bool], &mut [bool]),
    (def_counts, can_drop_scratch): (
        &StampMap<u32>,
        &impl Fn(VirtualRegisterId, SelectedInstructionId) -> bool,
    ),
    (mem_remap_entries, vreg_rebinds, dropped_scratch_vregs): (
        &mut Vec<(SelectedInstructionId, (bool, SelectedInstructionId))>,
        &mut Vec<(
            VirtualRegisterId,
            SelectedInstructionId,
            SelectedInstructionId,
            u16,
        )>,
        &mut Vec<(VirtualRegisterId, SelectedInstructionId)>,
    ),
) -> bool {
    const MAX_PAIR_WINDOW: usize = 12;

    let Some((key, row)) = target_row else {
        return false;
    };
    let extract_frame = |kind: SelectedInstructionKind| match direction {
        FrameTransferDirection::Load => {
            if let SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset } = kind {
                Some((slot, byte_offset))
            } else {
                None
            }
        }
        FrameTransferDirection::Store => {
            if let SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } = kind {
                Some((slot, byte_offset))
            } else {
                None
            }
        }
    };
    let Some((first_slot, first_offset)) = extract_frame(block.instructions[first_index].kind)
    else {
        return false;
    };
    if block.instructions[first_index].operands[0].class != row.operands[0].class
        || block.instructions[first_index].operands[1].class != row.operands[2].class
    {
        return false;
    }
    let first_data = block.instructions[first_index].operands[0].virtual_register;
    let first_scratch = block.instructions[first_index].operands[1].virtual_register;
    let first_id = block.instructions[first_index].id;
    if direction == FrameTransferDirection::Store && !can_drop_scratch(first_scratch, first_id) {
        return false;
    }
    let first_has_evidence = has_ordered_evidence(&block.instructions[first_index]);
    let limit = (first_index + 1 + MAX_PAIR_WINDOW).min(block.instructions.len());
    let memory_allowed = |memory: selected_instructions::MemoryEffect| match direction {
        FrameTransferDirection::Load => matches!(
            memory,
            selected_instructions::MemoryEffect::None | selected_instructions::MemoryEffect::Read
        ),
        FrameTransferDirection::Store => memory == selected_instructions::MemoryEffect::None,
    };

    for second_index in (first_index + 1)..limit {
        if consumed[second_index] || removed[second_index] {
            continue;
        }
        if let Some((second_slot, second_offset)) =
            extract_frame(block.instructions[second_index].kind)
            && inst_is_pairable_frame_transfer(&block.instructions[second_index])
            && second_slot == first_slot
            && block.instructions[second_index].operands[0].class == row.operands[1].class
            && block.instructions[second_index].operands[1].class == row.operands[2].class
        {
            let second_data = block.instructions[second_index].operands[0].virtual_register;
            let second_scratch = block.instructions[second_index].operands[1].virtual_register;
            let second_id = block.instructions[second_index].id;
            let pair = if first_offset.checked_add(16) == Some(second_offset) {
                Some((first_offset, first_data, second_data))
            } else if second_offset.checked_add(16) == Some(first_offset) {
                Some((second_offset, second_data, first_data))
            } else {
                None
            };
            let move_has_evidence = match direction {
                FrameTransferDirection::Load => {
                    has_ordered_evidence(&block.instructions[second_index])
                }
                FrameTransferDirection::Store => first_has_evidence,
            };
            let registers_compatible = match direction {
                FrameTransferDirection::Load => {
                    first_data != second_data
                        && second_data != first_scratch
                        && second_scratch != first_scratch
                        && second_scratch != first_data
                        && second_scratch != second_data
                        && can_drop_scratch(second_scratch, second_id)
                }
                FrameTransferDirection::Store => {
                    first_data != second_scratch
                        && first_scratch != second_data
                        && first_scratch != second_scratch
                }
            };
            if let Some((low_offset, low_register, high_register)) = pair
                && registers_compatible
                && (first_index + 1..second_index).all(|between_index| {
                    if removed[between_index] {
                        return true;
                    }
                    let mid = &block.instructions[between_index];
                    let effect = mid.kind.effect();
                    let register_safe = match direction {
                        FrameTransferDirection::Load => !touches_vreg(mid, second_data),
                        FrameTransferDirection::Store => !defines_vreg(mid, first_data),
                    };
                    memory_allowed(effect.memory)
                        && !effect.may_trap
                        && !mid.kind.is_call_or_barrier()
                        && (!move_has_evidence || !has_ordered_evidence(mid))
                        && register_safe
                })
            {
                let (kept_index, removed_index, kept_scratch, dropped_scratch, fused_kind, is_load) =
                    match direction {
                        FrameTransferDirection::Load => (
                            first_index,
                            second_index,
                            first_scratch,
                            second_scratch,
                            SelectedInstructionKind::PackedLoad128FramePair {
                                slot: first_slot,
                                byte_offset: low_offset,
                            },
                            true,
                        ),
                        FrameTransferDirection::Store => (
                            second_index,
                            first_index,
                            second_scratch,
                            first_scratch,
                            SelectedInstructionKind::PackedStore128FramePair {
                                slot: first_slot,
                                byte_offset: low_offset,
                            },
                            false,
                        ),
                    };
                let kept_id = block.instructions[kept_index].id;
                let removed_id = block.instructions[removed_index].id;
                let removed_provenance =
                    std::mem::take(&mut block.instructions[removed_index].provenance);
                let kept_instruction = &mut block.instructions[kept_index];
                rewrite_instruction_row(
                    kept_instruction,
                    fused_kind,
                    key,
                    row,
                    &[low_register, high_register, kept_scratch],
                );
                merge_paired_provenance(&mut kept_instruction.provenance, removed_provenance);
                mem_remap_entries.push((removed_id, (is_load, kept_id)));
                if is_load {
                    vreg_rebinds.push((low_register, removed_id, kept_id, 0));
                    vreg_rebinds.push((high_register, removed_id, kept_id, 1));
                }
                vreg_rebinds.push((kept_scratch, removed_id, kept_id, 2));
                if def_counts.get(dropped_scratch.0).copied() == Some(1) {
                    dropped_scratch_vregs.push((dropped_scratch, removed_id));
                }
                consumed[first_index] = true;
                consumed[second_index] = true;
                removed[removed_index] = true;
                return true;
            }
        }
        let effect = block.instructions[second_index].kind.effect();
        let stop_window = !memory_allowed(effect.memory)
            || effect.may_trap
            || (direction == FrameTransferDirection::Store
                && defines_vreg(&block.instructions[second_index], first_data));
        if stop_window {
            break;
        }
    }
    false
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
    let valid_pair_row = |row: &RegisterInstructionConstraint| {
        row.operands.len() == 3 && row.implicit_defs.is_empty() && row.clobbers.is_empty()
    };
    let load_frame_pair_target = keys.packed_load_128_frame_pair.and_then(|key| {
        environment
            .constraint(key)
            .filter(|row| valid_pair_row(row))
            .map(|row| (key, row))
    });
    let store_frame_pair_target = keys.packed_store_128_frame_pair.and_then(|key| {
        environment
            .constraint(key)
            .filter(|row| valid_pair_row(row))
            .map(|row| (key, row))
    });
    if load_frame_pair_target.is_none() && store_frame_pair_target.is_none() {
        return mem_remap_entries;
    }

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
                || !inst_is_pairable_frame_transfer(&block.instructions[first_index])
            {
                continue;
            }
            let pair_target = if let SelectedInstructionKind::PackedLoad128Frame { slot, .. } =
                block.instructions[first_index].kind
                && !matches!(slot.expand(), FrameStorageSlotId::ActivationBase)
            {
                Some((FrameTransferDirection::Load, load_frame_pair_target))
            } else if let SelectedInstructionKind::PackedStore128Frame { slot, .. } =
                block.instructions[first_index].kind
                && !matches!(
                    slot.expand(),
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. }
                )
            {
                Some((FrameTransferDirection::Store, store_frame_pair_target))
            } else {
                None
            };
            if let Some((direction, target_row)) = pair_target
                && try_pair_frame_transfer(
                    block,
                    first_index,
                    direction,
                    target_row,
                    (&mut consumed, &mut removed),
                    (&def_counts, &can_drop_scratch),
                    (
                        &mut mem_remap_entries,
                        &mut vreg_rebinds,
                        &mut dropped_scratch_vregs,
                    ),
                )
            {
                block_changed = true;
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
