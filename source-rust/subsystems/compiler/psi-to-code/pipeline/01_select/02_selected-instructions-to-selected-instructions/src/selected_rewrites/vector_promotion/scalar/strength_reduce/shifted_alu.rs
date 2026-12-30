// Shifted-operand ALU and compare-flag fusion.
// Mirrors Omega `scalar/strength-reduce/analysis/shifted_word_and_flags.omg`.

use super::shifted_flags::FlagUsers;
use super::shifted_word::WordFolder;
use super::*;

pub(super) const fn immediate_shift_kind(
    kind: SelectedInstructionKind,
) -> Option<(ShiftDirection, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Recognizes only 64-bit immediate shifts; all other kinds return None.
    match kind {
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::Left, shift))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::RightUnsigned, shift))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::RightSigned, shift))
        }
        _ => None,
    }
}

pub(super) fn shifted_and(kind: SelectedInstructionKind) -> Option<(ShiftDirection, u8, bool)> {
    if let SelectedInstructionKind::ShiftedAluI64 {
        op: ShiftedAluOp::BitwiseAnd,
        shift_kind,
        shift,
    } = kind
        && shift < 64
    {
        Some((shift_kind, shift, false))
    } else if let SelectedInstructionKind::ShiftedAluI32 {
        op: ShiftedAluOp::BitwiseAnd,
        shift_kind,
        shift,
    } = kind
        && shift < 32
    {
        Some((shift_kind, shift, true))
    } else {
        None
    }
}

pub(super) fn shifted_flag_consumer(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::SIGNED_ZERO
                    | selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
            }
    )
}

/// Fold a single-use immediate shift into an ALU instruction or flag setter.
/// AArch64 W forms require a proof of carrier normalization. On x86-64 only
/// left shifts representable by an LEA scale can become an addition.
pub(crate) fn fuse_shifted_alu_and_adds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    fuse_shifted_blocks(function, environment, keys, gpr64_class, None)
}

pub(crate) fn fuse_shifted_blocks(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    positions: Option<&[usize]>,
) -> bool {
    let architecture = environment.physical().model().architecture;
    let is_aarch64 = architecture == target::Architecture::Aarch64;
    let max_add_shift: u8 = match architecture {
        target::Architecture::Aarch64 => 63,
        target::Architecture::X86_64 => 3,
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return false,
    };
    let Some(add_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    if !is_untied_row(add_row, 3) {
        return false;
    }
    let candidate = |inst: &SelectedInstruction| {
        immediate_shift_kind(inst.kind).is_some()
            || (is_aarch64
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ShiftedAluI64 { .. }
                        | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                        | SelectedInstructionKind::ShiftedAluI32 {
                            op: ShiftedAluOp::BitwiseAnd,
                            ..
                        }
                        | SelectedInstructionKind::ExtractBitsU64 { width: 32, .. }
                ))
    };
    if positions.is_none()
        && !function
            .blocks
            .iter()
            .any(|block| block.instructions.len() >= 2 && block.instructions.iter().any(candidate))
    {
        return false;
    }
    let ext_row = environment
        .constraint(keys.extend_integer_word)
        .filter(|row| is_untied_row(row, 2));

    let (is_gpr64, defs, mut uses, pinned_or_tied) =
        collect_vreg_gpr_and_uses(function, gpr64_class);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let vreg_count = is_gpr64.len();
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|address| address.instruction)
        .collect();
    if !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }

    let settlement_positions: Vec<(SelectedBlockId, usize)> = function
        .boundary_settlements
        .iter()
        .map(|settlement| (settlement.block, settlement.instruction_index as usize))
        .collect();
    let has_settlements = !settlement_positions.is_empty();
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut any_fused = false;

    let cmp_row = environment
        .constraint(keys.compare_i64)
        .filter(|row| is_untied_row(row, 2) && !row.implicit_defs.is_empty());
    let flag_users = cmp_row
        .filter(|_| {
            is_aarch64
                && function.blocks.iter().any(|block| {
                    block.instructions.len() >= 2
                        && block
                            .instructions
                            .iter()
                            .any(|instruction| shifted_flag_consumer(instruction.kind))
                })
        })
        .map(|row| FlagUsers::new(&function.blocks, &row.implicit_defs));

    for index in super::super::block_positions(positions, function.blocks.len()) {
        let block = &mut function.blocks[index];
        let len = block.instructions.len();
        if len < 2 || positions.is_none() && !block.instructions.iter().any(candidate) {
            continue;
        }
        deleted.clear();
        deleted.resize(len, false);
        let mut block_changed = false;

        for instruction_index in 1..len {
            if is_aarch64
                && (shifted_flag_consumer(block.instructions[instruction_index].kind)
                    || block.instructions[instruction_index].kind
                        == SelectedInstructionKind::ZeroExtendU32)
            {
                let folder = WordFolder {
                    instructions: &block.instructions,
                    deleted: &deleted,
                    defs: &defs,
                    uses: &uses,
                    pinned: &pinned_or_tied,
                    memory: &mem_inst_ids,
                    class: gpr64_class,
                };
                let fold = if block.instructions[instruction_index].kind
                    == SelectedInstructionKind::ZeroExtendU32
                {
                    folder.fold(instruction_index)
                } else if let (Some(row), Some(users)) = (cmp_row, flag_users.as_ref()) {
                    if block.instructions[instruction_index].kind
                        == SelectedInstructionKind::CompareI64
                    {
                        folder
                            .compare(instruction_index)
                            .filter(|(_, signed)| {
                                users.allows_compare(
                                    block,
                                    instruction_index,
                                    &row.implicit_defs,
                                    *signed,
                                )
                            })
                            .map(|(fold, _)| fold)
                    } else {
                        folder
                            .test(instruction_index)
                            .filter(|(_, narrow)| {
                                users.allows_test(
                                    block,
                                    instruction_index,
                                    &row.implicit_defs,
                                    *narrow,
                                )
                            })
                            .map(|(fold, _)| fold)
                    }
                } else {
                    None
                };
                if let Some(fold) = fold
                    && folder.can_move(&fold, instruction_index)
                    && fold.removed.iter().flatten().all(|&removed_index| {
                        let removed_instruction = &block.instructions[removed_index];
                        let defined_vreg = removed_instruction
                            .operands
                            .iter()
                            .find(|operand| operand.access == RegisterOperandAccess::Def)
                            .map(|operand| operand.virtual_register);
                        match defined_vreg {
                            Some(def_reg) => {
                                !origin_index.has_other(removed_instruction.id, def_reg)
                            }
                            None => !origin_index.has_any(removed_instruction.id),
                        }
                    })
                    && (!has_settlements
                        || !settlement_positions.iter().any(|&(id, settlement_index)| {
                            id == block.id
                                && (fold.first()..=instruction_index).contains(&settlement_index)
                        }))
                {
                    let (key, row, operands, is_zero_extend) =
                        if block.instructions[instruction_index].kind
                            == SelectedInstructionKind::ZeroExtendU32
                        {
                            (
                                keys.add_i64,
                                add_row,
                                make_operands(
                                    add_row,
                                    &[
                                        fold.lhs,
                                        fold.rhs,
                                        block.instructions[instruction_index].operands[1]
                                            .virtual_register,
                                    ],
                                ),
                                true,
                            )
                        } else {
                            let row = cmp_row.expect("flag folds require a compare row");
                            (
                                keys.compare_i64,
                                row,
                                make_operands(row, &[fold.lhs, fold.rhs]),
                                false,
                            )
                        };
                    let clobbers_incompatible = if is_zero_extend {
                        row_clobbers_beyond(row, &block.instructions[instruction_index].clobbers)
                    } else {
                        row.clobbers.iter().any(|unit| {
                            !block.instructions[instruction_index]
                                .clobbers
                                .contains(unit)
                        }) || block.instructions[instruction_index].implicit_defs
                            != row.implicit_defs
                    };
                    if clobbers_incompatible {
                        continue;
                    }
                    for removed_index in fold.removed.into_iter().flatten() {
                        if let Some(def_op) = block.instructions[removed_index]
                            .operands
                            .iter()
                            .find(|operand| operand.access == RegisterOperandAccess::Def)
                            && let Some(slot) = uses.get_mut(def_op.virtual_register.0 as usize)
                        {
                            *slot = 0;
                        }
                        let prov =
                            std::mem::take(&mut block.instructions[removed_index].provenance);
                        merge_provenance_into(
                            &mut block.instructions[instruction_index].provenance,
                            prov,
                        );
                        deleted[removed_index] = true;
                    }
                    let inst = &mut block.instructions[instruction_index];
                    inst.kind = fold.kind;
                    inst.constraint = key;
                    inst.operands = operands.into();
                    inst.implicit_defs = (row.implicit_defs).as_slice().into();
                    inst.implicit_uses = (row.implicit_uses).as_slice().into();
                    inst.clobbers = (row.clobbers).as_slice().into();
                    block_changed = true;
                    any_fused = true;
                    continue;
                }
            }
            if is_aarch64 && let Some(erow) = ext_row {
                let mask_match = {
                    let inst = &block.instructions[instruction_index];
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Targeted bit-mask recognizer for ubfx fusion; other instructions return None.
                    let width = match inst.kind {
                        SelectedInstructionKind::BitwiseAndI64Mask { width }
                            if (1..=63).contains(&width) =>
                        {
                            Some(width)
                        }
                        SelectedInstructionKind::ZeroExtendU8 => Some(8),
                        SelectedInstructionKind::ZeroExtendU16 => Some(16),
                        SelectedInstructionKind::ZeroExtendU32 => Some(32),
                        SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                            if mask > 0 && mask < u64::MAX && (mask & (mask + 1)) == 0 =>
                        {
                            Some((mask + 1).trailing_zeros() as u8)
                        }
                        _ => None,
                    };
                    if let Some(width) = width
                        && inst.operands.len() == 2
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && mem_inst_ids.binary_search(&inst.id).is_err()
                        && !row_clobbers_beyond(erow, &inst.clobbers)
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands.iter().all(|operand| {
                            operand.fixed_view.is_none()
                                && operand.tied_to.is_none()
                                && (operand.access == RegisterOperandAccess::Def
                                    || !operand.early_clobber)
                        })
                        && is_gpr64
                            .get(inst.operands[0].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(false)
                        && is_gpr64
                            .get(inst.operands[1].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(false)
                    {
                        Some((width, inst.operands[0], inst.operands[1]))
                    } else {
                        None
                    }
                };
                if let Some((width, sh_op, dst_op)) = mask_match {
                    let sh_reg = sh_op.virtual_register;
                    let sh_idx = sh_reg.0 as usize;
                    if sh_idx < vreg_count
                        && defs[sh_idx] == 1
                        && uses[sh_idx] == 1
                        && !pinned_or_tied[sh_idx]
                    {
                        let mut found: Option<(usize, u8, SelectedOperand, bool, bool)> = None;
                        for prior_index in (0..instruction_index).rev() {
                            if deleted[prior_index] {
                                continue;
                            }
                            let inst = &block.instructions[prior_index];
                            if inst.operands.len() == 2
                                && inst.operands[1].access == RegisterOperandAccess::Def
                                && inst.operands[1].virtual_register == sh_reg
                            {
                                // The field ends at or below bit 63 of the input, so
                                // an arithmetic shift contributes no sign-fill bits.
                                if let SelectedInstructionKind::ShiftRightU64Immediate { shift }
                                | SelectedInstructionKind::ShiftRightI64Immediate { shift } =
                                    inst.kind
                                    && shift >= 1
                                    && u16::from(shift) + u16::from(width) <= 64
                                    && inst.implicit_uses.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.provenance.edges_slice().is_empty()
                                    && inst.operands[0].access == RegisterOperandAccess::Use
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && !inst.operands[0].early_clobber
                                    && inst.operands[1].fixed_view.is_none()
                                    && inst.operands[1].tied_to.is_none()
                                    && is_gpr64
                                        .get(inst.operands[0].virtual_register.0 as usize)
                                        .copied()
                                        .unwrap_or(false)
                                    && mem_inst_ids.binary_search(&inst.id).is_err()
                                    && !origin_index.has_other(inst.id, sh_reg)
                                {
                                    let sh_has_work = !inst.provenance.work_slice().is_empty();
                                    let sh_has_obl = inst.provenance.has_any_obligations();
                                    found = Some((
                                        prior_index,
                                        shift,
                                        inst.operands[0],
                                        sh_has_work,
                                        sh_has_obl,
                                    ));
                                }
                                break;
                            }
                        }
                        if let Some((sh_pos, shift, src_op, sh_has_work, sh_has_obl)) = found {
                            let sh_has_work_or_obl = sh_has_work || sh_has_obl;
                            let settlement_blocked = has_settlements
                                && settlement_positions.iter().any(|&(blk, settlement_index)| {
                                    blk == block.id
                                        && (settlement_index == sh_pos
                                            || (sh_has_work_or_obl
                                                && settlement_index > sh_pos
                                                && settlement_index <= instruction_index))
                                });
                            if !settlement_blocked {
                                let source_register = src_op.virtual_register;
                                let mut blocked = false;
                                for between_index in (sh_pos + 1)..instruction_index {
                                    if deleted[between_index] {
                                        continue;
                                    }
                                    let mid = &block.instructions[between_index];
                                    if mid.operands.iter().any(|operand| {
                                        matches!(
                                            operand.access,
                                            RegisterOperandAccess::Def
                                                | RegisterOperandAccess::UseDef
                                        ) && operand.virtual_register == source_register
                                    }) {
                                        blocked = true;
                                        break;
                                    }
                                    if sh_has_work_or_obl
                                        && (mid.kind.is_call_or_barrier()
                                            || mid.kind.effect().may_trap
                                            || mid.provenance.has_any_obligations()
                                            || (sh_has_obl
                                                && !mid.provenance.work_slice().is_empty()))
                                    {
                                        blocked = true;
                                        break;
                                    }
                                }
                                if !blocked {
                                    let mut merged_prov =
                                        block.instructions[instruction_index].provenance.clone();
                                    merge_provenance_into(
                                        &mut merged_prov,
                                        block.instructions[sh_pos].provenance.clone(),
                                    );
                                    if merged_prov.work_settles_only_claimed_sites() {
                                        let _ = std::mem::take(
                                            &mut block.instructions[sh_pos].provenance,
                                        );
                                        let destination_instruction =
                                            &mut block.instructions[instruction_index];
                                        destination_instruction.kind =
                                            SelectedInstructionKind::ExtractBitsU64 {
                                                shift,
                                                width,
                                            };
                                        destination_instruction.constraint =
                                            keys.extend_integer_word;
                                        destination_instruction.operands = make_operands(
                                            erow,
                                            &[src_op.virtual_register, dst_op.virtual_register],
                                        )
                                        .into();
                                        destination_instruction.implicit_uses =
                                            (erow.implicit_uses).as_slice().into();
                                        destination_instruction.implicit_defs =
                                            (erow.implicit_defs).as_slice().into();
                                        destination_instruction.clobbers =
                                            (erow.clobbers).as_slice().into();
                                        destination_instruction.provenance = merged_prov;
                                        deleted[sh_pos] = true;
                                        uses[sh_idx] = 0;
                                        block_changed = true;
                                        any_fused = true;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let (target_kind_spec, o0, o1) = {
                let inst = &block.instructions[instruction_index];
                let compare = is_aarch64 && inst.kind == SelectedInstructionKind::CompareI64;
                if inst.operands.len() != if compare { 2 } else { 3 }
                    || !inst.implicit_uses.is_empty()
                    || (!compare && !inst.implicit_defs.is_empty())
                    || mem_inst_ids.binary_search(&inst.id).is_ok()
                    || (!compare && row_clobbers_beyond(add_row, &inst.clobbers))
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Use
                    || inst
                        .operands
                        .get(2)
                        .is_some_and(|operand| operand.access != RegisterOperandAccess::Def)
                    || inst.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || (operand.access != RegisterOperandAccess::Def
                                && operand.early_clobber)
                            || !is_gpr64
                                .get(operand.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                    })
                {
                    continue;
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted shifted-ALU fusion consumer recognizer; other instructions are skipped.
                let spec: Option<(Option<ShiftedAluOp>, bool)> = match inst.kind {
                    SelectedInstructionKind::CompareI64 if compare => Some((None, false)),
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress => Some((None, true)),
                    SelectedInstructionKind::BitwiseOrI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseOr), true))
                    }
                    SelectedInstructionKind::BitwiseXorI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseXor), true))
                    }
                    SelectedInstructionKind::BitwiseAndI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseAnd), true))
                    }
                    SelectedInstructionKind::WrappingSubtractI64
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                        if is_aarch64 =>
                    {
                        Some((Some(ShiftedAluOp::Subtract), false))
                    }
                    _ => None,
                };
                let Some(spec) = spec else {
                    continue;
                };
                (spec, inst.operands[0], inst.operands[1])
            };

            let (alu_op, commutative) = target_kind_spec;
            let candidates: [(SelectedOperand, SelectedOperand); 2] = [(o1, o0), (o0, o1)];
            let limit = if commutative { 2 } else { 1 };
            for &(sh_op, other_op) in &candidates[..limit] {
                let sh_reg = sh_op.virtual_register;
                let sh_idx = sh_reg.0 as usize;
                if sh_idx >= vreg_count
                    || defs[sh_idx] != 1
                    || uses[sh_idx] != 1
                    || pinned_or_tied[sh_idx]
                {
                    continue;
                }

                let mut found: Option<(usize, ShiftDirection, u8, SelectedOperand, bool, bool)> =
                    None;
                for prior_index in (0..instruction_index).rev() {
                    if deleted[prior_index] {
                        continue;
                    }
                    let inst = &block.instructions[prior_index];
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].virtual_register == sh_reg
                    {
                        if let Some((dir, shift)) = immediate_shift_kind(inst.kind)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.provenance.edges_slice().is_empty()
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && is_gpr64
                                .get(inst.operands[0].virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            && mem_inst_ids.binary_search(&inst.id).is_err()
                            && !origin_index.has_other(inst.id, sh_reg)
                        {
                            let valid_for_target = match alu_op {
                                None if is_aarch64 => true,
                                None => {
                                    dir == ShiftDirection::Left
                                        && (1..=max_add_shift).contains(&shift)
                                }
                                Some(_) => is_aarch64,
                            };
                            if valid_for_target {
                                let sh_has_work = !inst.provenance.work_slice().is_empty();
                                let sh_has_obl = inst.provenance.has_any_obligations();
                                found = Some((
                                    prior_index,
                                    dir,
                                    shift,
                                    inst.operands[0],
                                    sh_has_work,
                                    sh_has_obl,
                                ));
                            }
                        }
                        break;
                    }
                }
                let Some((sh_pos, dir, shift, src_op, sh_has_work, sh_has_obl)) = found else {
                    continue;
                };
                let sh_has_work_or_obl = sh_has_work || sh_has_obl;

                if has_settlements
                    && settlement_positions.iter().any(|&(blk, settlement_index)| {
                        blk == block.id
                            && (settlement_index == sh_pos
                                || (sh_has_work_or_obl
                                    && settlement_index > sh_pos
                                    && settlement_index <= instruction_index))
                    })
                {
                    continue;
                }

                let source_register = src_op.virtual_register;
                let mut blocked = false;
                for between_index in (sh_pos + 1)..instruction_index {
                    if deleted[between_index] {
                        continue;
                    }
                    let mid = &block.instructions[between_index];
                    if mid.operands.iter().any(|operand| {
                        matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && operand.virtual_register == source_register
                    }) {
                        blocked = true;
                        break;
                    }
                    if sh_has_work_or_obl
                        && (mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations()
                            || (sh_has_obl && !mid.provenance.work_slice().is_empty()))
                    {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }

                let mut merged_prov = block.instructions[instruction_index].provenance.clone();
                merge_provenance_into(
                    &mut merged_prov,
                    block.instructions[sh_pos].provenance.clone(),
                );
                if !merged_prov.work_settles_only_claimed_sites() {
                    continue;
                }

                let _ = std::mem::take(&mut block.instructions[sh_pos].provenance);
                let destination_instruction = &mut block.instructions[instruction_index];
                if destination_instruction.kind == SelectedInstructionKind::CompareI64 {
                    destination_instruction.kind = SelectedInstructionKind::CompareShiftedI64 {
                        shift_kind: dir,
                        shift,
                    };
                    destination_instruction.operands[1].virtual_register = src_op.virtual_register;
                } else {
                    destination_instruction.kind = match alu_op {
                        None if dir == ShiftDirection::Left && shift != 0 => {
                            SelectedInstructionKind::AddShiftedLeftI64 { shift }
                        }
                        shifted_operation => SelectedInstructionKind::ShiftedAluI64 {
                            op: shifted_operation.unwrap_or(ShiftedAluOp::Add),
                            shift_kind: dir,
                            shift,
                        },
                    };
                    destination_instruction.constraint = keys.add_i64;
                    destination_instruction.operands = make_operands(
                        add_row,
                        &[
                            other_op.virtual_register,
                            src_op.virtual_register,
                            destination_instruction.operands[2].virtual_register,
                        ],
                    )
                    .into();
                    destination_instruction.implicit_uses =
                        (add_row.implicit_uses.as_slice()).into();
                    destination_instruction.implicit_defs =
                        (add_row.implicit_defs.as_slice()).into();
                    destination_instruction.clobbers = (add_row.clobbers.as_slice()).into();
                }
                destination_instruction.provenance = merged_prov;
                deleted[sh_pos] = true;
                uses[sh_idx] = 0;
                block_changed = true;
                any_fused = true;
                break;
            }
        }

        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(len + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut instruction_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[instruction_index];
                instruction_index += 1;
                keep
            });
        }
    }

    if any_fused && !settlement_remaps.is_empty() {
        for settlement in &mut function.boundary_settlements {
            if let Some((_, prefix)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = mapped;
            }
        }
    }

    any_fused
}
