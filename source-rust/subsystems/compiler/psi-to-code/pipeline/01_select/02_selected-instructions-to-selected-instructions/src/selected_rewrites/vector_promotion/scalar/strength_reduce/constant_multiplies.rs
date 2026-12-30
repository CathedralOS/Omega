// Constant-multiply strength reduction and magic-multiplier division/remainder lowering.

use super::*;

#[cfg(test)]
pub(crate) fn strength_reduce_constant_multiplies(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    reduce_products_with_ranges(function, environment, keys, gpr64_class, None)
}

pub(crate) fn reduce_products_with_ranges(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
) -> bool {
    reduce_product_blocks(function, environment, keys, gpr64_class, ranges, None)
}

pub(crate) fn reduce_product_blocks(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
    positions: Option<&[usize]>,
) -> bool {
    let architecture = environment.physical().model().architecture;
    let (max_add_shift, max_mask_width): (u8, u8) = match architecture {
        target::Architecture::Aarch64 => (63, 63),
        target::Architecture::X86_64 => (3, 31),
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
    // Zero-allocation early exit when no block contains any mul/div/rem candidate.
    if positions.is_none()
        && !function.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|inst| is_strength_reduce_candidate_kind(&inst.kind))
        })
    {
        return false;
    }
    let shift_row = environment
        .constraint(keys.extend_integer_word)
        .filter(|row| is_untied_row(row, 2));
    let copy_row = environment
        .constraint(keys.copy_i64)
        .filter(|row| is_untied_row(row, 2));
    let mat_row = environment
        .constraint(keys.materialize_i64)
        .filter(|row| is_untied_row(row, 1));
    let mulhi_row = environment
        .constraint(keys.remainder_u64)
        .filter(|row| matches!(row.operands.len(), 3 | 4));
    let sub_row = environment
        .constraint(keys.subtract_i64)
        .filter(|row| row.operands.len() == 3);
    let immediate_product = keys
        .multiply_i64_immediate
        .and_then(|key| environment.constraint(key))
        .filter(|row| is_untied_row(row, 2));
    let mul_row = environment
        .constraint(keys.multiply_i64)
        .filter(|row| row.operands.len() == 3);

    use selected_instructions::scratch::{StampMap, StampSet};

    let (global_consts, (is_gpr64, vreg_defs, vreg_uses, vreg_pinned)) =
        collect_constants_and_registers(function, gpr64_class);
    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let (mut next_inst, mut next_vreg) = alloc_ids(function);

    let mut any_changed = architecture == target::Architecture::Aarch64
        && div_rem_magic::fold(
            function,
            environment,
            keys,
            gpr64_class,
            &global_consts,
            &vreg_defs,
            &vreg_uses,
            &vreg_pinned,
            &mem_access_insts,
            &mut next_inst,
            &mut next_vreg,
        );
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut local_consts: StampMap<u64> = StampMap::new();
    let block_count = function.blocks.len();
    for block_index in super::super::block_positions(positions, block_count) {
        if (has_settlements && settled_blocks.contains(function.blocks[block_index].id.0))
            || positions.is_none()
                && !function.blocks[block_index]
                    .instructions
                    .iter()
                    .any(|inst| is_strength_reduce_candidate_kind(&inst.kind))
        {
            continue;
        }
        let block_id = function.blocks[block_index].id;
        local_consts.clear();
        let old_insts = std::mem::take(&mut function.blocks[block_index].instructions);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        let mut block_changed = false;

        for mut inst in old_insts {
            let lookup_const = |register: VirtualRegisterId, local: &StampMap<u64>| {
                local
                    .get(register.0)
                    .copied()
                    .or_else(|| global_consts.get(register.0 as usize).copied().flatten())
                    .or_else(|| {
                        let ranges = ranges?;
                        if vreg_defs.get(register.0 as usize) != Some(&1) {
                            return None;
                        }
                        let range = ranges.range_at_block(register, block_id)?;
                        if range.min != range.max {
                            return None;
                        }
                        u64::try_from(range.min)
                            .ok()
                            .or_else(|| integer_value_to_u64(IntegerValue::Signed(range.min)))
                    })
            };

            let simple = (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.operands.iter().all(|operand| {
                    operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && (operand.access == RegisterOperandAccess::Def || !operand.early_clobber)
                });

            let mut handled = false;
            if simple
                && matches!(inst.kind, SelectedInstructionKind::MultiplyAddI64)
                && inst.operands.len() == 4
                && !row_clobbers_beyond(add_row, &inst.clobbers)
            {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let addend = inst.operands[2].virtual_register;
                let destination = inst.operands[3].virtual_register;
                let pair = lookup_const(right_register, &local_consts)
                    .map(|constant| (left_register, constant))
                    .or_else(|| {
                        lookup_const(left_register, &local_consts)
                            .map(|constant| (right_register, constant))
                    });
                if let Some((var_operand, multiplier)) = pair
                    && let Some(decomp) =
                        decompose_mul_constant(multiplier, max_add_shift, max_add_shift)
                {
                    match decomp {
                        MulDecomp::Zero => {
                            if let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[addend, destination]).into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::One => {
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::WrappingAddI64,
                                constraint: keys.add_i64,
                                operands: make_operands(
                                    add_row,
                                    &[addend, var_operand, destination],
                                )
                                .into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                        MulDecomp::Shift(shift_bits) => {
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::AddShiftedLeftI64 {
                                    shift: shift_bits,
                                },
                                constraint: keys.add_i64,
                                operands: make_operands(
                                    add_row,
                                    &[addend, var_operand, destination],
                                )
                                .into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                        MulDecomp::AddShifted {
                            a: first_shift,
                            b: second_shift,
                        } => {
                            let tmp_id = next_instruction_id(&mut next_inst);
                            let tmp_vreg = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                tmp_id,
                                2,
                                gpr64_class,
                            );
                            new_insts.push(SelectedInstruction {
                                id: tmp_id,
                                kind: SelectedInstructionKind::AddShiftedLeftI64 {
                                    shift: first_shift,
                                },
                                constraint: keys.add_i64,
                                operands: make_operands(
                                    add_row,
                                    &[var_operand, var_operand, tmp_vreg],
                                )
                                .into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            let final_kind = if second_shift == 0 {
                                SelectedInstructionKind::WrappingAddI64
                            } else {
                                SelectedInstructionKind::AddShiftedLeftI64 {
                                    shift: second_shift,
                                }
                            };
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: final_kind,
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[addend, tmp_vreg, destination])
                                    .into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                    }
                }
            } else if simple
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                )
                && inst.operands.len() == 3
                && !row_clobbers_beyond(add_row, &inst.clobbers)
            {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                // An exact immediate must still identify the operand named by
                // the arithmetic token. A branch proving a singleton does not
                // turn the original value into a literal. Keep using the proof
                // for decompositions and for wrapping immediate products.
                let pair = lookup_const(right_register, &local_consts)
                    .map(|factor| (left_register, right_register, factor))
                    .or_else(|| {
                        lookup_const(left_register, &local_consts)
                            .map(|factor| (right_register, left_register, factor))
                    });
                let decomposition = pair
                    .and_then(|(_, _, factor)| decompose_mul_constant(factor, max_add_shift, 63));
                // Keep one-instruction shifts and scaled adds. For a remaining
                // product, use a single IMUL when its sign-extended immediate
                // reproduces the full 64-bit bit pattern. This runs after DAG
                // extraction so the original product remains available there.
                if let Some((source, factor_register, factor)) = pair
                    && (matches!(inst.kind, SelectedInstructionKind::WrappingMultiplyI64)
                        || global_consts.get(factor_register.0 as usize) == Some(&Some(factor)))
                    && !matches!(
                        decomposition,
                        Some(
                            MulDecomp::Zero
                                | MulDecomp::One
                                | MulDecomp::Shift(_)
                                | MulDecomp::AddShifted { b: 0, .. }
                        )
                    )
                    && let Some(row) = immediate_product
                    && !row_clobbers_beyond(row, &inst.clobbers)
                    && let Ok(immediate) = i32::try_from(factor as i64)
                {
                    let kind = if let SelectedInstructionKind::ExactMultiplyI64 {
                        obligation,
                        accepted_fact,
                    } = inst.kind
                    {
                        SelectedInstructionKind::ExactMultiplyI64Immediate {
                            immediate,
                            obligation,
                            accepted_fact,
                        }
                    } else {
                        SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate }
                    };
                    new_insts.push(SelectedInstruction {
                        id: inst.id,
                        kind,
                        constraint: row.key,
                        operands: make_operands(row, &[source, destination]).into(),
                        implicit_uses: (row.implicit_uses.as_slice()).into(),
                        implicit_defs: (row.implicit_defs.as_slice()).into(),
                        clobbers: (row.clobbers.as_slice()).into(),
                        provenance: std::mem::take(&mut inst.provenance),
                    });
                    handled = true;
                } else if let (Some((var_operand, _, _)), Some(decomp)) = (pair, decomposition) {
                    match decomp {
                        MulDecomp::Zero => {
                            if let Some(mrow) = mat_row
                                && !row_clobbers_beyond(mrow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::MaterializeI64 {
                                        value:
                                            selected_instructions::SelectedInt64Immediate::unsigned(
                                                0,
                                            ),
                                    },
                                    constraint: keys.materialize_i64,
                                    operands: make_operands(mrow, &[destination]).into(),
                                    implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                    clobbers: (mrow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::One => {
                            if let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[var_operand, destination])
                                        .into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::Shift(shift_bits) => {
                            if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: shift_bits,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[var_operand, destination])
                                        .into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::AddShifted {
                            a: first_shift,
                            b: second_shift,
                        } => {
                            if second_shift == 0 {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::AddShiftedLeftI64 {
                                        shift: first_shift,
                                    },
                                    constraint: keys.add_i64,
                                    operands: make_operands(
                                        add_row,
                                        &[var_operand, var_operand, destination],
                                    )
                                    .into(),
                                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                    clobbers: (add_row.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            } else if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                let tmp_id = next_instruction_id(&mut next_inst);
                                let tmp_vreg = alloc_scratch_vreg(
                                    function,
                                    &mut next_vreg,
                                    tmp_id,
                                    2,
                                    gpr64_class,
                                );
                                new_insts.push(SelectedInstruction {
                                    id: tmp_id,
                                    kind: SelectedInstructionKind::AddShiftedLeftI64 {
                                        shift: first_shift,
                                    },
                                    constraint: keys.add_i64,
                                    operands: make_operands(
                                        add_row,
                                        &[var_operand, var_operand, tmp_vreg],
                                    )
                                    .into(),
                                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                    clobbers: (add_row.clobbers.as_slice()).into(),
                                    provenance: SelectedInstructionProvenance::default(),
                                });
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: second_shift,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[tmp_vreg, destination]).into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                    }
                }
            } else if simple
                && let SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate } =
                    inst.kind
                && inst.operands.len() == 2
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                if immediate == 0 {
                    if let Some(materialize_row) = mat_row
                        && !row_clobbers_beyond(materialize_row, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(materialize_row, &[destination]).into(),
                            implicit_uses: (materialize_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (materialize_row.implicit_defs.as_slice()).into(),
                            clobbers: (materialize_row.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate == 1 {
                    if let Some(copy_constraint) = copy_row
                        && !row_clobbers_beyond(copy_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::CopyI64,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_constraint, &[source, destination]).into(),
                            implicit_uses: (copy_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (copy_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate > 1 && (immediate as u32).is_power_of_two() {
                    let shift = immediate.trailing_zeros() as u8;
                    if let Some(shift_constraint) = shift_row
                        && !row_clobbers_beyond(shift_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(shift_constraint, &[source, destination])
                                .into(),
                            implicit_uses: (shift_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (shift_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (shift_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                }
            } else if (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactDivideU64 { .. }
                        | SelectedInstructionKind::ExactRemainderU64 { .. }
                )
                && matches!(inst.operands.len(), 3 | 4)
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && (inst.operands.len() == 3
                    || inst.operands[3].access == RegisterOperandAccess::Use
                    || (inst.operands[3].access == RegisterOperandAccess::Def
                        && vreg_uses
                            .get(inst.operands[3].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(1)
                            == 0))
            {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                let left_gpr = is_gpr64
                    .get(left_register.0 as usize)
                    .copied()
                    .unwrap_or(false);
                let destination_gpr = is_gpr64
                    .get(destination.0 as usize)
                    .copied()
                    .unwrap_or(false);
                if left_gpr
                    && destination_gpr
                    && let Some(divisor) = lookup_const(right_register, &local_consts)
                    && divisor.is_power_of_two()
                {
                    let shift_bits = divisor.trailing_zeros() as u8;
                    // Targeted constant multiply/divide/rem strength-reduction match; other instructions are left unchanged.
                    match inst.kind {
                        SelectedInstructionKind::ExactDivideU64 { .. } => {
                            if shift_bits == 0 {
                                if let Some(crow) = copy_row
                                    && !row_clobbers_beyond(crow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::CopyI64,
                                        constraint: keys.copy_i64,
                                        operands: make_operands(
                                            crow,
                                            &[left_register, destination],
                                        )
                                        .into(),
                                        implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                        clobbers: (crow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift: shift_bits,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[left_register, destination])
                                        .into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        SelectedInstructionKind::ExactRemainderU64 { .. } => {
                            if shift_bits == 0 {
                                if let Some(mrow) = mat_row
                                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::MaterializeI64 {
                                            value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                                        },
                                        constraint: keys.materialize_i64,
                                        operands: make_operands(mrow, &[destination]).into(),
                                        implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                        clobbers: (mrow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if shift_bits <= max_mask_width {
                                if let Some(srow) = shift_row
                                    && !row_clobbers_beyond(srow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::BitwiseAndI64Mask {
                                            width: shift_bits,
                                        },
                                        constraint: keys.extend_integer_word,
                                        operands: make_operands(
                                            srow,
                                            &[left_register, destination],
                                        )
                                        .into(),
                                        implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                        clobbers: (srow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if shift_bits == 32
                                && let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ZeroExtendU32,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[left_register, destination])
                                        .into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            } else if shift_bits <= 63
                                && let (Some(mrow), Some(arow)) = (mat_row, sub_row)
                                && !row_clobbers_beyond(mrow, &inst.clobbers)
                                && !row_clobbers_beyond(arow, &inst.clobbers)
                            {
                                let mask = (1u64 << shift_bits) - 1;
                                let mask_inst_id = next_instruction_id(&mut next_inst);
                                let mask_vreg = alloc_scratch_vreg(
                                    function,
                                    &mut next_vreg,
                                    mask_inst_id,
                                    0,
                                    gpr64_class,
                                );
                                let mut mask_prov = inst.provenance.clone();
                                mask_prov.clear_work();
                                new_insts.push(SelectedInstruction {
                                    id: mask_inst_id,
                                    kind: SelectedInstructionKind::MaterializeI64 {
                                        value:
                                            selected_instructions::SelectedInt64Immediate::unsigned(
                                                mask,
                                            ),
                                    },
                                    constraint: keys.materialize_i64,
                                    operands: make_operands(mrow, &[mask_vreg]).into(),
                                    implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                    clobbers: (mrow.clobbers.as_slice()).into(),
                                    provenance: mask_prov,
                                });
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::BitwiseAndI64,
                                    constraint: keys.subtract_i64,
                                    operands: make_operands(
                                        arow,
                                        &[left_register, mask_vreg, destination],
                                    )
                                    .into(),
                                    implicit_uses: (arow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (arow.implicit_defs.as_slice()).into(),
                                    clobbers: (arow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        SelectedInstructionKind::MaterializeI64 { .. }
                        | SelectedInstructionKind::WrappingRemainderI64 { .. }
                        | SelectedInstructionKind::WrappingDivideI64 { .. }
                        | SelectedInstructionKind::ExactDivideI64 { .. }
                        | SelectedInstructionKind::ExactRemainderI64 { .. }
                        | SelectedInstructionKind::SaturatingDivide { .. }
                        | SelectedInstructionKind::SaturatingRemainder { .. }
                        | SelectedInstructionKind::CopyI64
                        | selected_instructions::selected_instruction_family!(packed_memory)
                        | selected_instructions::selected_instruction_family!(packed_float)
                        | selected_instructions::selected_instruction_family!(
                            packed_integer_arithmetic
                        )
                        | selected_instructions::selected_instruction_family!(packed_shifts)
                        | selected_instructions::selected_instruction_family!(
                            packed_width_changes
                        )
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
                        | selected_instructions::selected_instruction_family!(integer_arithmetic) =>
                            {}
                    }
                } else if left_gpr
                    && destination_gpr
                    && let Some(divisor) = lookup_const(right_register, &local_consts)
                    && divisor >= 3
                    && !divisor.is_power_of_two()
                    && let (Some(mrow), Some(mhrow), Some(srow), Some(subrow), Some(mulrow)) =
                        (mat_row, mulhi_row, shift_row, sub_row, mul_row)
                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                    && !row_clobbers_beyond(mhrow, &inst.clobbers)
                    && !row_clobbers_beyond(srow, &inst.clobbers)
                    && !row_clobbers_beyond(subrow, &inst.clobbers)
                    && !row_clobbers_beyond(mulrow, &inst.clobbers)
                    && !row_clobbers_beyond(add_row, &inst.clobbers)
                {
                    let is_rem =
                        matches!(inst.kind, SelectedInstructionKind::ExactRemainderU64 { .. });
                    let (magic, shift, add) = magic_unsigned_u64(divisor);
                    // Only the final instruction keeps `inst.provenance` (including work
                    // settlements); intermediate steps clear work so work is settled once
                    // and AArch64 shifted-ALU fusion never merges duplicate work sites.
                    let mut prov = inst.provenance.clone();
                    prov.clear_work();

                    // 1. Materialize magic multiplier constant.
                    let mat_id = next_instruction_id(&mut next_inst);
                    let magic_vreg =
                        alloc_scratch_vreg(function, &mut next_vreg, mat_id, 0, gpr64_class);
                    new_insts.push(SelectedInstruction {
                        id: mat_id,
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(magic),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mrow, &[magic_vreg]).into(),
                        implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                        implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                        clobbers: (mrow.clobbers.as_slice()).into(),
                        provenance: prov.clone(),
                    });

                    // 2. High 64 bits of unsigned product: hi = mulhi_u64(lhs, magic).
                    // x86 defines low in RAX and high in RDX. AArch64 defines only high.
                    let hi_is_final = !is_rem && !add && shift == 0;
                    let hi_id = if hi_is_final {
                        inst.id
                    } else {
                        next_instruction_id(&mut next_inst)
                    };
                    let high_index = if mhrow.operands.len() == 4 { 3 } else { 2 };
                    let hi_vreg = if hi_is_final {
                        destination
                    } else {
                        alloc_scratch_vreg(function, &mut next_vreg, hi_id, high_index, gpr64_class)
                    };
                    let hi_ops = if mhrow.operands.len() == 4 {
                        let low =
                            alloc_scratch_vreg(function, &mut next_vreg, hi_id, 2, gpr64_class);
                        make_operands(mhrow, &[left_register, magic_vreg, low, hi_vreg])
                    } else {
                        make_operands(mhrow, &[left_register, magic_vreg, hi_vreg])
                    };
                    new_insts.push(SelectedInstruction {
                        id: hi_id,
                        kind: SelectedInstructionKind::MultiplyHighU64,
                        constraint: keys.remainder_u64,
                        operands: (hi_ops).into(),
                        implicit_uses: (mhrow.implicit_uses.as_slice()).into(),
                        implicit_defs: (mhrow.implicit_defs.as_slice()).into(),
                        clobbers: (mhrow.clobbers.as_slice()).into(),
                        provenance: if hi_is_final {
                            std::mem::take(&mut inst.provenance)
                        } else {
                            prov.clone()
                        },
                    });

                    // 3. Finish quotient q.
                    let q_vreg = if !add {
                        if shift == 0 {
                            hi_vreg
                        } else {
                            let q_is_final = !is_rem;
                            let sh_id = if q_is_final {
                                inst.id
                            } else {
                                next_instruction_id(&mut next_inst)
                            };
                            let quotient = if q_is_final {
                                destination
                            } else {
                                alloc_scratch_vreg(function, &mut next_vreg, sh_id, 1, gpr64_class)
                            };
                            new_insts.push(SelectedInstruction {
                                id: sh_id,
                                kind: SelectedInstructionKind::ShiftRightU64Immediate { shift },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[hi_vreg, quotient]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: if q_is_final {
                                    std::mem::take(&mut inst.provenance)
                                } else {
                                    prov.clone()
                                },
                            });
                            quotient
                        }
                    } else {
                        // t1 = lhs - hi
                        let sub1_id = next_instruction_id(&mut next_inst);
                        let t1 =
                            alloc_scratch_vreg(function, &mut next_vreg, sub1_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sub1_id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[left_register, hi_vreg, t1]).into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // t2 = t1 >> 1
                        let sh1_id = next_instruction_id(&mut next_inst);
                        let t2 =
                            alloc_scratch_vreg(function, &mut next_vreg, sh1_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sh1_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate { shift: 1 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[t1, t2]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // t3 = t2 + hi
                        let t3_is_final = !is_rem && shift == 1;
                        let add1_id = if t3_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let t3 = if t3_is_final {
                            destination
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, add1_id, 2, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: add1_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[t2, hi_vreg, t3]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: if t3_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        if shift == 1 {
                            t3
                        } else {
                            let q_is_final = !is_rem;
                            let sh2_id = if q_is_final {
                                inst.id
                            } else {
                                next_instruction_id(&mut next_inst)
                            };
                            let quotient = if q_is_final {
                                destination
                            } else {
                                alloc_scratch_vreg(function, &mut next_vreg, sh2_id, 1, gpr64_class)
                            };
                            new_insts.push(SelectedInstruction {
                                id: sh2_id,
                                kind: SelectedInstructionKind::ShiftRightU64Immediate {
                                    shift: shift - 1,
                                },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[t3, quotient]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: if q_is_final {
                                    std::mem::take(&mut inst.provenance)
                                } else {
                                    prov.clone()
                                },
                            });
                            quotient
                        }
                    };

                    // 4. For remainder: dst = lhs - q * rhs.
                    if is_rem {
                        let prod_id = next_instruction_id(&mut next_inst);
                        let prod =
                            alloc_scratch_vreg(function, &mut next_vreg, prod_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: prod_id,
                            kind: SelectedInstructionKind::WrappingMultiplyI64,
                            constraint: keys.multiply_i64,
                            operands: make_operands(mulrow, &[q_vreg, right_register, prod]).into(),
                            implicit_uses: (mulrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mulrow.implicit_defs.as_slice()).into(),
                            clobbers: (mulrow.clobbers.as_slice()).into(),
                            provenance: prov,
                        });
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[left_register, prod, destination])
                                .into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                    }
                    handled = true;
                }
            } else if simple
                && let SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate } =
                    inst.kind
                && inst.operands.len() == 2
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                if immediate == 0 {
                    if let Some(materialize_row) = mat_row
                        && !row_clobbers_beyond(materialize_row, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(materialize_row, &[destination]).into(),
                            implicit_uses: (materialize_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (materialize_row.implicit_defs.as_slice()).into(),
                            clobbers: (materialize_row.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate == 1 {
                    if let Some(copy_constraint) = copy_row
                        && !row_clobbers_beyond(copy_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::CopyI64,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_constraint, &[source, destination]).into(),
                            implicit_uses: (copy_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (copy_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate > 1 && (immediate as u32).is_power_of_two() {
                    let shift = immediate.trailing_zeros() as u8;
                    if let Some(shift_constraint) = shift_row
                        && !row_clobbers_beyond(shift_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(shift_constraint, &[source, destination])
                                .into(),
                            implicit_uses: (shift_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (shift_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (shift_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                }
            } else if (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactDivideI64 { .. }
                        | SelectedInstructionKind::WrappingDivideI64 { .. }
                        | SelectedInstructionKind::ExactRemainderI64 { .. }
                        | SelectedInstructionKind::WrappingRemainderI64 { .. }
                )
                && matches!(inst.operands.len(), 3 | 4)
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && (inst.operands.len() == 3
                    || inst.operands[3].access == RegisterOperandAccess::Use
                    || (inst.operands[3].access == RegisterOperandAccess::Def
                        && vreg_uses
                            .get(inst.operands[3].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(1)
                            == 0))
            {
                let left_register = inst.operands[0].virtual_register;
                let right_register = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                let left_gpr = is_gpr64
                    .get(left_register.0 as usize)
                    .copied()
                    .unwrap_or(false);
                let destination_gpr = is_gpr64
                    .get(destination.0 as usize)
                    .copied()
                    .unwrap_or(false);
                let is_rem = matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactRemainderI64 { .. }
                        | SelectedInstructionKind::WrappingRemainderI64 { .. }
                );
                if left_gpr
                    && destination_gpr
                    && let Some(divisor) = lookup_const(right_register, &local_consts)
                    && divisor >= 2
                    && divisor <= i64::MAX as u64
                    && let (Some(mrow), Some(mhrow), Some(srow), Some(subrow), Some(mulrow)) =
                        (mat_row, mulhi_row, shift_row, sub_row, mul_row)
                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                    && !row_clobbers_beyond(mhrow, &inst.clobbers)
                    && !row_clobbers_beyond(srow, &inst.clobbers)
                    && !row_clobbers_beyond(subrow, &inst.clobbers)
                    && !row_clobbers_beyond(mulrow, &inst.clobbers)
                    && !row_clobbers_beyond(add_row, &inst.clobbers)
                {
                    // Only the final instruction keeps `inst.provenance` (including work
                    // settlements); intermediate steps clear work so work is settled once
                    // and AArch64 shifted-ALU fusion never merges duplicate work sites.
                    let mut prov = inst.provenance.clone();
                    prov.clear_work();
                    let q_vreg = if divisor.is_power_of_two() {
                        let shift_bits = divisor.trailing_zeros() as u8;
                        // sign = lhs >>s 63
                        let s1_id = next_instruction_id(&mut next_inst);
                        let s1 =
                            alloc_scratch_vreg(function, &mut next_vreg, s1_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: s1_id,
                            kind: SelectedInstructionKind::ShiftRightI64Immediate { shift: 63 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[left_register, s1]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // bias = sign >>u (64 - k)
                        let b_id = next_instruction_id(&mut next_inst);
                        let bias =
                            alloc_scratch_vreg(function, &mut next_vreg, b_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: b_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate {
                                shift: 64 - shift_bits,
                            },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[s1, bias]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // adj = lhs + bias
                        let a_id = next_instruction_id(&mut next_inst);
                        let adj =
                            alloc_scratch_vreg(function, &mut next_vreg, a_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: a_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[left_register, bias, adj]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // q = adj >>s k
                        let q_is_final = !is_rem;
                        let q_id = if q_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let quotient = if q_is_final {
                            destination
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, q_id, 1, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: q_id,
                            kind: SelectedInstructionKind::ShiftRightI64Immediate {
                                shift: shift_bits,
                            },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[adj, quotient]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: if q_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        quotient
                    } else {
                        let (magic_s, shift, add) = magic_signed_i64(divisor);
                        let mat_id = next_instruction_id(&mut next_inst);
                        let magic_vreg =
                            alloc_scratch_vreg(function, &mut next_vreg, mat_id, 0, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: mat_id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::signed(
                                    magic_s,
                                ),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(mrow, &[magic_vreg]).into(),
                            implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                            clobbers: (mrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        let hi_id = next_instruction_id(&mut next_inst);
                        let high_index = if mhrow.operands.len() == 4 { 3 } else { 2 };
                        let hi0 = alloc_scratch_vreg(
                            function,
                            &mut next_vreg,
                            hi_id,
                            high_index,
                            gpr64_class,
                        );
                        let hi_ops = if mhrow.operands.len() == 4 {
                            let low =
                                alloc_scratch_vreg(function, &mut next_vreg, hi_id, 2, gpr64_class);
                            make_operands(mhrow, &[left_register, magic_vreg, low, hi0])
                        } else {
                            make_operands(mhrow, &[left_register, magic_vreg, hi0])
                        };
                        new_insts.push(SelectedInstruction {
                            id: hi_id,
                            kind: SelectedInstructionKind::MultiplyHighI64,
                            constraint: keys.remainder_u64,
                            operands: (hi_ops).into(),
                            implicit_uses: (mhrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mhrow.implicit_defs.as_slice()).into(),
                            clobbers: (mhrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        let hi1 = if add {
                            let add_id = next_instruction_id(&mut next_inst);
                            let temp_vreg = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                add_id,
                                2,
                                gpr64_class,
                            );
                            new_insts.push(SelectedInstruction {
                                id: add_id,
                                kind: SelectedInstructionKind::WrappingAddI64,
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[hi0, left_register, temp_vreg])
                                    .into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: prov.clone(),
                            });
                            temp_vreg
                        } else {
                            hi0
                        };
                        let hi2 = if shift > 0 {
                            let sh_id = next_instruction_id(&mut next_inst);
                            let temp_vreg =
                                alloc_scratch_vreg(function, &mut next_vreg, sh_id, 1, gpr64_class);
                            new_insts.push(SelectedInstruction {
                                id: sh_id,
                                kind: SelectedInstructionKind::ShiftRightI64Immediate { shift },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[hi1, temp_vreg]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: prov.clone(),
                            });
                            temp_vreg
                        } else {
                            hi1
                        };
                        // sign = lhs >>u 63 (1 if lhs < 0 else 0)
                        let sgn_id = next_instruction_id(&mut next_inst);
                        let sgn =
                            alloc_scratch_vreg(function, &mut next_vreg, sgn_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sgn_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate { shift: 63 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[left_register, sgn]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // q = hi2 + sign
                        let q_is_final = !is_rem;
                        let q_id = if q_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let quotient = if q_is_final {
                            destination
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, q_id, 2, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: q_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[hi2, sgn, quotient]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: if q_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        quotient
                    };

                    if is_rem {
                        let prod_id = next_instruction_id(&mut next_inst);
                        let prod_operand = if divisor.is_power_of_two() { 1 } else { 2 };
                        let prod = alloc_scratch_vreg(
                            function,
                            &mut next_vreg,
                            prod_id,
                            prod_operand,
                            gpr64_class,
                        );
                        if divisor.is_power_of_two() {
                            let shift_bits = divisor.trailing_zeros() as u8;
                            new_insts.push(SelectedInstruction {
                                id: prod_id,
                                kind: SelectedInstructionKind::ShiftLeftI64Immediate {
                                    shift: shift_bits,
                                },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[q_vreg, prod]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: prov,
                            });
                        } else {
                            new_insts.push(SelectedInstruction {
                                id: prod_id,
                                kind: SelectedInstructionKind::WrappingMultiplyI64,
                                constraint: keys.multiply_i64,
                                operands: make_operands(mulrow, &[q_vreg, right_register, prod])
                                    .into(),
                                implicit_uses: (mulrow.implicit_uses.as_slice()).into(),
                                implicit_defs: (mulrow.implicit_defs.as_slice()).into(),
                                clobbers: (mulrow.clobbers.as_slice()).into(),
                                provenance: prov,
                            });
                        }
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[left_register, prod, destination])
                                .into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                    }
                    handled = true;
                }
            }

            if handled {
                block_changed = true;
                // Invalidate any local constant entry for the overwritten dst.
                if let Some(last) = new_insts.last() {
                    for operand in &last.operands {
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            local_consts.remove(operand.virtual_register.0);
                        }
                    }
                }
            } else {
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        local_consts.remove(operand.virtual_register.0);
                    }
                }
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && let Some(constant) = integer_value_to_u64(value.into_integer_value())
                {
                    local_consts.insert(inst.operands[0].virtual_register.0, constant);
                } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && let Some(constant) =
                        lookup_const(inst.operands[0].virtual_register, &local_consts)
                {
                    local_consts.insert(inst.operands[1].virtual_register.0, constant);
                }
                new_insts.push(inst);
            }
        }
        function.blocks[block_index].instructions = new_insts;
        if block_changed {
            any_changed = true;
        }
    }

    any_changed
}
