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
    let mut const_defs: HashMap<VirtualRegisterId, (usize, usize)> = HashMap::new();
    let mut folded_into: HashMap<VirtualRegisterId, (usize, usize)> = HashMap::new();

    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        let mut consts: HashMap<VirtualRegisterId, u64> = HashMap::new();
        let mut u8_clean: HashSet<VirtualRegisterId> = HashSet::new();
        let mut u16_clean: HashSet<VirtualRegisterId> = HashSet::new();
        let mut u32_clean: HashSet<VirtualRegisterId> = HashSet::new();
        let mut linear_offset: HashMap<VirtualRegisterId, (VirtualRegisterId, u64)> =
            HashMap::new();
        let mut indexed_bva: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId> =
            HashMap::new();
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            let mut rewrite = |inst: &mut SelectedInstruction,
                               kind: SelectedInstructionKind,
                               key: RegisterConstraintKey,
                               row: &RegisterInstructionConstraint,
                               vregs: &[VirtualRegisterId]| {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && const_defs.contains_key(&op.virtual_register)
                        && !vregs.contains(&op.virtual_register)
                    {
                        folded_into
                            .entry(op.virtual_register)
                            .or_insert((b_idx, i_idx));
                    }
                }
                inst.kind = kind;
                inst.constraint = key;
                inst.operands = make_operands(row, vregs);
                inst.implicit_uses = row.implicit_uses.clone();
                inst.implicit_defs = row.implicit_defs.clone();
                inst.clobbers = row.clobbers.clone();
            };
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
                            && inst.provenance.edges.is_empty()
                            && inst.provenance.obligations.is_empty()
                        {
                            const_defs.insert(dst, (b_idx, i_idx));
                        }
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some(v) = integer_value_to_u64(value)
                        {
                            consts.insert(dst, v);
                            if v <= 0xff {
                                u8_clean.insert(dst);
                            }
                            if v <= 0xffff {
                                u16_clean.insert(dst);
                            }
                            if v <= 0xffff_ffff {
                                u32_clean.insert(dst);
                            }
                        } else {
                            consts.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&v) = consts.get(&src) {
                                consts.insert(dst, v);
                            } else {
                                consts.remove(&dst);
                            }
                            if let Some(&lin) = linear_offset.get(&src) {
                                linear_offset.insert(dst, lin);
                            } else {
                                linear_offset.remove(&dst);
                            }
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            if u16_clean.contains(&src) {
                                u16_clean.insert(dst);
                            }
                            if u32_clean.contains(&src) {
                                u32_clean.insert(dst);
                            }
                        } else {
                            consts.remove(&dst);
                            linear_offset.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        linear_offset.remove(&dst);
                        if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&src) {
                            let (root, base_off) =
                                linear_offset.get(&src).copied().unwrap_or((src, 0));
                            if let Some(total) = base_off.checked_add(u64::from(byte_offset)) {
                                linear_offset.insert(dst, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        linear_offset.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&src)
                            && let Some(imm) = integer_value_to_u64(immediate)
                        {
                            let (root, base_off) =
                                linear_offset.get(&src).copied().unwrap_or((src, 0));
                            if let Some(total) = base_off.checked_add(imm) {
                                linear_offset.insert(dst, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load8Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            consts.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                u8_clean.insert(dst);
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load16Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            consts.remove(&dst);
                            u8_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load32Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            consts.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU8 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if u8_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            u8_clean.insert(dst);
                            u16_clean.insert(dst);
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU16 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if u16_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            u16_clean.insert(dst);
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU32 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if u32_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            if u16_clean.contains(&src) {
                                u16_clean.insert(dst);
                            }
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let pair = consts
                            .get(&rhs)
                            .copied()
                            .map(|c| (lhs, c))
                            .or_else(|| consts.get(&lhs).copied().map(|c| (rhs, c)));
                        if let Some((base, c)) = pair
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if (c == 0xff && u8_clean.contains(&base))
                                || (c == 0xffff && u16_clean.contains(&base))
                                || (c == 0xffff_ffff && u32_clean.contains(&base))
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if (1..=0x7fff_ffff).contains(&c) && (c & (c + 1)) == 0 {
                                let width = (c + 1).trailing_zeros() as u8;
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseAndI64Mask { width },
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            }
                        }
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some((_, c)) = pair
                        {
                            if c <= 0xff {
                                u8_clean.insert(dst);
                            }
                            if c <= 0xffff {
                                u16_clean.insert(dst);
                            }
                            if c <= 0xffff_ffff {
                                u32_clean.insert(dst);
                            }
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
                        let pair = consts
                            .get(&rhs)
                            .copied()
                            .map(|c| (lhs, c))
                            .or_else(|| consts.get(&lhs).copied().map(|c| (rhs, c)));
                        if let Some((base, c)) = pair
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 1 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if c >= 2 && c.is_power_of_two() {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: c.trailing_zeros() as u8,
                                    },
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c) {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c) {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                if !multi_def_vregs.contains(&dst) {
                                    if c >= 56 {
                                        u8_clean.insert(dst);
                                    }
                                    if c >= 48 {
                                        u16_clean.insert(dst);
                                    }
                                    if c >= 32 {
                                        u32_clean.insert(dst);
                                    }
                                }
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c) {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightI64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            }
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
                            } else if environment.admits_scalar_unsigned_immediate(c)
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
                                if !multi_def_vregs.contains(&dst)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    let (root, base_off) =
                                        linear_offset.get(&base).copied().unwrap_or((base, 0));
                                    if let Some(total) = base_off.checked_add(c) {
                                        linear_offset.insert(dst, (root, total));
                                    }
                                }
                                continue;
                            }
                        }
                        if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                            && !multi_def_vregs.contains(&dst)
                        {
                            // Reassociate `ByteViewAddress(base, idx + C)` into
                            // `AddressOffset(ByteViewAddress(base, idx), C)` when
                            // `ByteViewAddress(base, idx)` is already computed in this block.
                            let reassoc = [(lhs, rhs), (rhs, lhs)].into_iter().find_map(
                                |(ptr_op, idx_op)| {
                                    let &(root_idx, off) = linear_offset.get(&idx_op)?;
                                    let &base_ptr = indexed_bva.get(&(ptr_op, root_idx))?;
                                    Some((base_ptr, off))
                                },
                            );
                            if let Some((base_ptr, off)) = reassoc
                                && is_pure_scalar_provenance(&inst.provenance)
                            {
                                if off == 0
                                    && let Some(row) = copy_row
                                    && is_untied(row, 2)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[base_ptr, dst],
                                    );
                                    consts.remove(&dst);
                                    linear_offset.remove(&dst);
                                    continue;
                                } else if environment.admits_scalar_unsigned_immediate(off)
                                    && let (Some(key), Some(row)) = (ao_key, ao_row)
                                    && is_untied(row, 2)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::AddressOffset {
                                            byte_offset: off as u32,
                                        },
                                        key,
                                        row,
                                        &[base_ptr, dst],
                                    );
                                    consts.remove(&dst);
                                    linear_offset.insert(dst, (base_ptr, off));
                                    continue;
                                }
                            }
                            if !multi_def_vregs.contains(&lhs) && !multi_def_vregs.contains(&rhs) {
                                indexed_bva.entry((lhs, rhs)).or_insert(dst);
                                indexed_bva.entry((rhs, lhs)).or_insert(dst);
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
                            && environment.admits_scalar_unsigned_immediate(c)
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
                            if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&base) {
                                let (root, base_off) =
                                    linear_offset.get(&base).copied().unwrap_or((base, 0));
                                if let Some(total) = base_off.checked_add(c) {
                                    linear_offset.insert(dst, (root, total));
                                }
                            }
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
                            && environment.admits_scalar_unsigned_immediate(c)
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
                            } else if environment.admits_scalar_unsigned_immediate(c)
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
                    u8_clean.remove(&op.virtual_register);
                    u16_clean.remove(&op.virtual_register);
                    u32_clean.remove(&op.virtual_register);
                    linear_offset.remove(&op.virtual_register);
                }
            }
        }
    }

    if !folded_into.is_empty() {
        let used = collect_used_vregs(function);
        for (const_vreg, (cons_b, cons_i)) in folded_into {
            if used.contains(&const_vreg) || multi_def_vregs.contains(&const_vreg) {
                continue;
            }
            let Some(&(mat_b, mat_i)) = const_defs.get(&const_vreg) else {
                continue;
            };
            if (mat_b, mat_i) == (cons_b, cons_i) {
                continue;
            }
            let (ops, work) = {
                let mat = &mut function.blocks[mat_b].instructions[mat_i];
                if !mat.provenance.edges.is_empty() || !mat.provenance.obligations.is_empty() {
                    continue;
                }
                (
                    std::mem::take(&mut mat.provenance.operations),
                    std::mem::take(&mut mat.provenance.work),
                )
            };
            let cons = &mut function.blocks[cons_b].instructions[cons_i];
            let mut merged_ops = ops;
            merged_ops.extend(std::mem::take(&mut cons.provenance.operations));
            cons.provenance.operations = merged_ops;
            let mut merged_work = work;
            merged_work.extend(std::mem::take(&mut cons.provenance.work));
            cons.provenance.work = merged_work;
        }
    }
}

fn is_materialize_boolean(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

fn is_scalar_compare(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64Immediate { .. }
    )
}

pub(super) fn collect_vreg_use_counts(
    function: &SelectedFunction,
) -> HashMap<VirtualRegisterId, usize> {
    let mut counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    *counts.entry(op.virtual_register).or_insert(0) += 1;
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            *counts.entry(op.virtual_register).or_insert(0) += 1;
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    *counts.entry(register).or_insert(0) += 1;
                }
            });
        }
    }
    counts
}

pub(super) fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    source: SelectedInstructionProvenance,
) {
    let source = source.into_data();
    let mut ops = source.operations;
    ops.extend(std::mem::take(&mut target.operations));
    target.operations = ops;
    let mut work = source.work;
    work.extend(std::mem::take(&mut target.work));
    target.work = work;
    if !source.obligations.is_empty() {
        let mut obligations = source.obligations;
        obligations.extend(std::mem::take(&mut target.obligations));
        obligations.sort();
        obligations.dedup();
        target.obligations = obligations;
    }
    if !source.edges.is_empty() {
        let mut edges = source.edges;
        edges.extend(std::mem::take(&mut target.edges));
        edges.sort();
        edges.dedup();
        target.edges = edges;
    }
}

pub(super) fn term_prov_mut(term: &mut SelectedTerminator) -> &mut SelectedInstructionProvenance {
    match term {
        SelectedTerminator::EliminateEmpty { instruction, .. }
        | SelectedTerminator::InvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationTrap { instruction, .. }
        | SelectedTerminator::Crash { instruction, .. }
        | SelectedTerminator::PrivilegeExit { instruction, .. }
        | SelectedTerminator::HostedExitProcess { instruction, .. }
        | SelectedTerminator::Jump { instruction, .. }
        | SelectedTerminator::ConditionalBranch { instruction, .. }
        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::Return { instruction, .. }
        | SelectedTerminator::TailCall { instruction, .. } => &mut instruction.provenance,
    }
}

/// Eliminate dead `MaterializeBoolean*` / `CompareI64*` pairs (such as fallthrough
/// `cmp x, #0; cset dead, eq`) and fuse `Compare + MaterializeBoolean + CompareZero +
/// ConditionalBranch` directly into `Compare + ConditionalBranch*`.
pub(super) fn fold_boolean_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    let mut changed = false;

    // Pass 1: Remove dead `MaterializeBoolean*` and dead `CompareI64*` (moving their
    // provenance onto the block terminator so work/operation accounting is preserved).
    let use_counts = collect_vreg_use_counts(function);
    let protected_origin_insts: HashSet<SelectedInstructionId> = function
        .virtual_registers
        .iter()
        .filter(|r| use_counts.contains_key(&r.id))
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

    for block in &mut function.blocks {
        let can_transfer_to_term = !matches!(
            block.terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&block.terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let mut nzcv_live = matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        );
        let mut remove_indices = Vec::new();
        for idx in (0..block.instructions.len()).rev() {
            let inst = &block.instructions[idx];
            if is_materialize_boolean(&inst.kind) && inst.operands.len() == 1 {
                let dst = inst.operands[0].virtual_register;
                if use_counts.get(&dst).copied().unwrap_or(0) == 0
                    && !multi_def_vregs.contains(&dst)
                    && !protected_origin_insts.contains(&inst.id)
                    && inst.provenance.edges.is_empty()
                    && inst.provenance.obligations.is_empty()
                    && (can_transfer_to_term || inst.provenance.work.is_empty())
                {
                    remove_indices.push(idx);
                    continue;
                }
                nzcv_live = true;
            } else if is_scalar_compare(&inst.kind) {
                if !nzcv_live
                    && !protected_origin_insts.contains(&inst.id)
                    && inst.provenance.edges.is_empty()
                    && inst.provenance.obligations.is_empty()
                    && (can_transfer_to_term || inst.provenance.work.is_empty())
                {
                    remove_indices.push(idx);
                    continue;
                }
                nzcv_live = false;
            } else if !inst.implicit_uses.is_empty() {
                nzcv_live = true;
            } else if !inst.implicit_defs.is_empty() || !inst.clobbers.is_empty() {
                nzcv_live = false;
            }
        }
        if !remove_indices.is_empty() {
            let mut removed_provs = Vec::with_capacity(remove_indices.len());
            for idx in remove_indices {
                let inst = block.instructions.remove(idx);
                removed_provs.push(inst.provenance);
            }
            let tp = term_prov_mut(&mut block.terminator);
            for p in removed_provs.into_iter().rev() {
                merge_provenance_into(tp, p);
            }
            changed = true;
        }
    }

    // Pass 2: Fuse `[Compare, MaterializeBoolean, (CompareZero, MaterializeBooleanEqual)*,
    // CompareZero|CompareImmediate(1)] + ConditionalBranch` directly into
    // `[Compare] + ConditionalBranch*`.
    let use_counts = collect_vreg_use_counts(function);
    let mut fallthrough_pred_counts: HashMap<SelectedBlockId, usize> = HashMap::new();
    let mut fallthrough_next: HashMap<SelectedBlockId, SelectedBlockId> = HashMap::new();
    for block in &function.blocks {
        let fallthrough = match &block.terminator {
            SelectedTerminator::ConditionalBranch { when_zero, .. }
            | SelectedTerminator::ConditionalBranchZero {
                when_nonzero: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64LessThan {
                when_not_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_not_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_less: when_zero,
                ..
            } => Some(when_zero.block),
            _ => None,
        };
        if let Some(target) = fallthrough {
            *fallthrough_pred_counts.entry(target).or_insert(0) += 1;
            fallthrough_next.insert(block.id, target);
        }
    }
    let entry_block = function.entry_block;

    #[derive(Clone, Copy)]
    enum BooleanBranchFoldPlan {
        KeepEqual {
            invert_branch: bool,
        },
        LessThan {
            signed: bool,
            swap_cmp_operands: bool,
            bump_imm: Option<u64>,
            invert_branch: bool,
        },
    }

    let can_invert_fallthrough = |block_id: SelectedBlockId,
                                  old_nonzero: SelectedBlockId,
                                  old_zero: SelectedBlockId,
                                  fallthrough_pred_counts: &HashMap<SelectedBlockId, usize>,
                                  fallthrough_next: &HashMap<SelectedBlockId, SelectedBlockId>|
     -> bool {
        if old_nonzero == entry_block
            || old_nonzero == block_id
            || old_nonzero == old_zero
            || fallthrough_pred_counts
                .get(&old_nonzero)
                .copied()
                .unwrap_or(0)
                != 0
        {
            return false;
        }
        let mut cursor = Some(old_nonzero);
        for _ in 0..=fallthrough_next.len() {
            let Some(next) = cursor else {
                return true;
            };
            if next == block_id {
                return false;
            }
            cursor = fallthrough_next.get(&next).copied();
        }
        false
    };

    let keys = environment.selected_keys();
    let cond_branch_row = environment.constraint(keys.conditional_branch);

    for block in &mut function.blocks {
        while matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ) {
            let n = block.instructions.len();
            let (mut true_is_when_zero, mut cur_vreg, mut cursor, from_branch_if_zero) =
                match &block.terminator {
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                            && instruction.operands.len() == 1
                            && instruction.operands[0].access == RegisterOperandAccess::Use
                            && instruction.operands[0].fixed_view.is_none()
                            && instruction.operands[0].tied_to.is_none()
                            && cond_branch_row.is_some()
                            && n >= 2 =>
                    {
                        (false, instruction.operands[0].virtual_register, n, true)
                    }
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind
                            == SelectedInstructionKind::ConditionalBranchNonZero
                            && n >= 3 =>
                    {
                        let cmp_final = &block.instructions[n - 1];
                        let tiwz = match cmp_final.kind {
                            SelectedInstructionKind::CompareI64Zero
                                if cmp_final.operands.len() == 1 =>
                            {
                                false
                            }
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if cmp_final.operands.len() == 1
                                    && matches!(
                                        immediate,
                                        IntegerValue::Unsigned(1) | IntegerValue::Signed(1)
                                    ) =>
                            {
                                true
                            }
                            _ => break,
                        };
                        if !cmp_final.provenance.edges.is_empty()
                            || !cmp_final.provenance.obligations.is_empty()
                        {
                            break;
                        }
                        (tiwz, cmp_final.operands[0].virtual_register, n - 1, false)
                    }
                    _ => break,
                };

            // Absorb any trailing `BooleanNot` pairs `[CompareI64Zero(prev), MaterializeBooleanEqual(cur)]`
            // only when another `[Compare, MaterializeBoolean]` feeds `prev`.
            while cursor >= 4 {
                let cset_not = &block.instructions[cursor - 1];
                let cmp_not = &block.instructions[cursor - 2];
                if cset_not.kind != SelectedInstructionKind::MaterializeBooleanEqual
                    || cset_not.operands.len() != 1
                    || cmp_not.kind != SelectedInstructionKind::CompareI64Zero
                    || cmp_not.operands.len() != 1
                {
                    break;
                }
                let v_out = cset_not.operands[0].virtual_register;
                let v_in = cmp_not.operands[0].virtual_register;
                if v_out != cur_vreg
                    || use_counts.get(&v_out).copied().unwrap_or(0) != 1
                    || multi_def_vregs.contains(&v_out)
                    || !cset_not.provenance.edges.is_empty()
                    || !cset_not.provenance.obligations.is_empty()
                    || !cmp_not.provenance.edges.is_empty()
                    || !cmp_not.provenance.obligations.is_empty()
                {
                    break;
                }
                let prev_cset = &block.instructions[cursor - 3];
                let prev_cmp = &block.instructions[cursor - 4];
                if !is_scalar_compare(&prev_cmp.kind)
                    || !is_materialize_boolean(&prev_cset.kind)
                    || prev_cset.operands.len() != 1
                    || prev_cset.operands[0].virtual_register != v_in
                    || use_counts.get(&v_in).copied().unwrap_or(0) != 1
                    || multi_def_vregs.contains(&v_in)
                    || !prev_cset.provenance.edges.is_empty()
                    || !prev_cset.provenance.obligations.is_empty()
                {
                    break;
                }
                true_is_when_zero = !true_is_when_zero;
                cur_vreg = v_in;
                cursor -= 2;
            }

            if cursor < 2 {
                break;
            }
            let cmp_base = &block.instructions[cursor - 2];
            let cset_base = &block.instructions[cursor - 1];
            if !is_scalar_compare(&cmp_base.kind)
                || !is_materialize_boolean(&cset_base.kind)
                || cset_base.operands.len() != 1
                || cset_base.operands[0].virtual_register != cur_vreg
                || use_counts.get(&cur_vreg).copied().unwrap_or(0) != 1
                || multi_def_vregs.contains(&cur_vreg)
                || !cset_base.provenance.edges.is_empty()
                || !cset_base.provenance.obligations.is_empty()
            {
                break;
            }

            let SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } = &block.terminator
            else {
                unreachable!()
            };
            let can_invert = can_invert_fallthrough(
                block.id,
                when_nonzero.block,
                when_zero.block,
                &fallthrough_pred_counts,
                &fallthrough_next,
            );

            let plan = match cset_base.kind {
                SelectedInstructionKind::MaterializeBooleanEqual => {
                    if true_is_when_zero {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: false,
                        })
                    } else if can_invert {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: true,
                        })
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan => {
                    let signed =
                        cset_base.kind == SelectedInstructionKind::MaterializeBooleanI64LessThan;
                    if !true_is_when_zero {
                        Some(BooleanBranchFoldPlan::LessThan {
                            signed,
                            swap_cmp_operands: false,
                            bump_imm: None,
                            invert_branch: false,
                        })
                    } else if can_invert {
                        Some(BooleanBranchFoldPlan::LessThan {
                            signed,
                            swap_cmp_operands: false,
                            bump_imm: None,
                            invert_branch: true,
                        })
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
                    let signed =
                        cset_base.kind == SelectedInstructionKind::MaterializeBooleanI64LessOrEqual;
                    if cmp_base.kind == SelectedInstructionKind::CompareI64
                        && cmp_base.operands.len() == 2
                        && cmp_base.operands[0].fixed_view.is_none()
                        && cmp_base.operands[1].fixed_view.is_none()
                        && cmp_base.operands[0].tied_to.is_none()
                        && cmp_base.operands[1].tied_to.is_none()
                    {
                        if true_is_when_zero {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: true,
                                bump_imm: None,
                                invert_branch: false,
                            })
                        } else if can_invert {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: true,
                                bump_imm: None,
                                invert_branch: true,
                            })
                        } else {
                            None
                        }
                    } else if let SelectedInstructionKind::CompareI64Immediate { immediate } =
                        cmp_base.kind
                        && let Some(imm) = integer_value_to_u64(immediate)
                        && let Some(bumped) = imm.checked_add(1)
                        && environment.admits_scalar_unsigned_immediate(bumped)
                    {
                        if !true_is_when_zero {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: false,
                                bump_imm: Some(bumped),
                                invert_branch: false,
                            })
                        } else if can_invert {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: false,
                                bump_imm: Some(imm + 1),
                                invert_branch: true,
                            })
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some(plan) = plan else {
                break;
            };

            let removed_tail: Vec<_> = block.instructions.drain((cursor - 1)..).collect();
            let cmp_inst = block.instructions.last_mut().unwrap();
            for inst in removed_tail {
                merge_provenance_into(&mut cmp_inst.provenance, inst.provenance);
            }

            let SelectedTerminator::ConditionalBranch {
                mut instruction,
                mut when_nonzero,
                mut when_zero,
            } = block.terminator.clone()
            else {
                unreachable!()
            };
            if from_branch_if_zero {
                let cb_row = cond_branch_row.expect("checked above");
                instruction.kind = SelectedInstructionKind::ConditionalBranchNonZero;
                instruction.constraint = keys.conditional_branch;
                instruction.operands.clear();
                instruction.implicit_uses = cb_row.implicit_uses.clone();
                instruction.implicit_defs = cb_row.implicit_defs.clone();
                instruction.clobbers = cb_row.clobbers.clone();
            }
            let invert_branch = match plan {
                BooleanBranchFoldPlan::KeepEqual { invert_branch } => invert_branch,
                BooleanBranchFoldPlan::LessThan {
                    swap_cmp_operands,
                    bump_imm,
                    invert_branch,
                    ..
                } => {
                    if swap_cmp_operands {
                        let lhs = cmp_inst.operands[0].virtual_register;
                        cmp_inst.operands[0].virtual_register =
                            cmp_inst.operands[1].virtual_register;
                        cmp_inst.operands[1].virtual_register = lhs;
                    }
                    if let Some(new_imm) = bump_imm {
                        cmp_inst.kind = SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(u128::from(new_imm)),
                        };
                    }
                    invert_branch
                }
            };
            if invert_branch {
                if let Some(count) = fallthrough_pred_counts.get_mut(&when_zero.block) {
                    *count = count.saturating_sub(1);
                }
                std::mem::swap(&mut when_nonzero, &mut when_zero);
                *fallthrough_pred_counts.entry(when_zero.block).or_insert(0) += 1;
                fallthrough_next.insert(block.id, when_zero.block);
            }
            block.terminator = match plan {
                BooleanBranchFoldPlan::KeepEqual { .. } => SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                },
                BooleanBranchFoldPlan::LessThan { signed: true, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchI64LessThan;
                    SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less: when_nonzero,
                        when_not_less: when_zero,
                    }
                }
                BooleanBranchFoldPlan::LessThan { signed: false, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchU64LessThan;
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less: when_nonzero,
                        when_not_less: when_zero,
                    }
                }
            };
            changed = true;
        }
    }

    changed
}

pub(super) fn eliminate_dead_local_stores_cfg(
    function: &mut SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    local_slots: &HashSet<LocalStorageSlotId>,
    frame_slot_ptr: &HashMap<VirtualRegisterId, (FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &HashMap<usize, HashSet<LocalStorageSlotId>>,
    protected_origin_insts: &HashSet<SelectedInstructionId>,
) -> bool {
    if local_slots.is_empty() || function.blocks.is_empty() {
        return false;
    }
    let mut slots: Vec<LocalStorageSlotId> = local_slots
        .iter()
        .copied()
        .filter(|s| slot_sizes.get(s).copied().unwrap_or(0) > 0)
        .collect();
    slots.sort();
    if slots.is_empty() {
        return false;
    }

    let mut slot_base: HashMap<LocalStorageSlotId, (usize, usize)> = HashMap::new();
    let mut total_bytes = 0usize;
    for s in slots {
        let sz = slot_sizes[&s];
        slot_base.insert(s, (total_bytes, sz));
        total_bytes += sz;
    }
    if total_bytes == 0 {
        return false;
    }

    let n = function.blocks.len();
    let id_to_idx: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let succs: Vec<Vec<usize>> = function
        .blocks
        .iter()
        .map(|b| {
            terminator_successors(&b.terminator)
                .into_iter()
                .filter_map(|e| id_to_idx.get(&e.block).copied())
                .collect()
        })
        .collect();

    let mut live_in = vec![vec![false; total_bytes]; n];
    let mut live_out = vec![vec![false; total_bytes]; n];

    let apply_inst_backward = |inst: &SelectedInstruction, live: &mut [bool]| {
        if let Some((slot, writes, byte_offset, width)) = direct_frame_access(&inst.kind) {
            if let FrameStorageSlotId::Local(s) = slot
                && let Some(&(base, sz)) = slot_base.get(&s)
            {
                let off = byte_offset as usize;
                if off + width <= sz {
                    if writes {
                        live[base + off..base + off + width].fill(false);
                    } else {
                        live[base + off..base + off + width].fill(true);
                    }
                } else {
                    live[base..base + sz].fill(true);
                }
            }
            return;
        }
        if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
            if let Some(&(FrameStorageSlotId::Local(s), off)) = inst
                .operands
                .first()
                .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                && let Some(&(base, sz)) = slot_base.get(&s)
            {
                let total_off = (off as usize) + (byte_offset as usize);
                if total_off + width <= sz {
                    if writes {
                        live[base + total_off..base + total_off + width].fill(false);
                    } else {
                        live[base + total_off..base + total_off + width].fill(true);
                    }
                } else {
                    live[base..base + sz].fill(true);
                }
            }
            return;
        }
        if let Some(spec) = packed_op_spec(&inst.kind) {
            if let Some(&(FrameStorageSlotId::Local(s), off)) = inst
                .operands
                .get(spec.in_count)
                .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                && let Some(&(base, sz)) = slot_base.get(&s)
            {
                let total_off = off as usize;
                let w = spec.out_bytes as usize;
                if total_off + w <= sz {
                    live[base + total_off..base + total_off + w].fill(false);
                }
            }
            for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                if let Some(&(FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .get(i)
                    .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    && let Some(&(base, sz)) = slot_base.get(&s)
                {
                    let total_off = off as usize;
                    let w = width as usize;
                    if total_off + w <= sz {
                        live[base + total_off..base + total_off + w].fill(true);
                    } else {
                        live[base..base + sz].fill(true);
                    }
                }
            }
            return;
        }
        if !matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                | SelectedInstructionKind::FrameAddress { .. }
        ) {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&(FrameStorageSlotId::Local(s), _)) =
                        frame_slot_ptr.get(&op.virtual_register)
                    && let Some(&(base, sz)) = slot_base.get(&s)
                {
                    live[base..base + sz].fill(true);
                }
            }
        }
    };

    loop {
        let mut changed = false;
        for b_idx in (0..n).rev() {
            let mut cur = vec![false; total_bytes];
            for &succ in &succs[b_idx] {
                for (dst, &src) in cur.iter_mut().zip(live_in[succ].iter()) {
                    *dst |= src;
                }
            }
            if let Some(read_slots) = structural_edge_read_slots.get(&b_idx) {
                for s in read_slots {
                    if let Some(&(base, sz)) = slot_base.get(s) {
                        cur[base..base + sz].fill(true);
                    }
                }
            }
            live_out[b_idx].copy_from_slice(&cur);
            for inst in function.blocks[b_idx].instructions.iter().rev() {
                apply_inst_backward(inst, &mut cur);
            }
            if cur != live_in[b_idx] {
                live_in[b_idx] = cur;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut any_removed = false;
    for b_idx in 0..n {
        let can_transfer_to_term = !matches!(
            function.blocks[b_idx].terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&function.blocks[b_idx].terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let can_transfer_edges_to_term = can_transfer_to_term
            && matches!(
                function.blocks[b_idx].origin,
                SelectedBlockOrigin::EdgeTransfer { .. }
            )
            && matches!(
                function.blocks[b_idx].terminator,
                SelectedTerminator::Jump { .. }
            );
        let has_transfer_host = !can_transfer_to_term
            && function.blocks[b_idx].instructions.iter().any(|inst| {
                is_provenance_transfer_host(inst)
                    && !matches!(
                        direct_frame_access(&inst.kind),
                        Some((FrameStorageSlotId::Local(_), true, ..))
                    )
                    && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
            });
        let can_transfer_work = can_transfer_to_term || has_transfer_host;
        let insts = &mut function.blocks[b_idx].instructions;
        let mut live = live_out[b_idx].clone();
        let mut removed = vec![false; insts.len()];

        for (idx, inst) in insts.iter().enumerate().rev() {
            let write_loc = match direct_frame_access(&inst.kind) {
                Some((FrameStorageSlotId::Local(s), true, byte_offset, width))
                    if slot_base.contains_key(&s) =>
                {
                    Some((s, byte_offset as usize, width))
                }
                _ => {
                    if let Some((true, byte_offset, width)) = pointer_access(&inst.kind)
                        && let Some(&(FrameStorageSlotId::Local(s), off)) = inst
                            .operands
                            .first()
                            .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                        && slot_base.contains_key(&s)
                    {
                        Some((s, (off as usize) + (byte_offset as usize), width))
                    } else {
                        None
                    }
                }
            };
            if let Some((s, off, width)) = write_loc {
                let (base, sz) = slot_base[&s];
                if off + width <= sz {
                    let slice = &mut live[base + off..base + off + width];
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && inst.provenance.obligations.is_empty()
                            && (inst.provenance.edges.is_empty() || can_transfer_edges_to_term));
                    if !slice.iter().any(|&b| b)
                        && prov_ok
                        && !protected_origin_insts.contains(&inst.id)
                    {
                        removed[idx] = true;
                        continue;
                    }
                }
            }
            apply_inst_backward(inst, &mut live);
        }

        if removed.iter().any(|&r| r) {
            any_removed = true;
            let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
            let mut keep = Vec::with_capacity(insts.len());
            for (idx, inst) in std::mem::take(insts).into_iter().enumerate() {
                if removed[idx] {
                    if !is_pure_provenance(&inst.provenance) {
                        transferred_provs.push(inst.provenance);
                    }
                } else {
                    keep.push(inst);
                }
            }
            *insts = keep;
            if !transferred_provs.is_empty() {
                if can_transfer_to_term {
                    let tp = term_prov_mut(&mut function.blocks[b_idx].terminator);
                    for p in transferred_provs {
                        merge_provenance_into(tp, p);
                    }
                } else if let Some(host) = insts
                    .iter_mut()
                    .rev()
                    .find(|inst| is_provenance_transfer_host(inst))
                {
                    for p in transferred_provs {
                        merge_provenance_into(&mut host.provenance, p);
                    }
                }
            }
        }
    }
    any_removed
}

pub(super) fn dce_and_copy_prop(
    function: &mut SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    non_escaping_slots: &HashSet<LocalStorageSlotId>,
    structural_edge_read_slots: &HashMap<usize, HashSet<LocalStorageSlotId>>,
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
    // Stage 07 assigns every edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if any two members
    // interfere (`UnsupportedEdgeTransfer`). Keep edge-transfer registers out
    // of copy/CSE substitution so we never extend one member's live range
    // across another member's definition.
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Parameter) {
                    fixed_entry_vregs.insert(register);
                }
            });
        }
    }

    let view_places = licm::collect_borrowed_view_places(function);
    let obligation_read_insts: HashSet<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .filter(|access| licm::is_obligation_read_role(&access.role))
        .map(|access| access.instruction)
        .collect();
    let mut write_place_insts: HashMap<SelectedInstructionId, Vec<semantic_vocabulary::PlaceId>> =
        HashMap::new();
    for access in &function.memory_accesses {
        if matches!(access.role, SelectedMemoryAccessRole::WritePlace) {
            write_place_insts
                .entry(access.instruction)
                .or_default()
                .push(access.place);
        }
    }

    loop {
        let mut changed = false;

        let ptr_info = if !view_places.is_empty() {
            Some(licm::build_pointer_origins(function, multi_def_vregs))
        } else {
            None
        };
        let view_desc_load_key =
            |inst: &SelectedInstruction| -> Option<(semantic_vocabulary::PlaceId, u32)> {
                let info = ptr_info.as_ref()?;
                let SelectedInstructionKind::Load64 { byte_offset } = inst.kind else {
                    return None;
                };
                if inst.operands.len() != 2
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Def
                    || !inst.clobbers.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                    || obligation_read_insts.contains(&inst.id)
                {
                    return None;
                }
                let &(licm::LicmPtrRoot::StructuralParam { place, .. }, base_off) =
                    info.origins.get(&inst.operands[0].virtual_register)?
                else {
                    return None;
                };
                if view_places.binary_search(&place).is_err() {
                    return None;
                }
                let total_off = base_off.checked_add(byte_offset)?;
                matches!(total_off, 0 | 8).then_some((place, total_off))
            };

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
                        || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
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

        // Protect every instruction belonging to a NormalizedForeignCall operation
        // (argument setup, stack restore, and scalar/structural result normalization
        // CopyI64) so Stage 09 foreign-call return_transport::resolve always sees the
        // intact contiguous normalization instruction even when the result is unused.
        // A function holds few foreign calls, so a sorted slice answers
        // membership without a map keyed by dense operation IDs.
        let mut protected_foreign_ops: Vec<semantic_vocabulary::OperationId> = function
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            })
            .flat_map(|inst| inst.provenance.operations.iter().copied())
            .collect();
        protected_foreign_ops.sort_unstable();
        protected_foreign_ops.dedup();

        // Propagate CopyI64, CSE identical Load64/PackedLoad128/PackedLoad256, and forward
        // same-block PackedStore256 -> PackedLoad256 on FrameAddress slots.
        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let mut copy_map: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut cached_loads: HashMap<(FrameStorageSlotId, u32, u8), VirtualRegisterId> =
                HashMap::new();
            let mut cached_view_loads: Vec<(
                (semantic_vocabulary::PlaceId, u32),
                VirtualRegisterId,
            )> = Vec::new();
            let mut cached_bva: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId> =
                HashMap::new();
            for inst in &block.instructions {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && ((matches!(inst.kind, SelectedInstructionKind::CopyI64)
                        && is_pure_scalar_provenance(&inst.provenance))
                        || (matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedCopy128Reg
                                | SelectedInstructionKind::PackedCopy256Reg
                        ) && inst.provenance.edges.is_empty()
                            && inst.provenance.obligations.is_empty()))
                    && !inst
                        .provenance
                        .operations
                        .iter()
                        .any(|op| protected_foreign_ops.binary_search(op).is_ok())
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
                                && !fixed_entry_vregs.contains(&prev)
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
                | SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedLoad256 { byte_offset } = inst.kind
                {
                    let width: u8 = match inst.kind {
                        SelectedInstructionKind::Load64 { .. } => 8,
                        SelectedInstructionKind::PackedLoad128 { .. } => 16,
                        SelectedInstructionKind::PackedLoad256 { .. } => 32,
                        _ => unreachable!(),
                    };
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && is_pure_provenance(&inst.provenance)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) =
                            frame_slot_ptr.get(&inst.operands[0].virtual_register)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            if !multi_def_vregs.contains(&dst) && !fixed_entry_vregs.contains(&dst)
                            {
                                let key = (slot, total_off, width);
                                if let Some(&prev) = cached_loads.get(&key) {
                                    let root = copy_map.get(&prev).copied().unwrap_or(prev);
                                    if prev != dst
                                        && !fixed_entry_vregs.contains(&root)
                                        && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                        && vreg_blocks
                                            .get(&dst)
                                            .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                                    {
                                        copy_map.insert(dst, root);
                                    }
                                } else {
                                    cached_loads.insert(key, dst);
                                }
                            }
                        } else if let Some(view_key) = view_desc_load_key(inst)
                            && !multi_def_vregs.contains(&dst)
                            && !fixed_entry_vregs.contains(&dst)
                        {
                            if let Some(prev) = cached_view_loads
                                .iter()
                                .find_map(|&(k, v)| (k == view_key).then_some(v))
                            {
                                let root = copy_map.get(&prev).copied().unwrap_or(prev);
                                if prev != dst
                                    && !fixed_entry_vregs.contains(&root)
                                    && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                    && vreg_blocks
                                        .get(&dst)
                                        .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                                {
                                    copy_map.insert(dst, root);
                                }
                            } else {
                                cached_view_loads.push((view_key, dst));
                            }
                        }
                    }
                } else if let SelectedInstructionKind::PackedStore256 { byte_offset } = inst.kind {
                    if let Some(&(slot, base_off)) = inst
                        .operands
                        .first()
                        .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    {
                        cached_loads.retain(|&(s, _, _), _| s != slot);
                        if inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            let src = inst.operands[1].virtual_register;
                            let root = copy_map.get(&src).copied().unwrap_or(src);
                            if !multi_def_vregs.contains(&root)
                                && !fixed_entry_vregs.contains(&root)
                            {
                                cached_loads.insert((slot, total_off, 32), root);
                            }
                        }
                    } else {
                        cached_loads.retain(|&(s, _, _), _| !escaped_slots.contains(&s));
                    }
                } else if let Some((slot, true, ..)) = direct_frame_access(&inst.kind) {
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
                    if let Some(info) = ptr_info.as_ref() {
                        let dst_idx =
                            usize::from(matches!(inst.kind, SelectedInstructionKind::CopyBytes));
                        if let Some(&(licm::LicmPtrRoot::StructuralParam { place, .. }, _)) = inst
                            .operands
                            .get(dst_idx)
                            .and_then(|o| info.origins.get(&o.virtual_register))
                        {
                            cached_view_loads.retain(|&((p, _), _)| p != place);
                        }
                    }
                    if let Some(places) = write_place_insts.get(&inst.id) {
                        cached_view_loads.retain(|&((p, _), _)| !places.contains(&p));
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
                    if let Some(info) = ptr_info.as_ref()
                        && let Some(&(licm::LicmPtrRoot::StructuralParam { place, .. }, _)) = inst
                            .operands
                            .get(spec.in_count)
                            .and_then(|o| info.origins.get(&o.virtual_register))
                    {
                        cached_view_loads.retain(|&((p, _), _)| p != place);
                    }
                    if let Some(places) = write_place_insts.get(&inst.id) {
                        cached_view_loads.retain(|&((p, _), _)| !places.contains(&p));
                    }
                } else if register_op_purity(&inst.kind).is_none()
                    && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                    && !direct_frame_access(&inst.kind).is_some_and(|(_, writes, ..)| !writes)
                {
                    cached_loads.clear();
                    cached_view_loads.clear();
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

        for block in &mut function.blocks {
            let orig_len = block.instructions.len();
            let can_transfer_to_term = !matches!(
                block.terminator,
                SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
            ) && !terminator_successors(&block.terminator)
                .iter()
                .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
            let can_transfer_edges_to_term = can_transfer_to_term
                && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                && matches!(block.terminator, SelectedTerminator::Jump { .. });
            // A surviving ordinary (`Control::None`, non-call) instruction in the
            // same block can absorb both work and edge provenance from eliminated
            // dead instructions (`CopyI64`, `FrameAddress`, scalar ops, local loads),
            // matching Stage 15 `Control::None` attribution.
            let has_transfer_host = block.instructions.iter().any(|inst| {
                if !is_provenance_transfer_host(inst) {
                    return false;
                }
                let protected = protected_origin_insts.contains(&inst.id)
                    || inst
                        .provenance
                        .operations
                        .iter()
                        .any(|op| protected_foreign_ops.binary_search(op).is_ok());
                let has_any_def = inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    )
                });
                let has_live_def = inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && (used.contains(&op.virtual_register)
                        || multi_def_vregs.contains(&op.virtual_register))
                });
                let removable_load = (pointer_access(&inst.kind)
                    .is_some_and(|(writes, ..)| !writes)
                    && ((!inst.operands.is_empty()
                        && frame_slot_ptr.contains_key(&inst.operands[0].virtual_register))
                        || folded_ext_loads.contains(&inst.id)
                        || view_desc_load_key(inst).is_some()))
                    || (matches!(
                        inst.kind,
                        SelectedInstructionKind::Load32Indexed
                            | SelectedInstructionKind::Load64Indexed
                    ) && folded_ext_loads.contains(&inst.id));
                protected
                    || !has_any_def
                    || has_live_def
                    || (register_op_purity(&inst.kind).is_none() && !removable_load)
            });
            let can_transfer_work = can_transfer_to_term || has_transfer_host;
            let can_transfer_edges = can_transfer_edges_to_term || has_transfer_host;
            let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
            let mut keep = Vec::with_capacity(orig_len);
            for inst in std::mem::take(&mut block.instructions) {
                let protected = protected_origin_insts.contains(&inst.id)
                    || inst
                        .provenance
                        .operations
                        .iter()
                        .any(|op| protected_foreign_ops.binary_search(op).is_ok());
                let has_any_def = inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    )
                });
                let has_live_def = inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && (used.contains(&op.virtual_register)
                        || multi_def_vregs.contains(&op.virtual_register))
                });
                // Instructions with no explicit Def/UseDef operands (e.g. flag-setting
                // compares like `ScalarFloatCompareFlags` or `CompareI64*`) exist solely
                // for their implicit or memory effects and must never be dropped by DCE.
                if protected || !has_any_def || has_live_def {
                    keep.push(inst);
                    continue;
                }
                let removable_action = match register_op_purity(&inst.kind) {
                    Some(true) => {
                        if is_pure_provenance(&inst.provenance) {
                            Some(false)
                        } else if can_transfer_work
                            && (inst.provenance.edges.is_empty() || can_transfer_edges)
                        {
                            Some(true)
                        } else if is_pure_scalar_provenance(&inst.provenance) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    Some(false) => {
                        if is_pure_provenance(&inst.provenance) {
                            Some(false)
                        } else if can_transfer_work
                            && (inst.provenance.edges.is_empty() || can_transfer_edges)
                        {
                            Some(true)
                        } else {
                            None
                        }
                    }
                    None => {
                        if (pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                            && ((!inst.operands.is_empty()
                                && frame_slot_ptr
                                    .contains_key(&inst.operands[0].virtual_register))
                                || folded_ext_loads.contains(&inst.id)
                                || view_desc_load_key(&inst).is_some()))
                            || (matches!(
                                inst.kind,
                                SelectedInstructionKind::Load32Indexed
                                    | SelectedInstructionKind::Load64Indexed
                            ) && folded_ext_loads.contains(&inst.id))
                        {
                            if is_pure_provenance(&inst.provenance) {
                                Some(false)
                            } else if can_transfer_work
                                && (inst.provenance.edges.is_empty() || can_transfer_edges)
                            {
                                Some(true)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                };
                match removable_action {
                    Some(true) => transferred_provs.push(inst.provenance),
                    Some(false) => {}
                    None => keep.push(inst),
                }
            }
            block.instructions = keep;
            if !transferred_provs.is_empty() {
                let mut to_term = Vec::new();
                let mut to_host = Vec::new();
                for p in transferred_provs {
                    let term_ok = if p.edges.is_empty() {
                        can_transfer_to_term
                    } else {
                        can_transfer_edges_to_term
                    };
                    if term_ok {
                        to_term.push(p);
                    } else {
                        to_host.push(p);
                    }
                }
                if !to_term.is_empty() {
                    let tp = term_prov_mut(&mut block.terminator);
                    for p in to_term {
                        merge_provenance_into(tp, p);
                    }
                }
                if !to_host.is_empty()
                    && let Some(host) = block
                        .instructions
                        .iter_mut()
                        .rev()
                        .find(|inst| is_provenance_transfer_host(inst))
                {
                    for p in to_host {
                        merge_provenance_into(&mut host.provenance, p);
                    }
                }
            }
            if block.instructions.len() != orig_len {
                changed = true;
            }
        }
        if eliminate_dead_local_stores_cfg(
            function,
            slot_sizes,
            non_escaping_slots,
            &frame_slot_ptr,
            structural_edge_read_slots,
            &protected_origin_insts,
        ) {
            changed = true;
        }
        if slot_analysis::clear_dead_edge_transfer_structural_bindings(
            function,
            non_escaping_slots,
            &frame_slot_ptr,
        ) {
            changed = true;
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

fn is_provenance_transfer_host(inst: &SelectedInstruction) -> bool {
    !is_call_like_inst(&inst.kind)
        && !matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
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

/// Match an 8-byte slice that represents either the low half (`0..8`, returning `false`)
/// or the high half (`8..16`, returning `true`) of a single `VECTOR128` register.
pub(super) fn match_vec_half_bytes(slice: &[SymByte]) -> Option<(VirtualRegisterId, bool)> {
    if slice.len() != 8 {
        return None;
    }
    let SymByte::VecLaneByte { vreg, byte_index } = slice[0] else {
        return None;
    };
    let (base, is_high) = match byte_index {
        0 => (0usize, false),
        8 => (8usize, true),
        _ => return None,
    };
    for (offset, &b) in slice.iter().enumerate() {
        let SymByte::VecLaneByte {
            vreg: cand,
            byte_index,
        } = b
        else {
            return None;
        };
        if cand != vreg || byte_index as usize != base + offset {
            return None;
        }
    }
    Some((vreg, is_high))
}

/// AArch64 post-promotion NEON register-level fusion:
/// - `PackedMulI32x4Reg(a, b) + PackedAddU32x4Reg(c, prod)` -> `PackedMulAddI32x4Reg(a, b, c)` (`mla.4s`)
/// - `2x PackedRoundingShiftRightArithmeticI32x4Reg { count } + PackedPackI32x4PairToI16x8SaturatingReg`
///   -> `PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count }` (`sqrshrn.4h` + `sqrshrn2.8h`)
/// - `2x PackedShiftRightArithmeticI16x8Reg { count } + PackedNarrowPairI16x8ToU8x16SaturatingReg`
///   -> `PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count }` (`sqshrun.8b` + `sqshrun2.16b`)
/// - `PackedShiftRightArithmeticI16x8Reg { count } + PackedNarrowI16x8ToU8x8SaturatingReg`
///   -> `PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count }` (`sqshrun.8b`)
pub(super) fn fuse_neon_reg_ops(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    if environment.physical().model().architecture != target::Architecture::Aarch64 {
        return false;
    }
    let fma_key = packed_keys.fma_f32x4_reg;
    let fma_row = fma_key.and_then(|k| environment.constraint(k));
    let pack_key = packed_keys.pack_i32x4_pair_to_i16x8_reg;
    let pack_row = pack_key.and_then(|k| environment.constraint(k));
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg;
    let narrow_pair_row = narrow_pair_key.and_then(|k| environment.constraint(k));
    let narrow_u8x8_key = packed_keys.narrow_u8x8_reg;
    let narrow_u8x8_row = environment.constraint(narrow_u8x8_key);
    if fma_row.is_none()
        && pack_row.is_none()
        && narrow_pair_row.is_none()
        && narrow_u8x8_row.is_none()
    {
        return false;
    }

    let use_counts = collect_vreg_use_counts(function);
    let mut fused_transfers: Vec<(usize, usize, usize)> = Vec::new();

    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        let mut mul_defs: HashMap<
            VirtualRegisterId,
            (usize, VirtualRegisterId, VirtualRegisterId),
        > = HashMap::new();
        let mut srshr_defs: HashMap<VirtualRegisterId, (usize, u8, VirtualRegisterId)> =
            HashMap::new();
        let mut sshr16_defs: HashMap<VirtualRegisterId, (usize, u8, VirtualRegisterId)> =
            HashMap::new();

        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            match inst.kind {
                SelectedInstructionKind::PackedMulI32x4Reg if inst.operands.len() == 3 => {
                    let a = inst.operands[0].virtual_register;
                    let b = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if inst.provenance.edges.is_empty()
                        && !multi_def_vregs.contains(&dst)
                        && !multi_def_vregs.contains(&a)
                        && !multi_def_vregs.contains(&b)
                        && use_counts.get(&dst).copied() == Some(1)
                    {
                        mul_defs.insert(dst, (i_idx, a, b));
                    }
                }
                SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { count }
                    if (1..=16).contains(&count) && inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if inst.provenance.edges.is_empty()
                        && !multi_def_vregs.contains(&dst)
                        && !multi_def_vregs.contains(&src)
                        && use_counts.get(&dst).copied() == Some(1)
                    {
                        srshr_defs.insert(dst, (i_idx, count, src));
                    }
                }
                SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                    if (1..=8).contains(&count) && inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if inst.provenance.edges.is_empty()
                        && !multi_def_vregs.contains(&dst)
                        && !multi_def_vregs.contains(&src)
                        && use_counts.get(&dst).copied() == Some(1)
                    {
                        sshr16_defs.insert(dst, (i_idx, count, src));
                    }
                }
                SelectedInstructionKind::PackedAddU32x4Reg if inst.operands.len() == 3 => {
                    if let (Some(key), Some(row)) = (fma_key, fma_row) {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let matched = if let Some(&(mul_idx, a, b)) = mul_defs.get(&rhs) {
                            Some((mul_idx, a, b, lhs))
                        } else if let Some(&(mul_idx, a, b)) = mul_defs.get(&lhs) {
                            Some((mul_idx, a, b, rhs))
                        } else {
                            None
                        };
                        if let Some((mul_idx, a, b, c)) = matched {
                            inst.kind = SelectedInstructionKind::PackedMulAddI32x4Reg;
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[a, b, c, dst]);
                            inst.implicit_uses = row.implicit_uses.clone();
                            inst.implicit_defs = row.implicit_defs.clone();
                            inst.clobbers = row.clobbers.clone();
                            fused_transfers.push((b_idx, mul_idx, i_idx));
                        }
                    }
                }
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
                    if inst.operands.len() == 3 =>
                {
                    if let (Some(key), Some(row)) = (pack_key, pack_row) {
                        let left = inst.operands[0].virtual_register;
                        let right = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if left != right
                            && let (Some(&(l_idx, l_count, l_src)), Some(&(r_idx, r_count, r_src))) =
                                (srshr_defs.get(&left), srshr_defs.get(&right))
                            && l_count == r_count
                        {
                            inst.kind =
                                SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
                                    count: l_count,
                                };
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, dst]);
                            fused_transfers.push((b_idx, l_idx, i_idx));
                            fused_transfers.push((b_idx, r_idx, i_idx));
                        }
                    }
                }
                SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                    if inst.operands.len() == 3 =>
                {
                    if let (Some(key), Some(row)) = (narrow_pair_key, narrow_pair_row) {
                        let left = inst.operands[0].virtual_register;
                        let right = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if left != right
                            && let (Some(&(l_idx, l_count, l_src)), Some(&(r_idx, r_count, r_src))) =
                                (sshr16_defs.get(&left), sshr16_defs.get(&right))
                            && l_count == r_count
                        {
                            inst.kind =
                                SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                                    count: l_count,
                                };
                            inst.constraint = key;
                            inst.operands = make_operands(row, &[l_src, r_src, dst]);
                            fused_transfers.push((b_idx, l_idx, i_idx));
                            fused_transfers.push((b_idx, r_idx, i_idx));
                        }
                    }
                }
                SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
                    if inst.operands.len() == 2 =>
                {
                    if let Some(row) = narrow_u8x8_row {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(s_idx, count, raw_src)) = sshr16_defs.get(&src) {
                            inst.kind =
                                SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                                    count,
                                };
                            inst.constraint = narrow_u8x8_key;
                            inst.operands = make_operands(row, &[raw_src, dst]);
                            fused_transfers.push((b_idx, s_idx, i_idx));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let changed = !fused_transfers.is_empty();
    for (b_idx, prod_idx, cons_idx) in fused_transfers {
        let block = &mut function.blocks[b_idx];
        let prod_prov = std::mem::take(&mut block.instructions[prod_idx].provenance);
        merge_provenance_into(&mut block.instructions[cons_idx].provenance, prod_prov);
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
    let Some(expected_class) = constraint_row.operands.first().map(|op| op.class) else {
        return false;
    };
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    mem_inst_ids.sort_unstable();
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();
    let settlements: Vec<(SelectedBlockId, usize)> = function
        .boundary_settlements
        .iter()
        .map(|s| (s.block, s.instruction_index as usize))
        .collect();
    let mut any_fused = false;
    for block in &mut function.blocks {
        let has_op_continuation = terminator_successors(&block.terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let Some(last) = block.instructions.last() else {
            continue;
        };
        if !matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0) | IntegerValue::Signed(0),
                }
        ) || last.operands.len() != 1
            || last.operands[0].access != RegisterOperandAccess::Use
            || !last.provenance.obligations.is_empty()
            || !last.provenance.edges.is_empty()
            || (has_op_continuation && !last.provenance.work.is_empty())
            || mem_inst_ids.binary_search(&last.id).is_ok()
        {
            continue;
        }
        let last_index = block.instructions.len() - 1;
        if settlements
            .iter()
            .any(|&(blk, idx)| blk == block.id && idx >= last_index)
        {
            continue;
        }
        let src_reg = last.operands[0].virtual_register;
        if !is_expected_class
            .get(src_reg.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty() =>
            {
                SelectedInstructionKind::BranchIfZeroI64
            }
            _ => continue,
        };
        let cmp = block.instructions.pop().expect("checked last above");
        let term = selected_instructions::terminator_instruction_mut(&mut block.terminator);
        term.kind = new_kind;
        term.constraint = branch_if_zero_key;
        term.operands = cmp.operands;
        term.implicit_uses = constraint_row.implicit_uses.clone();
        term.implicit_defs = constraint_row.implicit_defs.clone();
        term.clobbers = constraint_row.clobbers.clone();
        merge_provenance_into(&mut term.provenance, cmp.provenance);
        any_fused = true;
    }
    any_fused
}
