// Known bit-width folding, redundant extension elimination, and in-place rotate fusion.

use super::*;

/// Eliminates redundant `SignExtendI{8,16,32}`, `ZeroExtendU{8,16,32}`,
/// low-bit `BitwiseAndI64{Immediate,Mask}`, and zero-shift `ExtractBitsU64`
pub(in crate::selected_rewrites::vector_promotion) fn eliminate_redundant_extensions(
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

pub(in crate::selected_rewrites::vector_promotion) fn fold_known_widths(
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

    fn signed_bits_of_i64(v: i64) -> u8 {
        if v == 0 {
            1
        } else if v > 0 {
            ((64 - v.leading_zeros()) as u8 + 1).min(64)
        } else {
            ((64 - (!v).leading_zeros()) as u8 + 1).min(64)
        }
    }

    fn derive_bits(
        inst: &SelectedInstruction,
        get_cb: impl Fn(VirtualRegisterId) -> Option<u8>,
        get_sb: impl Fn(VirtualRegisterId) -> Option<u8>,
    ) -> Option<(VirtualRegisterId, Option<u8>, Option<u8>)> {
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
    }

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
                    |v| global_cb.get(v.0 as usize).copied().flatten(),
                    |v| global_sb.get(v.0 as usize).copied().flatten(),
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
                |v| {
                    local_cb
                        .get(v.0)
                        .copied()
                        .or_else(|| global_cb.get(v.0 as usize).copied().flatten())
                },
                |v| {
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
pub(in crate::selected_rewrites::vector_promotion) fn fuse_rotate_right_in_place(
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
