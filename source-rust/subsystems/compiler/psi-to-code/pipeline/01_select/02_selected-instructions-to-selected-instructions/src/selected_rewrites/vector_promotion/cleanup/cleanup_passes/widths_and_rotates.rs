// Known bit-width folding, redundant extension elimination, and in-place rotate fusion.

use super::*;

/// Reusable per-worker scratch workspace for known-width propagation and
/// redundant extension/mask elision.
#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct WidthFoldScratch {
    non_global: StampSet,
    global_cb: ScratchArena<Option<u8>>,
    global_sb: ScratchArena<Option<u8>>,
    param_cb_max: ScratchArena<u8>,
    param_cb_all: ScratchArena<bool>,
    param_sb_max: ScratchArena<u8>,
    param_sb_all: ScratchArena<bool>,
    param_seen: ScratchArena<bool>,
    protected_foreign_ops: ScratchArena<semantic_vocabulary::OperationId>,
    protected_foreign_inst_ids: ScratchArena<SelectedInstructionId>,
    local_cb: StampMap<u8>,
    local_sb: StampMap<u8>,
}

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
    let mut scratch = WidthFoldScratch::default();
    fold_width_blocks_with_scratch(
        function,
        environment,
        keys,
        is_multi_def,
        proved_value_ranges,
        fold_rotates,
        None,
        &mut scratch,
    )
}

pub(in crate::selected_rewrites::vector_promotion) fn fold_known_widths_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    proved_value_ranges: Option<crate::aegraph::EntryRanges<'_>>,
    fold_rotates: bool,
    scratch: &mut WidthFoldScratch,
) -> bool {
    fold_width_blocks_with_scratch(
        function,
        environment,
        keys,
        is_multi_def,
        proved_value_ranges,
        fold_rotates,
        None,
        scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::selected_rewrites::vector_promotion) fn fold_width_blocks_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    proved_value_ranges: Option<crate::aegraph::EntryRanges<'_>>,
    fold_rotates: bool,
    positions: Option<&[usize]>,
    scratch: &mut WidthFoldScratch,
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
            .any(|operand| operand.tied_to.is_some() || operand.fixed_view.is_some())
    {
        return false;
    }

    // Fast pre-scan: skip all tables and fixpoint rounds when no instruction
    // is a candidate for redundant extension, mask, or rotate folding.
    let has_fold_candidate = positions.is_some()
        || function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::SignExtendI8
                        | SelectedInstructionKind::SignExtendI16
                        | SelectedInstructionKind::SignExtendI32
                        | SelectedInstructionKind::ZeroExtendU8
                        | SelectedInstructionKind::ZeroExtendU16
                        | SelectedInstructionKind::ZeroExtendU32
                        | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                        | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                        | SelectedInstructionKind::ExtractBitsU64 { shift: 0, .. }
                ) || (fold_rotates && inst.kind == SelectedInstructionKind::BitwiseOrI64)
            })
        });
    if !has_fold_candidate {
        return false;
    }

    let non_global = &mut scratch.non_global;
    non_global.clear();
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
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    non_global.insert(register.0);
                }
            });
        }
    }
    let is_non_global =
        |register: VirtualRegisterId| is_multi_def(register) || non_global.contains(register.0);

    fn signed_bits_of_i64(value: i64) -> u8 {
        if value == 0 {
            1
        } else if value > 0 {
            ((64 - value.leading_zeros()) as u8 + 1).min(64)
        } else {
            ((64 - (!value).leading_zeros()) as u8 + 1).min(64)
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
                let destination = inst.operands[0].virtual_register;
                let value = integer_value_to_u64(value.into_integer_value())?;
                let cb = (64 - value.leading_zeros()) as u8;
                let sb = signed_bits_of_i64(value as i64);
                Some((destination, Some(cb), Some(sb)))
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
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                Some((destination, get_cb(source), get_sb(source)))
            }
            SelectedInstructionKind::SelectI64 { .. } if inst.operands.len() == 3 => {
                let true_vreg = inst.operands[0].virtual_register;
                let false_vreg = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                let cb = match (get_cb(true_vreg), get_cb(false_vreg)) {
                    (Some(left_bits), Some(right_bits)) => Some(left_bits.max(right_bits)),
                    _ => None,
                };
                let sb = match (get_sb(true_vreg), get_sb(false_vreg)) {
                    (Some(left_bits), Some(right_bits)) => Some(left_bits.max(right_bits)),
                    _ => None,
                };
                (cb.is_some() || sb.is_some()).then_some((destination, cb, sb))
            }
            SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load8Frame { .. } => {
                let destination = inst.operands.last()?.virtual_register;
                Some((destination, Some(8), Some(9)))
            }
            SelectedInstructionKind::Load8Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(8), Some(9)))
            }
            SelectedInstructionKind::PackedMovemaskU64x2Reg if inst.operands.len() == 2 => {
                Some((inst.operands[1].virtual_register, Some(2), Some(3)))
            }
            SelectedInstructionKind::PackedMovemaskU32x4Reg if inst.operands.len() == 2 => {
                Some((inst.operands[1].virtual_register, Some(4), Some(5)))
            }
            SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::PackedMovemaskU8x16Reg
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load16Frame { .. } => {
                let destination = inst.operands.last()?.virtual_register;
                Some((destination, Some(16), Some(17)))
            }
            SelectedInstructionKind::Load16Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(16), Some(17)))
            }
            SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::PackedMovemaskU8x32Reg
            | SelectedInstructionKind::RotateRightI32Immediate { .. }
            | SelectedInstructionKind::SwapBytesU32
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Load32Frame { .. } => {
                let destination = inst.operands.last()?.virtual_register;
                Some((destination, Some(32), Some(33)))
            }
            SelectedInstructionKind::ExtendIntegerWord(extension) if inst.operands.len() == 2 => {
                let destination = inst.operands[1].virtual_register;
                let bits = extension.bits();
                if extension.is_signed() {
                    Some((destination, None, Some(bits)))
                } else {
                    Some((destination, Some(bits), Some((bits + 1).min(64))))
                }
            }
            SelectedInstructionKind::Load32Indexed if inst.operands.len() == 3 => {
                Some((inst.operands[2].virtual_register, Some(32), Some(33)))
            }
            SelectedInstructionKind::LoadIndexed {
                byte_size, signed, ..
            } if inst.operands.len() == 3 && matches!(byte_size, 1 | 2 | 4) => {
                let destination = inst.operands[2].virtual_register;
                let bits = byte_size * 8;
                if signed {
                    Some((destination, None, Some(bits)))
                } else {
                    Some((destination, Some(bits), Some(bits + 1)))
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
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let mask_cb = (64 - mask.leading_zeros()) as u8;
                let cb = get_cb(source).map_or(mask_cb, |source_bits| source_bits.min(mask_cb));
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width }
                if inst.operands.len() == 2 && width <= 64 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let cb = get_cb(source).map_or(width, |source_bits| source_bits.min(width));
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                let cb = match (get_cb(lhs), get_cb(rhs)) {
                    (Some(left_bits), Some(right_bits)) => Some(left_bits.min(right_bits)),
                    (Some(known_bits), None) | (None, Some(known_bits)) => Some(known_bits),
                    (None, None) => None,
                }?;
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseOrI64 | SelectedInstructionKind::BitwiseXorI64
                if inst.operands.len() == 3 =>
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let destination = inst.operands[2].virtual_register;
                let cb = get_cb(lhs)?.max(get_cb(rhs)?);
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::BitwiseOrI64Immediate { mask }
            | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                if inst.operands.len() == 2 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let src_cb = get_cb(source)?;
                let m_cb = (64 - mask.leading_zeros()) as u8;
                let cb = src_cb.max(m_cb);
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::ExtractBitsU64 { shift, width }
                if inst.operands.len() == 2
                    && width >= 1
                    && u16::from(shift) + u16::from(width) <= 64 =>
            {
                let destination = inst.operands[1].virtual_register;
                Some((destination, Some(width), Some((width + 1).min(64))))
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let src_cb = get_cb(source)?;
                let cb = src_cb.checked_add(shift).filter(|&bits| bits <= 64)?;
                let sb = (cb < 64).then_some(cb + 1);
                Some((destination, Some(cb), sb))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let cb = get_cb(source).unwrap_or(64).saturating_sub(shift);
                Some((destination, Some(cb), Some((cb + 1).min(64))))
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift }
                if inst.operands.len() == 2 && shift <= 63 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                if let Some(cb) = get_cb(source)
                    && cb <= 63
                {
                    let new_cb = cb.saturating_sub(shift);
                    Some((destination, Some(new_cb), Some((new_cb + 1).min(64))))
                } else {
                    let sb = get_sb(source)?.saturating_sub(shift).max(1);
                    Some((destination, None, Some(sb)))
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
                let result_width = |left_bits: u8, right_bits: u8| {
                    left_bits
                        .max(right_bits)
                        .checked_add(1)
                        .filter(|&sum_bits| sum_bits < 64)
                };
                let sb = get_sb(lhs)
                    .zip(get_sb(rhs))
                    .and_then(|(left_bits, right_bits)| result_width(left_bits, right_bits));
                let cb = if matches!(
                    inst.kind,
                    SelectedInstructionKind::WrappingAddI64
                        | SelectedInstructionKind::ExactAddI64 { .. }
                ) {
                    get_cb(lhs)
                        .zip(get_cb(rhs))
                        .and_then(|(left_bits, right_bits)| result_width(left_bits, right_bits))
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
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let new_cb = if offset >= 0 {
                    get_cb(source).and_then(|cb| {
                        let off_cb = (64 - (offset as u64).leading_zeros()) as u8;
                        let sum_cb = cb.max(off_cb).saturating_add(1);
                        (sum_cb <= 64).then_some(sum_cb)
                    })
                } else {
                    None
                };
                let new_sb = get_sb(source).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(i64::from(offset));
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((destination, new_cb, new_sb))
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if inst.operands.len() == 2 => {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let new_cb = get_cb(source).and_then(|cb| {
                    let off_cb = (64 - u64::from(byte_offset).leading_zeros()) as u8;
                    let sum_cb = cb.max(off_cb).saturating_add(1);
                    (sum_cb <= 64).then_some(sum_cb)
                });
                let new_sb = get_sb(source).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(i64::from(byte_offset));
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((destination, new_cb, new_sb))
            }
            SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                if inst.operands.len() == 2 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let imm = i64::try_from(match immediate.into_integer_value() {
                    IntegerValue::Unsigned(unsigned_value) => {
                        i128::try_from(unsigned_value).ok()?
                    }
                    IntegerValue::Signed(signed_value) => signed_value,
                })
                .ok()?;
                let new_cb = if imm >= 0 {
                    get_cb(source).and_then(|cb| {
                        let off_cb = (64 - (imm as u64).leading_zeros()) as u8;
                        let sum_cb = cb.max(off_cb).saturating_add(1);
                        (sum_cb <= 64).then_some(sum_cb)
                    })
                } else {
                    None
                };
                let new_sb = get_sb(source).and_then(|sb| {
                    let off_sb = signed_bits_of_i64(imm);
                    let sum_sb = sb.max(off_sb).saturating_add(1);
                    (sum_sb <= 63).then_some(sum_sb)
                });
                (new_cb.is_some() || new_sb.is_some()).then_some((destination, new_cb, new_sb))
            }
            SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                if inst.operands.len() == 2 =>
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let sb = get_sb(source)?;
                let imm = i64::try_from(match immediate.into_integer_value() {
                    IntegerValue::Unsigned(unsigned_value) => {
                        i128::try_from(unsigned_value).ok()?
                    }
                    IntegerValue::Signed(signed_value) => signed_value,
                })
                .ok()?
                .checked_neg()?;
                let off_sb = signed_bits_of_i64(imm);
                let new_sb = sb.max(off_sb).saturating_add(1);
                (new_sb <= 63).then_some((destination, None, Some(new_sb)))
            }
            _ => None,
        }
    }

    // Only unconditional proofs may feed the cross-block fixed point.
    let selected_ranges = proved_value_ranges.and_then(crate::aegraph::EntryRanges::selected);
    let vreg_cap = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let global_cb = scratch.global_cb.retained();
    global_cb.clear();
    global_cb.resize(vreg_cap, None);
    let global_sb = scratch.global_sb.retained();
    global_sb.clear();
    global_sb.resize(vreg_cap, None);
    let set_min = |table: &mut Vec<Option<u8>>, id: VirtualRegisterId, bits: u8| -> bool {
        let register_index = id.0 as usize;
        if register_index >= table.len() {
            table.resize(register_index + 1, None);
        }
        if bits < table[register_index].unwrap_or(u8::MAX) {
            table[register_index] = Some(bits);
            true
        } else {
            false
        }
    };
    if let Some(ranges) = proved_value_ranges {
        let mut record = |id, range: operation_evidence::value_ranges::ValueRange| {
            if let Some(bits) = range.unsigned_bit_width() {
                set_min(global_cb, id, bits);
            }
            if let Some(bits) = range.signed_bit_width() {
                set_min(global_sb, id, bits);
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
        // Selection projects proofs onto canonical carrier values, excluding
        // unnormalized ABI inputs and copies of those inputs.
        if let Some(selected) = selected_ranges {
            for &(register, range) in selected.register_ranges.iter() {
                if (register.0 as usize) < vreg_cap && !is_multi_def(register) {
                    record(register, range);
                }
            }
        }
    }

    for register in &function.virtual_registers {
        if register.origin.is_entry_defined()
            // The declared type of a fixed ABI input says nothing about
            // the upper bits before the entry conversion.
            && register.entry_fixed_view.is_none()
            && !is_multi_def(register.id)
            && let ScalarType::Integer(int) = register.scalar_type
            && int.sign() == IntegerSign::Unsigned
            && let Some(bits) = int.bits()
            && bits <= 32
        {
            let width_bits = bits as u8;
            set_min(global_cb, register.id, width_bits);
            set_min(global_sb, register.id, (width_bits + 1).min(64));
        }
    }
    let has_block_params = function.virtual_registers.iter().any(|register| {
        matches!(
            register.origin,
            VirtualRegisterOrigin::BlockParameter { .. }
        )
    });
    let param_len = if has_block_params { vreg_cap } else { 0 };
    let param_cb_max = scratch.param_cb_max.filled(param_len, 0);
    let param_cb_all = scratch.param_cb_all.filled(param_len, true);
    let param_sb_max = scratch.param_sb_max.filled(param_len, 0);
    let param_sb_all = scratch.param_sb_all.filled(param_len, true);
    let param_seen = scratch.param_seen.filled(param_len, false);
    let mut has_foreign_call = !function.normalized_foreign_calls.is_empty();
    for round in 0..4 {
        let mut added = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                if round == 0
                    && !has_foreign_call
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::NormalizedForeignCall { .. }
                    )
                {
                    has_foreign_call = true;
                }
                if let Some((destination, cb, sb)) = derive_bits(
                    inst,
                    |register| global_cb.get(register.0 as usize).copied().flatten(),
                    |register| global_sb.get(register.0 as usize).copied().flatten(),
                ) && !is_non_global(destination)
                {
                    if let Some(bits) = cb {
                        added |= set_min(global_cb, destination, bits);
                    }
                    if let Some(bits) = sb {
                        added |= set_min(global_sb, destination, bits);
                    }
                }
            }
        }
        if has_block_params {
            if round > 0 {
                param_cb_max.fill(0);
                param_cb_all.fill(true);
                param_sb_max.fill(0);
                param_sb_all.fill(true);
                param_seen.fill(false);
            }
            for block in &function.blocks {
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, register| {
                        if matches!(role, EdgeRegister::CaseParameter) {
                            let register_index = register.0 as usize;
                            if register_index < vreg_cap {
                                param_cb_all[register_index] = false;
                                param_sb_all[register_index] = false;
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
                            Some(bits) => param_cb_max[dst_idx] = param_cb_max[dst_idx].max(bits),
                            None => param_cb_all[dst_idx] = false,
                        }
                        match global_sb.get(argument.0 as usize).copied().flatten() {
                            Some(bits) => param_sb_max[dst_idx] = param_sb_max[dst_idx].max(bits),
                            None => param_sb_all[dst_idx] = false,
                        }
                    }
                }
            }
            for reg in &function.virtual_registers {
                let register_index = reg.id.0 as usize;
                if register_index < vreg_cap
                    && matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                    && !is_multi_def(reg.id)
                    && param_seen[register_index]
                {
                    if param_cb_all[register_index] && param_cb_max[register_index] <= 64 {
                        added |= set_min(global_cb, reg.id, param_cb_max[register_index]);
                    }
                    if param_sb_all[register_index] && param_sb_max[register_index] <= 64 {
                        added |= set_min(global_sb, reg.id, param_sb_max[register_index]);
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
    let protected_foreign_ops = scratch.protected_foreign_ops.reset();
    if has_foreign_call {
        collect_protected_foreign_ops_into(function, protected_foreign_ops);
    }
    let protected_foreign_inst_ids = scratch.protected_foreign_inst_ids.reset();
    if !function.normalized_foreign_calls.is_empty() {
        collect_foreign_transport_into(function, protected_foreign_inst_ids);
    }

    let mut changed = false;
    let local_cb = &mut scratch.local_cb;
    let local_sb = &mut scratch.local_sb;
    for index in super::super::block_positions(positions, function.blocks.len()) {
        let block = &mut function.blocks[index];
        local_cb.clear();
        local_sb.clear();
        // Narrow only the incoming value in this block. The local maps are
        // killed by definitions and cleared before visiting a sibling.
        if let Some(selected) = selected_ranges {
            for &(register, refinement) in selected.block_refinements(block.id) {
                let index = register.0 as usize;
                if index >= vreg_cap || is_multi_def(register) {
                    continue;
                }
                let range = selected
                    .register_range(register)
                    .map_or(refinement, |base| {
                        base.intersect(refinement).unwrap_or(base)
                    });
                if let Some(bits) = range.unsigned_bit_width()
                    && bits < global_cb[index].unwrap_or(u8::MAX)
                {
                    local_cb.insert(register.0, bits);
                }
                if let Some(bits) = range.signed_bit_width()
                    && bits < global_sb[index].unwrap_or(u8::MAX)
                {
                    local_sb.insert(register.0, bits);
                }
            }
        }
        for position in 0..block.instructions.len() {
            let inst = &block.instructions[position];
            let is_protected_foreign = has_protected_foreign_op(inst, protected_foreign_ops)
                || (!protected_foreign_inst_ids.is_empty()
                    && protected_foreign_inst_ids.binary_search(&inst.id).is_ok());
            // Replace only the combiner. Ordinary dead-code elimination retains
            // shared shifts and transfers provenance from unused intermediates.
            if let Some(row) = rotate_row
                && !is_protected_foreign
                && position >= 3
                && inst.kind == SelectedInstructionKind::BitwiseOrI64
                && let Some((source, shift)) = word_rotate(
                    &block.instructions[position - 3..=position],
                    global_cb,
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
                    .all(|operand| operand.fixed_view.is_none() && operand.tied_to.is_none())
                && inst.operands[0].class == copy_in_class
                && inst.operands[1].class == copy_out_class
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty();

            if can_rewrite_to_copy {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let src_cb = local_cb
                    .get(source.0)
                    .copied()
                    .or_else(|| global_cb.get(source.0 as usize).copied().flatten());
                let src_sb = local_sb
                    .get(source.0)
                    .copied()
                    .or_else(|| global_sb.get(source.0 as usize).copied().flatten());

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
                    inst.operands = make_operands(copy_row, &[source, destination]).into();
                    inst.implicit_uses = (copy_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (copy_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (copy_row.clobbers.as_slice()).into();
                    if let Some(cb) = src_cb {
                        local_cb.insert(destination.0, cb);
                    } else {
                        local_cb.remove(destination.0);
                    }
                    if let Some(sb) = src_sb {
                        local_sb.insert(destination.0, sb);
                    } else {
                        local_sb.remove(destination.0);
                    }
                    changed = true;
                    continue;
                }
            }

            let derived = derive_bits(
                inst,
                |register| {
                    local_cb
                        .get(register.0)
                        .copied()
                        .or_else(|| global_cb.get(register.0 as usize).copied().flatten())
                },
                |register| {
                    local_sb
                        .get(register.0)
                        .copied()
                        .or_else(|| global_sb.get(register.0 as usize).copied().flatten())
                },
            );
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    local_cb.remove(operand.virtual_register.0);
                    local_sb.remove(operand.virtual_register.0);
                }
            }
            if let Some((destination, cb, sb)) = derived {
                let is_single_def = !is_non_global(destination);
                if let Some(bits) = cb {
                    let tight = if is_single_def {
                        global_cb
                            .get(destination.0 as usize)
                            .copied()
                            .flatten()
                            .map_or(bits, |global_bits| bits.min(global_bits))
                    } else {
                        bits
                    };
                    local_cb.insert(destination.0, tight);
                }
                if let Some(bits) = sb {
                    let tight = if is_single_def {
                        global_sb
                            .get(destination.0 as usize)
                            .copied()
                            .flatten()
                            .map_or(bits, |global_bits| bits.min(global_bits))
                    } else {
                        bits
                    };
                    local_sb.insert(destination.0, tight);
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
    // Fixed ABI inputs need their explicit conversion before full-register uses.
    for virtual_register in &function.virtual_registers {
        let register_index = virtual_register.id.0 as usize;
        if register_index >= vreg_count {
            continue;
        }
        if virtual_register.origin.is_entry_defined()
            && virtual_register.entry_fixed_view.is_none()
            && !is_multi_def(virtual_register.id)
            && matches!(
                virtual_register.scalar_type,
                ScalarType::Integer(it)
                    if it.sign() == IntegerSign::Unsigned
                        && it.bits().is_some_and(|bits| bits <= 32)
            )
        {
            clean[register_index] = true;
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
                let (destination_opt, is_clean) = match inst.kind {
                    SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::RotateRightI32Immediate { .. }
                    | SelectedInstructionKind::SwapBytesU32
                    | SelectedInstructionKind::CountOnesU32
                    | SelectedInstructionKind::Sse42CountOnesU32
                    | SelectedInstructionKind::TrailingZerosU32
                    | SelectedInstructionKind::Bmi1TrailingZerosU32
                    | SelectedInstructionKind::LeadingZerosU32
                    | SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
                    | SelectedInstructionKind::MaterializeBooleanU64LessThan
                    | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                    | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                    | SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                        if inst.operands.last().is_some_and(|operand| {
                            operand.access == RegisterOperandAccess::Def
                        }) =>
                    {
                        (
                            inst.operands.last().map(|operand| operand.virtual_register),
                            true,
                        )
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
                    SelectedInstructionKind::BitwiseOrI64Immediate { mask }
                    | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                        if mask <= 0xffff_ffff
                            && inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            source_index < vreg_count && clean[source_index],
                        )
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            shift >= 32 || (source_index < vreg_count && clean[source_index]),
                        )
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        let fits = match value.into_integer_value() {
                            IntegerValue::Unsigned(unsigned_value) => {
                                unsigned_value <= u128::from(u32::MAX)
                            }
                            IntegerValue::Signed(signed_value) => {
                                signed_value >= 0 && signed_value <= i128::from(u32::MAX)
                            }
                        };
                        (Some(inst.operands[0].virtual_register), fits)
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            source_index < vreg_count && clean[source_index],
                        )
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::SelectI64 { .. }
                        if inst.operands.len() == 3
                            && inst.operands[2].access == RegisterOperandAccess::Def =>
                    {
                        let left_register = inst.operands[0].virtual_register.0 as usize;
                        let right_register = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            left_register < vreg_count
                                && right_register < vreg_count
                                && clean[left_register]
                                && clean[right_register],
                        )
                    }
                    SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3
                            && inst.operands[2].access == RegisterOperandAccess::Def =>
                    {
                        let left_register = inst.operands[0].virtual_register.0 as usize;
                        let right_register = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            (left_register < vreg_count && clean[left_register])
                                || (right_register < vreg_count && clean[right_register]),
                        )
                    }
                    _ => (None, false),
                };
                if is_clean
                    && let Some(destination) = destination_opt
                    && !is_multi_def(destination)
                    && let destination_index = destination.0 as usize
                    && destination_index < vreg_count
                    && !clean[destination_index]
                {
                    clean[destination_index] = true;
                    changed = true;
                }
            }
        }
        // Propagate through block parameters only when ALL incoming edge values are clean.
        let mut parameter_all_clean = vec![true; vreg_count];
        let mut parameter_seen = vec![false; vreg_count];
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
                    let source_clean =
                        (argument.0 as usize) < vreg_count && clean[argument.0 as usize];
                    parameter_seen[dst_idx] = true;
                    if !source_clean {
                        parameter_all_clean[dst_idx] = false;
                    }
                }
            }
        }
        for virtual_register in &function.virtual_registers {
            let register_index = virtual_register.id.0 as usize;
            if register_index < vreg_count
                && matches!(
                    virtual_register.origin,
                    VirtualRegisterOrigin::BlockParameter { .. }
                )
                && parameter_seen[register_index]
                && parameter_all_clean[register_index]
                && !clean[register_index]
            {
                clean[register_index] = true;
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
        || ror_row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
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
    let mut u32_clean = compute_proved_u32_clean(function, &is_multi_def);
    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut mem_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_insts.insert(access.instruction.0);
    }
    let mut shl_defs: StampMap<(usize, VirtualRegisterId, u8, bool)> = StampMap::new();
    let mut shr_defs: StampMap<(usize, VirtualRegisterId, u8)> = StampMap::new();
    let mut in_block_def: StampMap<usize> = StampMap::new();
    let mut xor_node_of: StampMap<usize> = StampMap::new();
    let mut low32_graph: Option<Low32UseGraph> = None;
    let mut vreg_use_counts: Option<Vec<u32>> = None;
    let mut rehome_origins: Vec<(SelectedInstructionId, u16, u16)> = Vec::new();
    let mut any_changed = false;
    let block_count = function.blocks.len();

    for block_index in 0..block_count {
        if (has_settlements && settled_blocks.contains(function.blocks[block_index].id.0))
            || !block_has_candidate(&function.blocks[block_index])
        {
            continue;
        }
        shl_defs.clear();
        shr_defs.clear();
        let mut block_changed = false;
        let instruction_count = function.blocks[block_index].instructions.len();
        for instruction_index in 0..instruction_count {
            let (kind, id, op_len, has_bad_flags, src0, src1, dst_opt) = {
                let inst = &function.blocks[block_index].instructions[instruction_index];
                let bad = !inst.implicit_uses.is_empty()
                    || mem_insts.contains(inst.id.0)
                    || inst.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || operand.class != expected_class
                            || (operand.access != RegisterOperandAccess::Def
                                && operand.early_clobber)
                    });
                (
                    inst.kind,
                    inst.id,
                    inst.operands.len(),
                    bad,
                    inst.operands
                        .first()
                        .map(|operand| operand.virtual_register),
                    inst.operands.get(1).map(|operand| operand.virtual_register),
                    inst.operands.last().map(|operand| operand.virtual_register),
                )
            };
            let mut matched: Option<(VirtualRegisterId, SelectedInstructionKind)> = None;
            if !has_bad_flags
                && op_len == 3
                && matches!(
                    kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                )
                && let (Some(first_src), Some(second_src), Some(destination)) =
                    (src0, src1, dst_opt)
                && function.blocks[block_index].instructions[instruction_index]
                    .provenance
                    .edges_slice()
                    .is_empty()
                && !function.blocks[block_index].instructions[instruction_index]
                    .provenance
                    .has_any_obligations()
                && !function.blocks[block_index].instructions[instruction_index].operands[2]
                    .early_clobber
                && function.blocks[block_index].instructions[instruction_index].operands[0].access
                    == RegisterOperandAccess::Use
                && function.blocks[block_index].instructions[instruction_index].operands[1].access
                    == RegisterOperandAccess::Use
                && function.blocks[block_index].instructions[instruction_index].operands[2].access
                    == RegisterOperandAccess::Def
            {
                let pair = match (shl_defs.get(first_src.0), shr_defs.get(second_src.0)) {
                    (Some(&shl), Some(&shr)) => Some((shl, shr)),
                    _ => match (shl_defs.get(second_src.0), shr_defs.get(first_src.0)) {
                        (Some(&shl), Some(&shr)) => Some((shl, shr)),
                        _ => None,
                    },
                };
                if let Some((
                    (shl_idx, shl_src, left_shift, is_masked32),
                    (shr_idx, shr_src, right_shift),
                )) = pair
                    && shl_src == shr_src
                    && !is_multi_def(shl_src)
                {
                    let sum = u16::from(left_shift) + u16::from(right_shift);
                    let source_ok_clean = (sum == 64 && (1..=63).contains(&right_shift))
                        || (sum == 32
                            && (1..=31).contains(&right_shift)
                            && (shl_src.0 as usize) < u32_clean.len()
                            && u32_clean[shl_src.0 as usize]
                            && (is_masked32
                                || low32_graph
                                    .get_or_insert_with(|| {
                                        Low32UseGraph::build(function, &mem_insts)
                                    })
                                    .only_low32_bits_used(function, destination, &is_multi_def)));
                    let block = &function.blocks[block_index];
                    let row_defs_ok = ror_row_safe_at(
                        block,
                        instruction_index,
                        ror_row,
                        flag_units,
                        &flags_live_on_entry,
                    );
                    if source_ok_clean && row_defs_ok {
                        // Ensure `shl_src` is not redefined between the earlier shift and here.
                        let start = shl_idx.min(shr_idx) + 1;
                        let redefined = (start..instruction_index).any(|prior_index| {
                            block.instructions[prior_index]
                                .operands
                                .iter()
                                .any(|operand| {
                                    operand.access.writes() && operand.virtual_register == shl_src
                                })
                        });
                        if !redefined {
                            let new_kind = if sum == 64 {
                                SelectedInstructionKind::RotateRightI64Immediate {
                                    shift: right_shift,
                                }
                            } else {
                                SelectedInstructionKind::RotateRightI32Immediate {
                                    shift: right_shift,
                                }
                            };
                            matched = Some((shl_src, new_kind));
                        }
                    }
                }
            }

            if let Some((ror_src, new_kind)) = matched {
                let destination = dst_opt.expect("combiner has 3 operands");
                let inst = &mut function.blocks[block_index].instructions[instruction_index];
                inst.kind = new_kind;
                inst.constraint = keys.extend_integer_word;
                inst.operands = make_operands(ror_row, &[ror_src, destination]).into();
                inst.implicit_uses = (ror_row.implicit_uses.as_slice()).into();
                inst.implicit_defs = (ror_row.implicit_defs.as_slice()).into();
                inst.clobbers = (ror_row.clobbers.as_slice()).into();
                rehome_origins.push((id, 2, 1));
                if matches!(
                    new_kind,
                    SelectedInstructionKind::RotateRightI32Immediate { .. }
                ) && !is_multi_def(destination)
                    && (destination.0 as usize) < u32_clean.len()
                {
                    u32_clean[destination.0 as usize] = true;
                }
                any_changed = true;
                block_changed = true;
            }

            // Record shift definitions (and propagate `shl_defs` through `ZeroExtendU32` /
            // 32-bit masks so `(word << (32 - r)) & 0xffff_ffff | (word >> r)` fuses!).
            let instruction_ref = &function.blocks[block_index].instructions[instruction_index];
            if !has_bad_flags && op_len == 2 {
                let op0 = instruction_ref.operands[0].virtual_register;
                let op1 = instruction_ref.operands[1].virtual_register;
                if instruction_ref.operands[0].access == RegisterOperandAccess::Use
                    && instruction_ref.operands[1].access == RegisterOperandAccess::Def
                    && !is_multi_def(op1)
                {
                    match instruction_ref.kind {
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                            if (1..=63).contains(&shift) && !is_multi_def(op0) =>
                        {
                            shl_defs.insert(op1.0, (instruction_index, op0, shift, false));
                        }
                        SelectedInstructionKind::ShiftRightU64Immediate { shift }
                            if (1..=63).contains(&shift) && !is_multi_def(op0) =>
                        {
                            shr_defs.insert(op1.0, (instruction_index, op0, shift));
                        }
                        _ if is_u32_mask_kind(instruction_ref.kind) => {
                            if let Some(&(s_idx, s_src, left_shift, _)) = shl_defs.get(op0.0)
                                && left_shift < 32
                            {
                                shl_defs.insert(op1.0, (s_idx, s_src, left_shift, true));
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
                        SelectedInstructionKind::MaterializeI64 { .. }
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
                        | selected_instructions::selected_instruction_family!(division)
                        | selected_instructions::selected_instruction_family!(integer_arithmetic) =>
                            {}
                    }
                }
            }
        }

        if block_changed {
            low32_graph = None;
            vreg_use_counts = None;
        }

        // Second pass inside this block: fuse complementary shift pairs across
        // single-use associative `BitwiseXorI64` trees (e.g. SHA-256 Sigma0/Sigma1
        // `(e >> 6) ^ (e >> 11) ^ (e >> 25) ^ (e << 26) ^ (e << 21) ^ (e << 7)`).
        let tree_changed = fuse_xor_tree_rotates_in_block(
            function,
            block_index,
            expected_class,
            ror_row,
            keys,
            flag_units,
            &flags_live_on_entry,
            &mem_insts,
            &is_multi_def,
            &mut u32_clean,
            &mut shl_defs,
            &mut shr_defs,
            &mut in_block_def,
            &mut xor_node_of,
            &mut low32_graph,
            &mut vreg_use_counts,
            &mut rehome_origins,
        );
        if tree_changed {
            any_changed = true;
            low32_graph = None;
            vreg_use_counts = None;
        }
    }

    if !rehome_origins.is_empty() {
        rehome_origins.sort_unstable_by_key(|&(inst_id, _, _)| inst_id.0);
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        for vreg in &mut contracts.virtual_registers {
            if let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut vreg.origin
                && let Ok(found) = rehome_origins
                    .binary_search_by_key(&instruction.0, |&(inst_id, _, _)| inst_id.0)
            {
                let (_, from_operand, to_operand) = rehome_origins[found];
                if *operand == from_operand {
                    *operand = to_operand;
                }
            }
        }
    }
    any_changed
}

fn ror_row_safe_at(
    block: &SelectedBlock,
    inst_index: usize,
    ror_row: &register_model::RegisterInstructionConstraint,
    flag_units: &[register_model::RegisterUnitId],
    flags_live_on_entry: &[bool],
) -> bool {
    let unit_safe_to_write = |unit: &register_model::RegisterUnitId| -> bool {
        if block.instructions[inst_index].implicit_defs.contains(unit)
            || block.instructions[inst_index].clobbers.contains(unit)
        {
            return true;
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
        killed
            || (flag_units.contains(unit)
                && super::strength_reduce::flags_dead_into_successors(
                    &block.terminator,
                    flags_live_on_entry,
                ))
    };
    ror_row
        .implicit_defs
        .iter()
        .chain(ror_row.clobbers.iter())
        .all(unit_safe_to_write)
        && block.instructions[inst_index]
            .implicit_defs
            .iter()
            .all(|unit| ror_row.implicit_defs.contains(unit) || unit_safe_to_write(unit))
}

fn count_vreg_uses(function: &SelectedFunction) -> Vec<u32> {
    let vreg_cap = function
        .virtual_registers
        .iter()
        .map(|reg| reg.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut uses = vec![0u32; vreg_cap];
    for vr in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
            if let Some(count) = uses.get_mut(vr.id.0 as usize) {
                *count = count.saturating_add(1);
            }
            if let Some(count) = uses.get_mut(register.0 as usize) {
                *count = count.saturating_add(1);
            }
        }
    }
    for slot in &function.local_storage_slots {
        if let selected_instructions::LocalStorageSlotId::Spill { register } = slot.id
            && let Some(count) = uses.get_mut(register.0 as usize)
        {
            *count = count.saturating_add(1);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if op.access.reads()
                    && let Some(count) = uses.get_mut(op.virtual_register.0 as usize)
                {
                    *count = count.saturating_add(1);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if op.access.reads()
                && let Some(count) = uses.get_mut(op.virtual_register.0 as usize)
            {
                *count = count.saturating_add(1);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            selected_instructions::compaction::successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    selected_instructions::compaction::EdgeRegister::Argument
                        | selected_instructions::compaction::EdgeRegister::Case
                        | selected_instructions::compaction::EdgeRegister::Structural
                ) && let Some(count) = uses.get_mut(reg.0 as usize)
                {
                    *count = count.saturating_add(1);
                }
            });
        }
    }
    uses
}

fn is_clean_xor_node(
    inst: &SelectedInstruction,
    expected_class: register_model::RegisterClassId,
    mem_insts: &StampSet,
) -> bool {
    inst.kind == SelectedInstructionKind::BitwiseXorI64
        && inst.operands.len() == 3
        && inst.implicit_uses.is_empty()
        && !mem_insts.contains(inst.id.0)
        && inst.provenance.edges_slice().is_empty()
        && !inst.provenance.has_any_obligations()
        && inst.operands[0].access == RegisterOperandAccess::Use
        && inst.operands[1].access == RegisterOperandAccess::Use
        && inst.operands[2].access == RegisterOperandAccess::Def
        && !inst.operands[2].early_clobber
        && inst.operands.iter().all(|operand| {
            operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && operand.class == expected_class
                && (operand.access == RegisterOperandAccess::Def || !operand.early_clobber)
        })
}

#[allow(clippy::too_many_arguments)]
fn fuse_xor_tree_rotates_in_block(
    function: &mut SelectedFunction,
    block_index: usize,
    expected_class: register_model::RegisterClassId,
    ror_row: &register_model::RegisterInstructionConstraint,
    keys: &SelectedConstraintKeys,
    flag_units: &[register_model::RegisterUnitId],
    flags_live_on_entry: &[bool],
    mem_insts: &StampSet,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    u32_clean: &mut [bool],
    shl_defs: &mut StampMap<(usize, VirtualRegisterId, u8, bool)>,
    shr_defs: &mut StampMap<(usize, VirtualRegisterId, u8)>,
    in_block_def: &mut StampMap<usize>,
    xor_node_of: &mut StampMap<usize>,
    low32_graph: &mut Option<Low32UseGraph>,
    vreg_use_counts: &mut Option<Vec<u32>>,
    rehome_origins: &mut Vec<(SelectedInstructionId, u16, u16)>,
) -> bool {
    let len = function.blocks[block_index].instructions.len();
    let mut xor_count = 0usize;
    let mut has_shl_def = false;
    let mut has_shr_def = false;
    in_block_def.clear();
    xor_node_of.clear();
    for (inst_index, inst) in function.blocks[block_index].instructions.iter().enumerate() {
        for operand in &inst.operands {
            if operand.access.writes() {
                let reg_id = operand.virtual_register.0;
                in_block_def.insert(reg_id, inst_index);
                has_shl_def |= shl_defs.contains_key(reg_id);
                has_shr_def |= shr_defs.contains_key(reg_id);
            }
        }
        if inst.kind == SelectedInstructionKind::BitwiseXorI64 {
            xor_count += 1;
            if is_clean_xor_node(inst, expected_class, mem_insts) {
                let dst = inst.operands[2].virtual_register;
                if !is_multi_def(dst) {
                    xor_node_of.insert(dst.0, inst_index);
                }
            }
        }
    }
    if xor_count < 2 || !has_shl_def || !has_shr_def {
        return false;
    }

    let mut consumed = StampSet::new();
    let mut any_changed = false;
    let mut xor_positions: Vec<usize> = Vec::new();
    let mut leaves: Vec<VirtualRegisterId> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();

    for root_index in (0..len).rev() {
        if consumed.contains(root_index as u32) {
            continue;
        }
        let root_ok = {
            let inst = &function.blocks[block_index].instructions[root_index];
            is_clean_xor_node(inst, expected_class, mem_insts)
                && !is_multi_def(inst.operands[2].virtual_register)
        };
        if !root_ok {
            continue;
        }
        let use_counts = vreg_use_counts.get_or_insert_with(|| count_vreg_uses(function));
        xor_positions.clear();
        leaves.clear();
        stack.clear();
        stack.push(root_index);
        while let Some(node_index) = stack.pop() {
            xor_positions.push(node_index);
            let node_operands = &function.blocks[block_index].instructions[node_index].operands;
            for input in [
                node_operands[0].virtual_register,
                node_operands[1].virtual_register,
            ] {
                if let Some(&child_index) = xor_node_of.get(input.0)
                    && child_index < node_index
                    && !consumed.contains(child_index as u32)
                    && use_counts.get(input.0 as usize).copied().unwrap_or(0) == 1
                {
                    stack.push(child_index);
                } else {
                    leaves.push(input);
                }
            }
        }
        if xor_positions.len() < 2 {
            continue;
        }
        let mut has_shl_leaf = false;
        let mut has_shr_leaf = false;
        for &leaf in &leaves {
            has_shl_leaf |= shl_defs.get(leaf.0).is_some();
            has_shr_leaf |= shr_defs.get(leaf.0).is_some();
        }
        if !has_shl_leaf || !has_shr_leaf {
            continue;
        }
        xor_positions.sort_unstable();
        let tree_len = xor_positions.len();
        let root_dst = function.blocks[block_index].instructions[xor_positions[tree_len - 1]]
            .operands[2]
            .virtual_register;
        let mut leaf_used = vec![false; leaves.len()];
        let mut pairs: Vec<(VirtualRegisterId, SelectedInstructionKind, usize)> = Vec::new();
        let mut root_low32_only: Option<bool> = None;

        for shr_pos in 0..leaves.len() {
            if leaf_used[shr_pos] {
                continue;
            }
            let Some(&(shr_idx, shr_src, right_shift)) = shr_defs.get(leaves[shr_pos].0) else {
                continue;
            };
            if is_multi_def(shr_src) {
                continue;
            }
            let mut matched_shl: Option<(usize, SelectedInstructionKind)> = None;
            for shl_pos in 0..leaves.len() {
                if leaf_used[shl_pos] || shl_pos == shr_pos {
                    continue;
                }
                let Some(&(_shl_idx, shl_src, left_shift, is_masked32)) =
                    shl_defs.get(leaves[shl_pos].0)
                else {
                    continue;
                };
                if shl_src != shr_src {
                    continue;
                }
                let sum = u16::from(left_shift) + u16::from(right_shift);
                if sum == 64 && (1..=63).contains(&right_shift) {
                    matched_shl = Some((
                        shl_pos,
                        SelectedInstructionKind::RotateRightI64Immediate { shift: right_shift },
                    ));
                    break;
                }
                if sum == 32
                    && (1..=31).contains(&right_shift)
                    && (shr_src.0 as usize) < u32_clean.len()
                    && u32_clean[shr_src.0 as usize]
                {
                    let result_ok = is_masked32 || {
                        *root_low32_only.get_or_insert_with(|| {
                            low32_graph
                                .get_or_insert_with(|| Low32UseGraph::build(function, mem_insts))
                                .only_low32_bits_used(function, root_dst, is_multi_def)
                        })
                    };
                    if result_ok {
                        matched_shl = Some((
                            shl_pos,
                            SelectedInstructionKind::RotateRightI32Immediate { shift: right_shift },
                        ));
                        break;
                    }
                }
            }
            if let Some((shl_pos, new_kind)) = matched_shl {
                leaf_used[shr_pos] = true;
                leaf_used[shl_pos] = true;
                let src_def_pos = in_block_def.get(shr_src.0).copied().unwrap_or(0);
                let _ = shr_idx;
                pairs.push((shr_src, new_kind, src_def_pos));
            }
        }
        if pairs.is_empty() {
            continue;
        }
        pairs.sort_unstable_by_key(|&(_, _, src_def_pos)| src_def_pos);

        // Verify placement order and implicit-unit safety before mutating.
        let pair_count = pairs.len();
        let block = &function.blocks[block_index];
        let mut safe = true;
        for (pair_index, &(src, _, _)) in pairs.iter().enumerate() {
            let slot_index = xor_positions[pair_index];
            if let Some(&def_pos) = in_block_def.get(src.0)
                && def_pos >= slot_index
            {
                safe = false;
                break;
            }
            if !ror_row_safe_at(block, slot_index, ror_row, flag_units, flags_live_on_entry) {
                safe = false;
                break;
            }
        }
        if !safe {
            continue;
        }

        let tree_start = xor_positions[0];
        let tree_end = xor_positions[tree_len - 1];
        let mut unmatched: Vec<(Option<usize>, VirtualRegisterId)> = Vec::new();
        for (leaf_index, &leaf) in leaves.iter().enumerate() {
            if !leaf_used[leaf_index] {
                if is_multi_def(leaf)
                    && (tree_start..=tree_end).any(|inst_pos| {
                        block.instructions[inst_pos].operands.iter().any(|operand| {
                            operand.access.writes() && operand.virtual_register == leaf
                        })
                    })
                {
                    safe = false;
                    break;
                }
                unmatched.push((in_block_def.get(leaf.0).copied(), leaf));
            }
        }
        if !safe {
            continue;
        }
        unmatched.sort_unstable_by_key(|&(def_pos, _)| def_pos.unwrap_or(0));

        // Build schedule of operands for `xor_positions[pair_count..tree_len]`.
        let mut rotated_vregs: Vec<VirtualRegisterId> = Vec::with_capacity(pair_count);
        for &slot_index in &xor_positions[..pair_count] {
            rotated_vregs.push(block.instructions[slot_index].operands[2].virtual_register);
        }
        let mut ready_items: Vec<(Option<usize>, VirtualRegisterId)> =
            Vec::with_capacity(pair_count + unmatched.len());
        for (pair_index, &ror_vreg) in rotated_vregs.iter().enumerate() {
            ready_items.push((Some(xor_positions[pair_index]), ror_vreg));
        }
        ready_items.extend(unmatched);
        ready_items.sort_unstable_by_key(|&(def_pos, _)| def_pos.unwrap_or(0));

        let xor_slot_count = tree_len - pair_count;
        debug_assert_eq!(ready_items.len(), xor_slot_count + 1);
        let mut xor_schedule: Vec<(VirtualRegisterId, VirtualRegisterId)> =
            Vec::with_capacity(xor_slot_count);
        let (mut acc_def, mut acc_vreg) = ready_items[0];
        for (step_index, &(next_def, next_vreg)) in ready_items[1..].iter().enumerate() {
            let slot_index = xor_positions[pair_count + step_index];
            if acc_def.is_some_and(|pos| pos >= slot_index)
                || next_def.is_some_and(|pos| pos >= slot_index)
            {
                safe = false;
                break;
            }
            xor_schedule.push((acc_vreg, next_vreg));
            acc_def = Some(slot_index);
            acc_vreg = block.instructions[slot_index].operands[2].virtual_register;
        }
        if !safe {
            continue;
        }

        // All invariants verified — rewrite in place while keeping each remaining
        // XOR slot's own constraint, implicit units, clobbers, and provenance.
        for &slot_index in &xor_positions {
            consumed.insert(slot_index as u32);
        }
        for (pair_index, &(ror_src, new_kind, _)) in pairs.iter().enumerate() {
            let slot_index = xor_positions[pair_index];
            let inst = &mut function.blocks[block_index].instructions[slot_index];
            let dst = inst.operands[2].virtual_register;
            let inst_id = inst.id;
            inst.kind = new_kind;
            inst.constraint = keys.extend_integer_word;
            inst.operands = make_operands(ror_row, &[ror_src, dst]).into();
            inst.implicit_uses = (ror_row.implicit_uses.as_slice()).into();
            inst.implicit_defs = (ror_row.implicit_defs.as_slice()).into();
            inst.clobbers = (ror_row.clobbers.as_slice()).into();
            rehome_origins.push((inst_id, 2, 1));
            if (dst.0 as usize) < u32_clean.len() {
                u32_clean[dst.0 as usize] = matches!(
                    new_kind,
                    SelectedInstructionKind::RotateRightI32Immediate { .. }
                );
            }
        }
        for (step_index, &(lhs, rhs)) in xor_schedule.iter().enumerate() {
            let slot_index = xor_positions[pair_count + step_index];
            let inst = &mut function.blocks[block_index].instructions[slot_index];
            inst.operands[0].virtual_register = lhs;
            inst.operands[1].virtual_register = rhs;
        }
        any_changed = true;
    }
    any_changed
}

struct Low32UseGraph {
    read_sites: Vec<Vec<(usize, usize)>>,
    edge_targets: Vec<Vec<VirtualRegisterId>>,
    used_in_terminator: Vec<bool>,
    is_block_param: Vec<bool>,
    inst_def_count: Vec<u32>,
    mem_insts: StampSet,
}

impl Low32UseGraph {
    fn build(function: &SelectedFunction, mem_insts: &StampSet) -> Self {
        let vreg_cap = function
            .virtual_registers
            .iter()
            .map(|reg| reg.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut read_sites: Vec<Vec<(usize, usize)>> = vec![Vec::new(); vreg_cap];
        let mut edge_targets: Vec<Vec<VirtualRegisterId>> = vec![Vec::new(); vreg_cap];
        let mut used_in_terminator = vec![false; vreg_cap];
        let mut is_block_param = vec![false; vreg_cap];
        let mut inst_def_count = vec![0u32; vreg_cap];

        for reg in &function.virtual_registers {
            let reg_index = reg.id.0 as usize;
            if reg_index < vreg_cap
                && matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
            {
                is_block_param[reg_index] = true;
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
                if reg_index < vreg_cap {
                    used_in_terminator[reg_index] = true;
                }
                let spill_index = register.0 as usize;
                if spill_index < vreg_cap {
                    used_in_terminator[spill_index] = true;
                }
            }
        }
        for slot in &function.local_storage_slots {
            if let selected_instructions::LocalStorageSlotId::Spill { register } = slot.id {
                let spill_index = register.0 as usize;
                if spill_index < vreg_cap {
                    used_in_terminator[spill_index] = true;
                }
            }
        }
        for (block_index, block) in function.blocks.iter().enumerate() {
            let term = terminator_instruction(&block.terminator);
            for operand in &term.operands {
                let reg_index = operand.virtual_register.0 as usize;
                if reg_index < vreg_cap {
                    if operand.access.writes() {
                        inst_def_count[reg_index] = inst_def_count[reg_index].saturating_add(1);
                    }
                    if operand.access.reads() {
                        used_in_terminator[reg_index] = true;
                    }
                }
            }
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    if let selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        let arg_index = argument.0 as usize;
                        if arg_index < vreg_cap {
                            edge_targets[arg_index].push(parameter);
                        }
                    }
                }
                selected_instructions::compaction::successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        selected_instructions::compaction::EdgeRegister::Case
                            | selected_instructions::compaction::EdgeRegister::Structural
                    ) {
                        let reg_index = reg.0 as usize;
                        if reg_index < vreg_cap {
                            used_in_terminator[reg_index] = true;
                        }
                    }
                });
            }
            for (inst_index, inst) in block.instructions.iter().enumerate() {
                for operand in &inst.operands {
                    let reg_index = operand.virtual_register.0 as usize;
                    if reg_index >= vreg_cap {
                        continue;
                    }
                    if operand.access.writes() {
                        inst_def_count[reg_index] = inst_def_count[reg_index].saturating_add(1);
                    }
                    if operand.access.reads() {
                        let list = &mut read_sites[reg_index];
                        if list.last().copied() != Some((block_index, inst_index)) {
                            list.push((block_index, inst_index));
                        }
                    }
                }
            }
        }
        Self {
            read_sites,
            edge_targets,
            used_in_terminator,
            is_block_param,
            inst_def_count,
            mem_insts: mem_insts.clone(),
        }
    }

    fn only_low32_bits_used(
        &self,
        function: &SelectedFunction,
        root: VirtualRegisterId,
        is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    ) -> bool {
        let mut worklist = vec![root];
        let mut seen = StampSet::new();
        seen.insert(root.0);
        while let Some(vreg) = worklist.pop() {
            let reg_index = vreg.0 as usize;
            if reg_index >= self.read_sites.len() {
                return false;
            }
            if is_multi_def(vreg)
                && !(self.is_block_param[reg_index] && self.inst_def_count[reg_index] == 0)
            {
                return false;
            }
            if self.used_in_terminator[reg_index] {
                return false;
            }
            let mut saw_use = false;
            for &(block_index, inst_index) in &self.read_sites[reg_index] {
                let inst = &function.blocks[block_index].instructions[inst_index];
                if inst.operands.iter().any(|operand| {
                    operand.virtual_register == vreg
                        && operand.access == RegisterOperandAccess::UseDef
                }) {
                    return false;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "narrow stores only persist low 8/16/32 bits when vreg is strictly the stored value"
                )]
                let is_narrow_store_value = match inst.kind {
                    SelectedInstructionKind::Store { byte_size, .. }
                        if byte_size < 8 && inst.operands.len() == 2 =>
                    {
                        inst.operands[0].virtual_register != vreg
                            && inst.operands[1].virtual_register == vreg
                            && inst.operands[1].access == RegisterOperandAccess::Use
                    }
                    SelectedInstructionKind::StoreIndexed { byte_size, .. }
                        if byte_size < 8 && inst.operands.len() == 3 =>
                    {
                        inst.operands[0].virtual_register != vreg
                            && inst.operands[1].virtual_register != vreg
                            && inst.operands[2].virtual_register == vreg
                            && inst.operands[2].access == RegisterOperandAccess::Use
                    }
                    SelectedInstructionKind::Store8Frame { .. }
                    | SelectedInstructionKind::Store16Frame { .. }
                    | SelectedInstructionKind::Store32Frame { .. }
                        if inst.operands.len() == 1 =>
                    {
                        inst.operands[0].virtual_register == vreg
                            && inst.operands[0].access == RegisterOperandAccess::Use
                    }
                    _ => false,
                };
                if is_narrow_store_value {
                    saw_use = true;
                    continue;
                }
                if self.mem_insts.contains(inst.id.0) {
                    return false;
                }
                saw_use = true;
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "fail-closed check for consumers that discard bits 32..63"
                )]
                match inst.kind {
                    SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::SignExtendI32
                        if inst.operands.len() == 2
                            && inst.operands[0].virtual_register == vreg
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def => {}
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if width <= 32
                            && inst.operands.len() == 2
                            && inst.operands[0].virtual_register == vreg
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def => {}
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if mask <= 0xffff_ffff
                            && inst.operands.len() == 2
                            && inst.operands[0].virtual_register == vreg
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def => {}
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::BitwiseNotI64
                    | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                    | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
                    | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                    | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                    | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
                    | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                        if inst.operands.len() == 2
                            && inst.operands[0].virtual_register == vreg
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let next = inst.operands[1].virtual_register;
                        if is_multi_def(next) {
                            return false;
                        }
                        if seen.insert(next.0) {
                            worklist.push(next);
                        }
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::BitwiseAndI64
                    | SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::WrappingSubtractI64
                    | SelectedInstructionKind::WrappingMultiplyI64
                        if inst.operands.len() == 3
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Use
                            && inst.operands[2].access == RegisterOperandAccess::Def =>
                    {
                        let next = inst.operands[2].virtual_register;
                        if is_multi_def(next) {
                            return false;
                        }
                        if seen.insert(next.0) {
                            worklist.push(next);
                        }
                    }
                    _ => return false,
                }
            }
            for &parameter in &self.edge_targets[reg_index] {
                saw_use = true;
                if seen.insert(parameter.0) {
                    worklist.push(parameter);
                }
            }
            if !saw_use && vreg != root {
                return false;
            }
        }
        true
    }
}

#[cfg(test)]
fn dst_only_low32_bits_used(
    function: &SelectedFunction,
    root: VirtualRegisterId,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    mem_insts: &StampSet,
) -> bool {
    Low32UseGraph::build(function, mem_insts).only_low32_bits_used(function, root, is_multi_def)
}

#[cfg(test)]
mod rotate_fusion_tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    fn make_vreg(
        id: u32,
        class: RegisterClassId,
        scalar_type: ScalarType,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn make_inst(
        id: u32,
        kind: SelectedInstructionKind,
        constraint: RegisterConstraintKey,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn operand(
        slot: u16,
        reg: u32,
        class: RegisterClassId,
        access: RegisterOperandAccess,
    ) -> SelectedOperand {
        SelectedOperand {
            operand: slot,
            virtual_register: VirtualRegisterId(reg),
            class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn build_rotate_function(
        class: RegisterClassId,
        keys: &SelectedConstraintKeys,
        xor_mask: u64,
        mask_shl: bool,
        mask_result: bool,
        use_def_self_read: bool,
    ) -> SelectedFunction {
        let u32_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        );
        let u64_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        );
        let entry_block = SelectedBlockId(0);
        let mut insts = vec![
            make_inst(
                0,
                SelectedInstructionKind::BitwiseXorI64Immediate { mask: xor_mask },
                keys.extend_integer_word,
                vec![
                    operand(0, 0, class, RegisterOperandAccess::Use),
                    operand(1, 1, class, RegisterOperandAccess::Def),
                ],
            ),
            make_inst(
                1,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 16 },
                keys.extend_integer_word,
                vec![
                    operand(0, 1, class, RegisterOperandAccess::Use),
                    operand(1, 2, class, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let mut shl_reg = 2u32;
        let mut next_id = 2u32;
        if mask_shl {
            insts.push(make_inst(
                next_id,
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff },
                keys.extend_integer_word,
                vec![
                    operand(0, shl_reg, class, RegisterOperandAccess::Use),
                    operand(1, 3, class, RegisterOperandAccess::Def),
                ],
            ));
            shl_reg = 3;
            next_id += 1;
        }
        insts.push(make_inst(
            next_id,
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 16 },
            keys.extend_integer_word,
            vec![
                operand(0, 1, class, RegisterOperandAccess::Use),
                operand(1, 4, class, RegisterOperandAccess::Def),
            ],
        ));
        next_id += 1;
        insts.push(make_inst(
            next_id,
            SelectedInstructionKind::BitwiseOrI64,
            keys.subtract_i64,
            vec![
                operand(0, shl_reg, class, RegisterOperandAccess::Use),
                operand(1, 4, class, RegisterOperandAccess::Use),
                operand(2, 5, class, RegisterOperandAccess::Def),
            ],
        ));
        next_id += 1;
        let mut return_reg = 5u32;
        if mask_result {
            insts.push(make_inst(
                next_id,
                SelectedInstructionKind::ZeroExtendU32,
                keys.copy_i64,
                vec![
                    operand(0, 5, class, RegisterOperandAccess::Use),
                    operand(1, 6, class, RegisterOperandAccess::Def),
                ],
            ));
            return_reg = 6;
            next_id += 1;
        }
        if use_def_self_read {
            insts.push(make_inst(
                next_id,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                vec![
                    operand(0, 5, class, RegisterOperandAccess::UseDef),
                    operand(1, 0, class, RegisterOperandAccess::Use),
                ],
            ));
        }
        let return_inst = make_inst(
            99,
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            vec![operand(0, return_reg, class, RegisterOperandAccess::Use)],
        );
        let vregs = vec![
            make_vreg(
                0,
                class,
                u32_ty,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            make_vreg(
                1,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
            ),
            make_vreg(
                2,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
            ),
            make_vreg(
                3,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 0,
                },
            ),
            make_vreg(
                4,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 0,
                },
            ),
            make_vreg(
                5,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 0,
                },
            ),
            make_vreg(
                6,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 0,
                },
            ),
        ];
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: entry_block,
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: return_inst,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]),
        }
    }

    #[test]
    fn rotate_right_32_fusion_respects_mask_xor_cleanliness_and_use_def_reads() {
        let environment =
            baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = environment.selected_keys();
        let class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;

        let has_ror32 = |function: &SelectedFunction| {
            function.blocks[0].instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::RotateRightI32Immediate { shift: 16 }
                )
            })
        };

        let mut masked_shl = build_rotate_function(class, &keys, 0x40, true, false, false);
        assert!(fuse_rotate_right_in_place(
            &mut masked_shl,
            &environment,
            &keys,
            |_| false
        ));
        assert!(has_ror32(&masked_shl));

        let mut masked_result = build_rotate_function(class, &keys, 0x40, false, true, false);
        assert!(fuse_rotate_right_in_place(
            &mut masked_result,
            &environment,
            &keys,
            |_| false
        ));
        assert!(has_ror32(&masked_result));

        let mut escaping_unmasked = build_rotate_function(class, &keys, 0x40, false, false, false);
        assert!(!fuse_rotate_right_in_place(
            &mut escaping_unmasked,
            &environment,
            &keys,
            |_| false
        ));
        assert!(!has_ror32(&escaping_unmasked));

        let mut dirty_xor = build_rotate_function(class, &keys, 0x1_0000_0040, true, false, false);
        assert!(!fuse_rotate_right_in_place(
            &mut dirty_xor,
            &environment,
            &keys,
            |_| false
        ));
        assert!(!has_ror32(&dirty_xor));

        let mut use_def_escape = build_rotate_function(class, &keys, 0x40, false, false, true);
        assert!(!dst_only_low32_bits_used(
            &use_def_escape,
            VirtualRegisterId(5),
            &|_| false,
            &StampSet::new()
        ));
        assert!(!fuse_rotate_right_in_place(
            &mut use_def_escape,
            &environment,
            &keys,
            |_| false
        ));
        assert!(!has_ror32(&use_def_escape));
    }

    fn build_sigma1_xor_tree_function(
        class: RegisterClassId,
        keys: &SelectedConstraintKeys,
        mask_input: bool,
        mask_output: bool,
        shift_right_output: bool,
    ) -> SelectedFunction {
        let u64_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        );
        let entry_block = SelectedBlockId(0);
        let mut insts = Vec::new();
        let mut vregs = vec![make_vreg(
            0,
            class,
            u64_ty,
            VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
        )];
        let mut next_inst = 0u32;
        let mut next_vreg = 1u32;
        let mut push_inst = |kind, constraint, ops: Vec<(u16, u32, RegisterOperandAccess)>| {
            let id = next_inst;
            next_inst += 1;
            let op_recs = ops
                .into_iter()
                .map(|(slot, reg, access)| operand(slot, reg, class, access))
                .collect();
            insts.push(make_inst(id, kind, constraint, op_recs));
            SelectedInstructionId(id)
        };
        let mut new_vreg = |id: u32, inst_id: SelectedInstructionId, op_slot: u16| {
            vregs.push(make_vreg(
                id,
                class,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: inst_id,
                    operand: op_slot,
                },
            ));
            id
        };

        let src_reg = if mask_input {
            let dst = next_vreg;
            next_vreg += 1;
            let id = push_inst(
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff },
                keys.extend_integer_word,
                vec![
                    (0, 0, RegisterOperandAccess::Use),
                    (1, dst, RegisterOperandAccess::Def),
                ],
            );
            new_vreg(dst, id, 1)
        } else {
            0
        };
        let mut shift_regs = [0u32; 6];
        let shifts = [
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 6 },
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 11 },
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 25 },
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 26 },
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 21 },
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 7 },
        ];
        for (slot, kind) in shifts.into_iter().enumerate() {
            let dst = next_vreg;
            next_vreg += 1;
            let id = push_inst(
                kind,
                keys.extend_integer_word,
                vec![
                    (0, src_reg, RegisterOperandAccess::Use),
                    (1, dst, RegisterOperandAccess::Def),
                ],
            );
            shift_regs[slot] = new_vreg(dst, id, 1);
        }
        let mut acc = shift_regs[0];
        for &rhs in &shift_regs[1..] {
            let dst = next_vreg;
            next_vreg += 1;
            let id = push_inst(
                SelectedInstructionKind::BitwiseXorI64,
                keys.subtract_i64,
                vec![
                    (0, acc, RegisterOperandAccess::Use),
                    (1, rhs, RegisterOperandAccess::Use),
                    (2, dst, RegisterOperandAccess::Def),
                ],
            );
            acc = new_vreg(dst, id, 2);
        }
        let mut ret_reg = acc;
        if mask_output {
            let sum_dst = next_vreg;
            next_vreg += 1;
            let sum_id = push_inst(
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                vec![
                    (0, acc, RegisterOperandAccess::Use),
                    (1, 0, RegisterOperandAccess::Use),
                    (2, sum_dst, RegisterOperandAccess::Def),
                ],
            );
            let sum_reg = new_vreg(sum_dst, sum_id, 2);
            let mask_dst = next_vreg;
            let mask_id = push_inst(
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff },
                keys.extend_integer_word,
                vec![
                    (0, sum_reg, RegisterOperandAccess::Use),
                    (1, mask_dst, RegisterOperandAccess::Def),
                ],
            );
            ret_reg = new_vreg(mask_dst, mask_id, 1);
        } else if shift_right_output {
            let shr_dst = next_vreg;
            let shr_id = push_inst(
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 1 },
                keys.extend_integer_word,
                vec![
                    (0, acc, RegisterOperandAccess::Use),
                    (1, shr_dst, RegisterOperandAccess::Def),
                ],
            );
            ret_reg = new_vreg(shr_dst, shr_id, 1);
        }
        let return_inst = make_inst(
            999,
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            vec![operand(0, ret_reg, class, RegisterOperandAccess::Use)],
        );
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: entry_block,
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: return_inst,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]),
        }
    }

    #[test]
    fn associative_xor_tree_fuses_sigma1_rotates_on_x86_64_and_aarch64() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;

            let mut positive = build_sigma1_xor_tree_function(class, &keys, true, true, false);
            let work_item = operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                units: 3,
            };
            let internal_xor = positive.blocks[0]
                .instructions
                .iter_mut()
                .find(|inst| inst.kind == SelectedInstructionKind::BitwiseXorI64)
                .unwrap();
            internal_xor.provenance.push_work(work_item);
            assert!(
                fuse_rotate_right_in_place(&mut positive, &environment, &keys, |_| false),
                "expected Sigma1 XOR tree to fuse on {:?}",
                target.architecture
            );
            assert!(
                positive.blocks[0]
                    .instructions
                    .iter()
                    .any(|inst| inst.provenance.work_slice() == vec![work_item]),
                "expected in-place XOR tree fusion to preserve internal work provenance"
            );
            let mut ror_shifts: Vec<u8> = positive.blocks[0]
                .instructions
                .iter()
                .filter_map(|inst| {
                    if let SelectedInstructionKind::RotateRightI32Immediate { shift } = inst.kind {
                        Some(shift)
                    } else {
                        None
                    }
                })
                .collect();
            ror_shifts.sort_unstable();
            assert_eq!(ror_shifts, vec![6, 11, 25]);
            let xor_count = positive.blocks[0]
                .instructions
                .iter()
                .filter(|inst| inst.kind == SelectedInstructionKind::BitwiseXorI64)
                .count();
            assert_eq!(xor_count, 2);
            selected_instructions::verify_selected_function_invariants(&positive).unwrap();

            let mut dirty_input = build_sigma1_xor_tree_function(class, &keys, false, true, false);
            assert!(!fuse_rotate_right_in_place(
                &mut dirty_input,
                &environment,
                &keys,
                |_| false
            ));

            let mut unmasked_return =
                build_sigma1_xor_tree_function(class, &keys, true, false, false);
            assert!(!fuse_rotate_right_in_place(
                &mut unmasked_return,
                &environment,
                &keys,
                |_| false
            ));

            let mut shr_consumer = build_sigma1_xor_tree_function(class, &keys, true, false, true);
            assert!(!fuse_rotate_right_in_place(
                &mut shr_consumer,
                &environment,
                &keys,
                |_| false
            ));
        }
    }
}
