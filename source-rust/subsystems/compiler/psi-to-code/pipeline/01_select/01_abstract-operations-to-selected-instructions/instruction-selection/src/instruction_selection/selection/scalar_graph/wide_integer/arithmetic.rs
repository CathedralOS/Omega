// Lowers N-limb constants, bitwise ops, addition, subtraction, multiplication, division, and remainder for `65..=4096`-bit fixed integers.

use super::{WideEmitter, ensure_wide_slot, limbs, slot_bytes};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, IntegerSign, SelectedInstructionKind, VirtualRegisterId, operation_control,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::LegalizedValueDefinition;
use semantic_vocabulary::{ClosedIntegerType, IntegerValue, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WidePolicy {
    Exact,
    Wrapping,
    Saturating,
    Trapping,
}

pub(crate) fn emit_constant(
    row: &EmissionRow<'_>,
    value: IntegerValue,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let slot = ensure_wide_slot(builder, result.value, integer);
    let mut emitter = WideEmitter::new(builder, row, vec![result.value]);
    let destination_pointer = emitter.slot_addr(slot)?;
    let limb_count = limbs(integer);
    let (low_word, high_word, ext) = match value {
        IntegerValue::Unsigned(unsigned_value) => {
            (unsigned_value as u64, (unsigned_value >> 64) as u64, 0u64)
        }
        IntegerValue::Signed(signed_value) => {
            let bits = signed_value as u128;
            let ext = if signed_value < 0 { u64::MAX } else { 0u64 };
            (bits as u64, (bits >> 64) as u64, ext)
        }
    };
    let lo_reg = emitter.const_u64(low_word)?;
    emitter.store_u64(destination_pointer, 0, lo_reg)?;
    let hi_reg = emitter.const_u64(high_word)?;
    emitter.store_u64(destination_pointer, 8, hi_reg)?;
    if integer.bits() == 128 {
        let extension = if high_word == 0 {
            Some(IntegerSign::Unsigned)
        } else if high_word == u64::MAX && low_word >> 63 == 1 {
            Some(IntegerSign::Signed)
        } else {
            None
        };
        emitter.remember_pair(result.value, [lo_reg, hi_reg], extension);
    }
    if limb_count > 2 {
        let ext_register = emitter.const_u64(ext)?;
        emitter.fill_limbs(destination_pointer, 2, limb_count, ext_register)?;
    }
    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder
        .wide_definitions
        .push((result.value, slot, result.definition_site, integer));
    Ok(())
}

pub(crate) fn emit_wide_constant(
    row: &EmissionRow<'_>,
    constant_limbs: &[u64],
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let limb_count = limbs(integer);
    if constant_limbs.len() != limb_count as usize {
        return Err(SelectedInstructionError::custody());
    }
    let remainder_bits = integer.bits() % 64;
    if remainder_bits != 0 {
        let Some(&top_limb) = constant_limbs.last() else {
            return Err(SelectedInstructionError::custody());
        };
        let top_valid = match integer.sign() {
            IntegerSign::Unsigned => (top_limb >> remainder_bits) == 0,
            IntegerSign::Signed => {
                let shift = 64 - remainder_bits;
                (((top_limb as i64) << shift) >> shift) == (top_limb as i64)
            }
        };
        if !top_valid {
            return Err(SelectedInstructionError::custody());
        }
    }
    let slot = ensure_wide_slot(builder, result.value, integer);
    let mut emitter = WideEmitter::new(builder, row, vec![result.value]);
    let destination_pointer = emitter.slot_addr(slot)?;
    let mut low_register = None;
    let mut high_register = None;
    for (limb_index, &limb_word) in constant_limbs.iter().enumerate() {
        let word_register = emitter.const_u64(limb_word)?;
        let byte_offset = u32::try_from(limb_index)
            .ok()
            .and_then(|index| index.checked_mul(8))
            .ok_or_else(SelectedInstructionError::custody)?;
        emitter.store_u64(destination_pointer, byte_offset, word_register)?;
        if limb_index == 0 {
            low_register = Some(word_register);
        } else if limb_index == 1 {
            high_register = Some(word_register);
        }
    }
    if integer.bits() == 128
        && let (Some(low_word), Some(high_word)) = (low_register, high_register)
    {
        let extension = if constant_limbs[1] == 0 {
            Some(IntegerSign::Unsigned)
        } else if constant_limbs[1] == u64::MAX && constant_limbs[0] >> 63 == 1 {
            Some(IntegerSign::Signed)
        } else {
            None
        };
        emitter.remember_pair(result.value, [low_word, high_word], extension);
    }
    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder
        .wide_definitions
        .push((result.value, slot, result.definition_site, integer));
    Ok(())
}

pub(crate) fn emit_bitwise_binary(
    row: &EmissionRow<'_>,
    kind: SelectedInstructionKind,
    left: ValueId,
    right: ValueId,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(left)
        .ok_or_else(SelectedInstructionError::custody)?;
    let (b_slot, _) = builder
        .resolve_wide(right)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);

    let mut emitter = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_ptr = emitter.slot_addr(a_slot)?;
    let b_ptr = emitter.slot_addr(b_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;
    if integer.bits() == 128 {
        let [left_low, left_high] = emitter.pair_input(left, a_ptr)?;
        let [right_low, right_high] = emitter.pair_input(right, b_ptr)?;
        let low_limb = emitter.bin(kind, left_low, right_low)?;
        let high_limb = emitter.bin(kind, left_high, right_high)?;
        emitter.pair_output(result.value, destination_pointer, low_limb, high_limb)?;
        builder.wide_definitions.push((
            result.value,
            destination_slot,
            result.definition_site,
            integer,
        ));
        return Ok(());
    }
    let (_, index_pointer) = emitter.alloc_scratch(8)?;
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(index_pointer, 0, zero)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(index_pointer, 0)?;
            let limit = sub.const_u64(u64::from(limb_count))?;
            let cond = sub.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(index_pointer, 0)?;
            let av = sub.load_limb(a_ptr, limb_index)?;
            let bv = sub.load_limb(b_ptr, limb_index)?;
            let rv = sub.bin(kind, av, bv)?;
            sub.store_limb(destination_pointer, limb_index, rv)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub.store_u64(index_pointer, 0, ni)?;
            Ok(())
        },
    )?;
    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}

pub(crate) fn emit_bitwise_not(
    row: &EmissionRow<'_>,
    operand: ValueId,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(operand)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);

    let mut emitter = WideEmitter::new(builder, row, vec![operand, result.value]);
    let a_ptr = emitter.slot_addr(a_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;
    let (_, index_pointer) = emitter.alloc_scratch(8)?;
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(index_pointer, 0, zero)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(index_pointer, 0)?;
            let limit = sub.const_u64(u64::from(limb_count))?;
            let cond = sub.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(index_pointer, 0)?;
            let av = sub.load_limb(a_ptr, limb_index)?;
            let rv = sub.not(av)?;
            sub.store_limb(destination_pointer, limb_index, rv)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub.store_u64(index_pointer, 0, ni)?;
            Ok(())
        },
    )?;
    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}

/// Negate `limb_count` limbs in-place at `limbs_pointer` (`0 - x` modulo `2^(64*limb_count)`).
pub(crate) fn emit_negate_in_place(
    emitter: &mut WideEmitter<'_, '_>,
    limbs_pointer: VirtualRegisterId,
    limb_count: u32,
) -> Result<(), SelectedInstructionError> {
    let (_, state_pointer) = emitter.alloc_scratch(16)?; // [0]: idx, [8]: borrow
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(state_pointer, 0, zero)?;
    emitter.store_u64(state_pointer, 8, zero)?;
    let row = emitter.row;
    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(state_pointer, 0)?;
            let limit = sub.const_u64(u64::from(limb_count))?;
            let cond = sub.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(state_pointer, 0)?;
            let bin = sub.load_u64(state_pointer, 8)?;
            let limb_value = sub.load_limb(limbs_pointer, limb_index)?;
            let zero = sub.const_u64(0)?;
            let d1 = sub.bin(
                SelectedInstructionKind::WrappingSubtractI64,
                zero,
                limb_value,
            )?;
            let b1 = sub.ne(limb_value, zero)?;
            let d2 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, d1, bin)?;
            let b2 = sub.ult(d1, bin)?;
            let bout = sub.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
            sub.store_limb(limbs_pointer, limb_index, d2)?;
            sub.store_u64(state_pointer, 8, bout)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub.store_u64(state_pointer, 0, ni)?;
            Ok(())
        },
    )
}

pub(crate) fn emit_add_sub(
    row: &EmissionRow<'_>,
    left: ValueId,
    right: ValueId,
    is_sub: bool,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(left)
        .ok_or_else(SelectedInstructionError::custody)?;
    let (b_slot, _) = builder
        .resolve_wide(right)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);
    let signed = integer.sign() == IntegerSign::Signed;

    let mut emitter = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_ptr = emitter.slot_addr(a_slot)?;
    let b_ptr = emitter.slot_addr(b_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;
    // A full two-word result only needs the carry from the low word.
    if integer.bits() == 128 && matches!(policy, WidePolicy::Wrapping | WidePolicy::Exact) {
        use SelectedInstructionKind::{WrappingAddI64, WrappingSubtractI64};
        let operation = if is_sub {
            WrappingSubtractI64
        } else {
            WrappingAddI64
        };
        let [left_low, xh] = emitter.pair_input(left, a_ptr)?;
        let [right_low, yh] = emitter.pair_input(right, b_ptr)?;
        let low_limb = emitter.bin(operation, left_low, right_low)?;
        let carry = if is_sub {
            emitter.ult(left_low, right_low)?
        } else {
            emitter.ult(low_limb, left_low)?
        };
        let high = emitter.bin(operation, xh, yh)?;
        let high_limb = emitter.bin(operation, high, carry)?;
        emitter.pair_output(result.value, destination_pointer, low_limb, high_limb)?;
        builder.wide_definitions.push((
            result.value,
            destination_slot,
            result.definition_site,
            integer,
        ));
        return Ok(());
    }
    let (_, state_pointer) = emitter.alloc_scratch(16)?; // [0]: idx, [8]: carry/borrow
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(state_pointer, 0, zero)?;
    emitter.store_u64(state_pointer, 8, zero)?;

    let sa = if signed && matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        Some(emitter.sign_bit(a_ptr, integer)?)
    } else {
        None
    };
    let sb = if signed && matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        Some(emitter.sign_bit(b_ptr, integer)?)
    } else {
        None
    };

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(state_pointer, 0)?;
            let limit = sub.const_u64(u64::from(limb_count))?;
            let cond = sub.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(state_pointer, 0)?;
            let cin = sub.load_u64(state_pointer, 8)?;
            let av = sub.load_limb(a_ptr, limb_index)?;
            let bv = sub.load_limb(b_ptr, limb_index)?;
            let (out, cout) = if !is_sub {
                let s1 = sub.bin(SelectedInstructionKind::WrappingAddI64, av, bv)?;
                let c1 = sub.ult(s1, av)?;
                let s2 = sub.bin(SelectedInstructionKind::WrappingAddI64, s1, cin)?;
                let c2 = sub.ult(s2, s1)?;
                let carry_out = sub.bin(SelectedInstructionKind::BitwiseOrI64, c1, c2)?;
                (s2, carry_out)
            } else {
                let d1 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, av, bv)?;
                let b1 = sub.ult(av, bv)?;
                let d2 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, d1, cin)?;
                let b2 = sub.ult(d1, cin)?;
                let borrow_out = sub.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
                (d2, borrow_out)
            };
            sub.store_limb(destination_pointer, limb_index, out)?;
            sub.store_u64(state_pointer, 8, cout)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub.store_u64(state_pointer, 0, ni)?;
            Ok(())
        },
    )?;

    if matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        let ovf = if !signed {
            let carry_out = emitter.load_u64(state_pointer, 8)?;
            let remainder_bits = integer.bits() % 64;
            if !is_sub && remainder_bits != 0 {
                let raw_top = emitter.load_u64(destination_pointer, (limb_count - 1) * 8)?;
                let sh = emitter.const_u64(u64::from(remainder_bits))?;
                let high_bits =
                    emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, raw_top, sh)?;
                let zero = emitter.const_u64(0)?;
                let hi_nz = emitter.ne(high_bits, zero)?;
                emitter.bin(SelectedInstructionKind::BitwiseOrI64, carry_out, hi_nz)?
            } else {
                carry_out
            }
        } else {
            emitter.canonicalize_top_limb(destination_pointer, integer)?;
            let sa = sa.ok_or_else(SelectedInstructionError::custody)?;
            let sb = sb.ok_or_else(SelectedInstructionError::custody)?;
            let sr = emitter.sign_bit(destination_pointer, integer)?;
            let input_cond = if !is_sub {
                emitter.eq(sa, sb)?
            } else {
                emitter.ne(sa, sb)?
            };
            let flipped = emitter.ne(sr, sa)?;
            emitter.bin(SelectedInstructionKind::BitwiseAndI64, input_cond, flipped)?
        };

        if policy == WidePolicy::Trapping {
            emitter.trap_if_nonzero(ovf)?;
        } else {
            let sa_val = sa;
            let prov2 = emitter.provenance.clone();
            let next_slot2 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, ovf, |builder| {
                let mut sub = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub.next_scratch_slot = *next_slot2;
                if !signed {
                    if is_sub {
                        sub.write_min(destination_pointer, integer)?;
                    } else {
                        sub.write_max(destination_pointer, integer)?;
                    }
                } else {
                    let sa = sa_val.ok_or_else(SelectedInstructionError::custody)?;
                    let zero = sub.const_u64(0)?;
                    let is_pos = sub.eq(sa, zero)?;
                    let prov3 = sub.provenance.clone();
                    let s3 = &mut sub.next_scratch_slot;
                    operation_control::when_nonzero(sub.builder, row, sa, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
                        sub_emitter.next_scratch_slot = *s3;
                        sub_emitter.write_min(destination_pointer, integer)?;
                        *s3 = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(sub.builder, row, is_pos, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
                        sub_emitter.next_scratch_slot = *s3;
                        sub_emitter.write_max(destination_pointer, integer)?;
                        *s3 = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                }
                *next_slot2 = sub.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}

// Compute exact 64x64 -> (lo64, hi64) unsigned product using 32-bit halves so
// the general N-limb multiply loop stays target-neutral without requiring
// fixed-register `MUL` constraints inside nested operation loops.
fn mul64_wide(
    emitter: &mut WideEmitter<'_, '_>,
    left_word: VirtualRegisterId,
    right_word: VirtualRegisterId,
) -> Result<(VirtualRegisterId, VirtualRegisterId), SelectedInstructionError> {
    let mask32 = emitter.const_u64(0xFFFF_FFFF)?;
    let c32 = emitter.const_u64(32)?;
    let x0 = emitter.bin(SelectedInstructionKind::BitwiseAndI64, left_word, mask32)?;
    let x1 = emitter.bin(
        SelectedInstructionKind::WrappingShiftRightU64,
        left_word,
        c32,
    )?;
    let y0 = emitter.bin(SelectedInstructionKind::BitwiseAndI64, right_word, mask32)?;
    let y1 = emitter.bin(
        SelectedInstructionKind::WrappingShiftRightU64,
        right_word,
        c32,
    )?;

    let p00 = emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, x0, y0)?;
    let p01 = emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, x0, y1)?;
    let p10 = emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, x1, y0)?;
    let p11 = emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, x1, y1)?;

    let p00_hi = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, p00, c32)?;
    let p01_lo = emitter.bin(SelectedInstructionKind::BitwiseAndI64, p01, mask32)?;
    let p10_lo = emitter.bin(SelectedInstructionKind::BitwiseAndI64, p10, mask32)?;
    let mid_a = emitter.bin(SelectedInstructionKind::WrappingAddI64, p00_hi, p01_lo)?;
    let mid = emitter.bin(SelectedInstructionKind::WrappingAddI64, mid_a, p10_lo)?;

    let p00_lo = emitter.bin(SelectedInstructionKind::BitwiseAndI64, p00, mask32)?;
    let mid_lo_sh = emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, mid, c32)?;
    let low_limb = emitter.bin(SelectedInstructionKind::BitwiseOrI64, p00_lo, mid_lo_sh)?;

    let p01_hi = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, p01, c32)?;
    let p10_hi = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, p10, c32)?;
    let mid_hi = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, mid, c32)?;
    let hi_a = emitter.bin(SelectedInstructionKind::WrappingAddI64, p11, p01_hi)?;
    let hi_b = emitter.bin(SelectedInstructionKind::WrappingAddI64, hi_a, p10_hi)?;
    let high_limb = emitter.bin(SelectedInstructionKind::WrappingAddI64, hi_b, mid_hi)?;
    Ok((low_limb, high_limb))
}

pub(crate) fn emit_multiply(
    row: &EmissionRow<'_>,
    left: ValueId,
    right: ValueId,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(left)
        .ok_or_else(SelectedInstructionError::custody)?;
    let (b_slot, _) = builder
        .resolve_wide(right)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);
    let bytes = slot_bytes(integer);
    let signed = integer.sign() == IntegerSign::Signed;
    let need_full = matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping);

    let mut emitter = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_orig = emitter.slot_addr(a_slot)?;
    let b_orig = emitter.slot_addr(b_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;

    // Modulo 2^128, the high-high term vanishes. The low words are
    // unsigned even for signed two's-complement operands.
    if integer.bits() == 128 && !need_full {
        use SelectedInstructionKind::{MultiplyHighU64, WrappingAddI64, WrappingMultiplyI64};
        let [left_low, xh] = emitter.pair_input(left, a_orig)?;
        let [right_low, yh] = emitter.pair_input(right, b_orig)?;
        let x_ext = emitter.pair(left).and_then(|pair| pair.extension);
        let y_ext = emitter.pair(right).and_then(|pair| pair.extension);
        let signed_product = x_ext == Some(IntegerSign::Signed)
            && x_ext == y_ext
            && emitter.builder.environment.target().architecture == target::Architecture::X86_64;
        let key = emitter.builder.constraints.remainder_u64;
        let (product_low, product_high) =
            if emitter.builder.environment.target().architecture == target::Architecture::X86_64 {
                // MUL produces both halves. Copy out of the fixed registers
                // promptly so the next multiply can reuse them.
                // A shared pair may feed many products, including x*x. Only
                // the transient left input should be pinned to RAX.
                let pinned = if emitter.pair(left).is_some() {
                    let pinned = emitter.reg()?;
                    emitter
                        .builder
                        .emit_copy_i64(left_low, pinned, Default::default())?;
                    pinned
                } else {
                    left_low
                };
                let low_fixed = emitter.reg()?;
                let high_fixed = emitter.reg()?;
                let prov = emitter.take_provenance();
                emitter.builder.emit_integer(
                    if signed_product {
                        SelectedInstructionKind::MultiplyHighI64
                    } else {
                        MultiplyHighU64
                    },
                    key,
                    &[pinned, right_low, low_fixed, high_fixed],
                    prov,
                )?;
                let low_limb = emitter.reg()?;
                emitter
                    .builder
                    .emit_copy_i64(low_fixed, low_limb, Default::default())?;
                let high_limb = emitter.reg()?;
                emitter
                    .builder
                    .emit_copy_i64(high_fixed, high_limb, Default::default())?;
                (low_limb, high_limb)
            } else {
                let low_limb = emitter.bin(WrappingMultiplyI64, left_low, right_low)?;
                let high_limb = emitter.reg()?;
                let prov = emitter.take_provenance();
                emitter.builder.emit_integer(
                    MultiplyHighU64,
                    key,
                    &[left_low, right_low, high_limb],
                    prov,
                )?;
                (low_limb, high_limb)
            };
        // Form the two cross products independently of the fixed high
        // output, and omit a term only when its high factor is known zero.
        let high = if signed_product {
            product_high
        } else {
            let xy = if y_ext == Some(IntegerSign::Unsigned) {
                None
            } else {
                Some(emitter.bin(WrappingMultiplyI64, left_low, yh)?)
            };
            let yx = if x_ext == Some(IntegerSign::Unsigned) {
                None
            } else {
                Some(emitter.bin(WrappingMultiplyI64, right_low, xh)?)
            };
            match (xy, yx) {
                (Some(first_cross), Some(second_cross)) => {
                    let cross = emitter.bin(WrappingAddI64, first_cross, second_cross)?;
                    emitter.bin(WrappingAddI64, product_high, cross)?
                }
                (Some(cross), None) | (None, Some(cross)) => {
                    emitter.bin(WrappingAddI64, product_high, cross)?
                }
                (None, None) => product_high,
            }
        };
        emitter.pair_output(result.value, destination_pointer, product_low, high)?;
        builder.wide_definitions.push((
            result.value,
            destination_slot,
            result.definition_site,
            integer,
        ));
        return Ok(());
    }

    let (a_ptr, b_ptr, result_neg) = if need_full && signed {
        let (_, ua_ptr) = emitter.alloc_scratch(bytes)?;
        let (_, ub_ptr) = emitter.alloc_scratch(bytes)?;
        emitter.copy_limbs(a_orig, ua_ptr, limb_count)?;
        emitter.copy_limbs(b_orig, ub_ptr, limb_count)?;
        let sa = emitter.sign_bit(a_orig, integer)?;
        let sb = emitter.sign_bit(b_orig, integer)?;
        let rneg = emitter.bin(SelectedInstructionKind::BitwiseXorI64, sa, sb)?;
        let prov = emitter.provenance.clone();
        let next_slot = &mut emitter.next_scratch_slot;
        operation_control::when_nonzero(emitter.builder, row, sa, |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub, ua_ptr, limb_count)?;
            *next_slot = sub.next_scratch_slot;
            Ok(())
        })?;
        operation_control::when_nonzero(emitter.builder, row, sb, |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub, ub_ptr, limb_count)?;
            *next_slot = sub.next_scratch_slot;
            Ok(())
        })?;
        (ua_ptr, ub_ptr, Some(rneg))
    } else {
        (a_orig, b_orig, None)
    };

    let prod_limbs = if need_full {
        limb_count * 2
    } else {
        limb_count
    };
    let (_, prod_pointer) = emitter.alloc_scratch(prod_limbs * 8)?;
    let zero = emitter.const_u64(0)?;
    emitter.fill_limbs(prod_pointer, 0, prod_limbs, zero)?;

    // state_ptr: [0]=i, [8]=j, [16]=carry
    let (_, state_pointer) = emitter.alloc_scratch(24)?;
    emitter.store_u64(state_pointer, 0, zero)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub.load_u64(state_pointer, 0)?;
            let limit = sub.const_u64(u64::from(limb_count))?;
            let cond = sub.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let zero = sub.const_u64(0)?;
            sub.store_u64(state_pointer, 8, zero)?;
            sub.store_u64(state_pointer, 16, zero)?;
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let limb_index = sub_emitter.load_u64(state_pointer, 0)?;
                    let inner_index = sub_emitter.load_u64(state_pointer, 8)?;
                    let j_limit = if need_full {
                        sub_emitter.const_u64(u64::from(limb_count))?
                    } else {
                        let nn = sub_emitter.const_u64(u64::from(limb_count))?;
                        sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            nn,
                            limb_index,
                        )?
                    };
                    let cond = sub_emitter.ult(inner_index, j_limit)?;
                    Ok(cond)
                },
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let limb_index = sub_emitter.load_u64(state_pointer, 0)?;
                    let inner_index = sub_emitter.load_u64(state_pointer, 8)?;
                    let carry = sub_emitter.load_u64(state_pointer, 16)?;
                    let av = sub_emitter.load_limb(a_ptr, limb_index)?;
                    let bv = sub_emitter.load_limb(b_ptr, inner_index)?;
                    let (low_limb, high_limb) = mul64_wide(&mut sub_emitter, av, bv)?;
                    let ij = sub_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        limb_index,
                        inner_index,
                    )?;
                    let current_product = sub_emitter.load_limb(prod_pointer, ij)?;

                    let sum1 = sub_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        current_product,
                        low_limb,
                    )?;
                    let c1 = sub_emitter.ult(sum1, current_product)?;
                    let sum2 =
                        sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, sum1, carry)?;
                    let c2 = sub_emitter.ult(sum2, sum1)?;
                    let hi1 =
                        sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, high_limb, c1)?;
                    let next_carry =
                        sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, hi1, c2)?;

                    sub_emitter.store_limb(prod_pointer, ij, sum2)?;
                    sub_emitter.store_u64(state_pointer, 16, next_carry)?;
                    let one = sub_emitter.const_u64(1)?;
                    let nj = sub_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        inner_index,
                        one,
                    )?;
                    sub_emitter.store_u64(state_pointer, 8, nj)?;
                    Ok(())
                },
            )?;
            if need_full {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(state_pointer, 0)?;
                let nn = sub_emitter.const_u64(u64::from(limb_count))?;
                let i_plus_n =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, nn)?;
                let carry = sub_emitter.load_u64(state_pointer, 16)?;
                sub_emitter.store_limb(prod_pointer, i_plus_n, carry)?;
            }
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub_emitter.load_u64(state_pointer, 0)?;
            let one = sub_emitter.const_u64(1)?;
            let ni = sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub_emitter.store_u64(state_pointer, 0, ni)?;
            Ok(())
        },
    )?;

    if !need_full {
        emitter.copy_limbs(prod_pointer, destination_pointer, limb_count)?;
        emitter.canonicalize_top_limb(destination_pointer, integer)?;
        builder.wide_definitions.push((
            result.value,
            destination_slot,
            result.definition_site,
            integer,
        ));
        return Ok(());
    }

    // Check overflow on the 2*n-limb unsigned product `prod_ptr`:
    // 1) Any upper limb prod[n..2*n] != 0 -> overflow.
    let (_, ovf_state) = emitter.alloc_scratch(16)?; // [0]=idx, [8]=ovf
    let n_reg = emitter.const_u64(u64::from(limb_count))?;
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(ovf_state, 0, n_reg)?;
    emitter.store_u64(ovf_state, 8, zero)?;
    let prov2 = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
            let limb_index = sub_emitter.load_u64(ovf_state, 0)?;
            let limit = sub_emitter.const_u64(u64::from(prod_limbs))?;
            let cond = sub_emitter.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
            let limb_index = sub_emitter.load_u64(ovf_state, 0)?;
            let limb_value = sub_emitter.load_limb(prod_pointer, limb_index)?;
            let zero = sub_emitter.const_u64(0)?;
            let nz = sub_emitter.ne(limb_value, zero)?;
            let current_overflow = sub_emitter.load_u64(ovf_state, 8)?;
            let next =
                sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, current_overflow, nz)?;
            sub_emitter.store_u64(ovf_state, 8, next)?;
            let one = sub_emitter.const_u64(1)?;
            let ni = sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub_emitter.store_u64(ovf_state, 0, ni)?;
            Ok(())
        },
    )?;

    let remainder_bits = integer.bits() % 64;
    if !signed {
        if remainder_bits != 0 {
            let top = emitter.load_u64(prod_pointer, (limb_count - 1) * 8)?;
            let sh = emitter.const_u64(u64::from(remainder_bits))?;
            let high_bits = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, top, sh)?;
            let zero = emitter.const_u64(0)?;
            let hi_nz = emitter.ne(high_bits, zero)?;
            let current_overflow = emitter.load_u64(ovf_state, 8)?;
            let next = emitter.bin(
                SelectedInstructionKind::BitwiseOrI64,
                current_overflow,
                hi_nz,
            )?;
            emitter.store_u64(ovf_state, 8, next)?;
        }
    } else {
        // Signed magnitude limit: 2^(W-1) if result_neg == 1, else 2^(W-1) - 1.
        let rneg = result_neg.ok_or_else(SelectedInstructionError::custody)?;
        let top = emitter.load_u64(prod_pointer, (limb_count - 1) * 8)?;
        let limit_top = if remainder_bits == 0 {
            1u64 << 63
        } else {
            1u64 << (remainder_bits - 1)
        };
        let limit_register = emitter.const_u64(limit_top)?;
        // If top > limit_top -> overflow.
        let above_limit = emitter.ult(limit_register, top)?;
        let current_overflow = emitter.load_u64(ovf_state, 8)?;
        let next = emitter.bin(
            SelectedInstructionKind::BitwiseOrI64,
            current_overflow,
            above_limit,
        )?;
        emitter.store_u64(ovf_state, 8, next)?;

        // If top == limit_top: valid ONLY if rneg == 1 AND all lower limbs [0..n-1] == 0.
        let at_limit = emitter.eq(top, limit_register)?;
        let prov3 = emitter.provenance.clone();
        let s3 = &mut emitter.next_scratch_slot;
        operation_control::when_nonzero(emitter.builder, row, at_limit, |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
            sub_emitter.next_scratch_slot = *s3;
            let zero = sub_emitter.const_u64(0)?;
            let not_neg = sub_emitter.eq(rneg, zero)?;
            let (_, low_state) = sub_emitter.alloc_scratch(16)?;
            sub_emitter.store_u64(low_state, 0, zero)?;
            sub_emitter.store_u64(low_state, 8, not_neg)?;
            let p4 = sub_emitter.provenance.clone();
            operation_control::while_nonzero(
                sub_emitter.builder,
                row,
                |builder| {
                    let mut inner_emitter = WideEmitter::sub(builder, row, p4.clone(), 0);
                    let limb_index = inner_emitter.load_u64(low_state, 0)?;
                    let limit = inner_emitter.const_u64(u64::from(limb_count - 1))?;
                    let cond = inner_emitter.ult(limb_index, limit)?;
                    Ok(cond)
                },
                |builder| {
                    let mut inner_emitter = WideEmitter::sub(builder, row, p4.clone(), 0);
                    let limb_index = inner_emitter.load_u64(low_state, 0)?;
                    let limb_value = inner_emitter.load_limb(prod_pointer, limb_index)?;
                    let zero = inner_emitter.const_u64(0)?;
                    let nz = inner_emitter.ne(limb_value, zero)?;
                    let current_flag = inner_emitter.load_u64(low_state, 8)?;
                    let next_flag = inner_emitter.bin(
                        SelectedInstructionKind::BitwiseOrI64,
                        current_flag,
                        nz,
                    )?;
                    inner_emitter.store_u64(low_state, 8, next_flag)?;
                    let one = inner_emitter.const_u64(1)?;
                    let ni = inner_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        limb_index,
                        one,
                    )?;
                    inner_emitter.store_u64(low_state, 0, ni)?;
                    Ok(())
                },
            )?;
            let bad = sub_emitter.load_u64(low_state, 8)?;
            let current_overflow = sub_emitter.load_u64(ovf_state, 8)?;
            let next =
                sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, current_overflow, bad)?;
            sub_emitter.store_u64(ovf_state, 8, next)?;
            *s3 = sub_emitter.next_scratch_slot;
            Ok(())
        })?;
    }

    let ovf = emitter.load_u64(ovf_state, 8)?;
    if policy == WidePolicy::Trapping {
        emitter.trap_if_nonzero(ovf)?;
        emitter.copy_limbs(prod_pointer, destination_pointer, limb_count)?;
        if let Some(rneg) = result_neg {
            let prov3 = emitter.provenance.clone();
            let s3 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, rneg, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
                sub_emitter.next_scratch_slot = *s3;
                emit_negate_in_place(&mut sub_emitter, destination_pointer, limb_count)?;
                *s3 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        }
    } else {
        // Saturating
        emitter.copy_limbs(prod_pointer, destination_pointer, limb_count)?;
        if let Some(rneg) = result_neg {
            let prov3 = emitter.provenance.clone();
            let s3 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, rneg, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
                sub_emitter.next_scratch_slot = *s3;
                emit_negate_in_place(&mut sub_emitter, destination_pointer, limb_count)?;
                *s3 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        }
        let prov3 = emitter.provenance.clone();
        let s3 = &mut emitter.next_scratch_slot;
        operation_control::when_nonzero(emitter.builder, row, ovf, |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov3.clone(), 0);
            sub_emitter.next_scratch_slot = *s3;
            if let Some(rneg) = result_neg {
                let zero = sub_emitter.const_u64(0)?;
                let is_pos = sub_emitter.eq(rneg, zero)?;
                let p4 = sub_emitter.provenance.clone();
                let s4 = &mut sub_emitter.next_scratch_slot;
                operation_control::when_nonzero(sub_emitter.builder, row, rneg, |builder| {
                    let mut inner_emitter = WideEmitter::sub(builder, row, p4.clone(), 0);
                    inner_emitter.next_scratch_slot = *s4;
                    inner_emitter.write_min(destination_pointer, integer)?;
                    *s4 = inner_emitter.next_scratch_slot;
                    Ok(())
                })?;
                operation_control::when_nonzero(sub_emitter.builder, row, is_pos, |builder| {
                    let mut inner_emitter = WideEmitter::sub(builder, row, p4.clone(), 0);
                    inner_emitter.next_scratch_slot = *s4;
                    inner_emitter.write_max(destination_pointer, integer)?;
                    *s4 = inner_emitter.next_scratch_slot;
                    Ok(())
                })?;
            } else {
                sub_emitter.write_max(destination_pointer, integer)?;
            }
            *s3 = sub_emitter.next_scratch_slot;
            Ok(())
        })?;
    }

    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}

/// Unsigned restoring binary long division over `W` bits with `rem_carry` bit.
pub(crate) fn emit_div_rem(
    row: &EmissionRow<'_>,
    left: ValueId,
    right: ValueId,
    is_rem: bool,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(left)
        .ok_or_else(SelectedInstructionError::custody)?;
    let (b_slot, _) = builder
        .resolve_wide(right)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);
    let bytes = slot_bytes(integer);
    let bits = u64::from(integer.bits());
    let signed = integer.sign() == IntegerSign::Signed;

    let mut emitter = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_orig = emitter.slot_addr(a_slot)?;
    let b_orig = emitter.slot_addr(b_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;

    // Check b == 0 for Trapping.
    if policy == WidePolicy::Trapping {
        let (_, zstate) = emitter.alloc_scratch(16)?; // [0]=idx, [8]=or_acc
        let zero = emitter.const_u64(0)?;
        emitter.store_u64(zstate, 0, zero)?;
        emitter.store_u64(zstate, 8, zero)?;
        let prov = emitter.provenance.clone();
        operation_control::while_nonzero(
            emitter.builder,
            row,
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(zstate, 0)?;
                let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                let cond = sub_emitter.ult(limb_index, limit)?;
                Ok(cond)
            },
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(zstate, 0)?;
                let limb_value = sub_emitter.load_limb(b_orig, limb_index)?;
                let accumulator = sub_emitter.load_u64(zstate, 8)?;
                let next = sub_emitter.bin(
                    SelectedInstructionKind::BitwiseOrI64,
                    accumulator,
                    limb_value,
                )?;
                sub_emitter.store_u64(zstate, 8, next)?;
                let one = sub_emitter.const_u64(1)?;
                let ni =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(zstate, 0, ni)?;
                Ok(())
            },
        )?;
        let or_acc = emitter.load_u64(zstate, 8)?;
        let zero = emitter.const_u64(0)?;
        let is_zero = emitter.eq(or_acc, zero)?;
        emitter.trap_if_nonzero(is_zero)?;
    }

    // Check signed MIN / -1 (or MIN % -1) for Trapping / Saturating / Wrapping.
    let min_div_neg1 = if signed && policy != WidePolicy::Exact {
        let (_, mstate) = emitter.alloc_scratch(16)?; // [0]=idx, [8]=ok (1 while matching)
        let zero = emitter.const_u64(0)?;
        let one = emitter.const_u64(1)?;
        emitter.store_u64(mstate, 0, zero)?;
        emitter.store_u64(mstate, 8, one)?;
        let rem_bits = integer.bits() % 64;
        let min_top = if rem_bits == 0 {
            1u64 << 63
        } else {
            !((1u64 << (rem_bits - 1)) - 1)
        };
        let prov = emitter.provenance.clone();
        operation_control::while_nonzero(
            emitter.builder,
            row,
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(mstate, 0)?;
                let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                let cond = sub_emitter.ult(limb_index, limit)?;
                Ok(cond)
            },
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(mstate, 0)?;
                let av = sub_emitter.load_limb(a_orig, limb_index)?;
                let bv = sub_emitter.load_limb(b_orig, limb_index)?;
                let neg1 = sub_emitter.const_u64(u64::MAX)?;
                let b_ok = sub_emitter.eq(bv, neg1)?;
                let last_index = sub_emitter.const_u64(u64::from(limb_count - 1))?;
                let is_last = sub_emitter.eq(limb_index, last_index)?;
                let exp_a = {
                    let zero = sub_emitter.const_u64(0)?;
                    let mt = sub_emitter.const_u64(min_top)?;
                    // select: is_last ? min_top : 0
                    let mask = sub_emitter.bin(
                        SelectedInstructionKind::WrappingSubtractI64,
                        zero,
                        is_last,
                    )?;
                    sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, mt, mask)?
                };
                let a_ok = sub_emitter.eq(av, exp_a)?;
                let both = sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, a_ok, b_ok)?;
                let current_match = sub_emitter.load_u64(mstate, 8)?;
                let next =
                    sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, current_match, both)?;
                sub_emitter.store_u64(mstate, 8, next)?;
                let one = sub_emitter.const_u64(1)?;
                let ni =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(mstate, 0, ni)?;
                Ok(())
            },
        )?;
        let hit = emitter.load_u64(mstate, 8)?;
        if policy == WidePolicy::Trapping {
            emitter.trap_if_nonzero(hit)?;
        }
        Some(hit)
    } else {
        None
    };

    // Prepare unsigned magnitudes ua, ub and remember operand signs.
    let (_, ua_ptr) = emitter.alloc_scratch(bytes)?;
    let (_, ub_ptr) = emitter.alloc_scratch(bytes)?;
    emitter.copy_limbs(a_orig, ua_ptr, limb_count)?;
    emitter.copy_limbs(b_orig, ub_ptr, limb_count)?;

    let (sa, sb) = if signed {
        let sa = emitter.sign_bit(a_orig, integer)?;
        let sb = emitter.sign_bit(b_orig, integer)?;
        let prov = emitter.provenance.clone();
        let next_slot = &mut emitter.next_scratch_slot;
        operation_control::when_nonzero(emitter.builder, row, sa, |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub_emitter.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub_emitter, ua_ptr, limb_count)?;
            *next_slot = sub_emitter.next_scratch_slot;
            Ok(())
        })?;
        operation_control::when_nonzero(emitter.builder, row, sb, |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub_emitter.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub_emitter, ub_ptr, limb_count)?;
            *next_slot = sub_emitter.next_scratch_slot;
            Ok(())
        })?;
        // Mask top limb of unsigned magnitudes to W bits (handles non-64-multiple signed MIN).
        let rem_bits = integer.bits() % 64;
        if rem_bits != 0 {
            let mask = emitter.const_u64((1u64 << rem_bits) - 1)?;
            let ta = emitter.load_u64(ua_ptr, (limb_count - 1) * 8)?;
            let ta = emitter.bin(SelectedInstructionKind::BitwiseAndI64, ta, mask)?;
            emitter.store_u64(ua_ptr, (limb_count - 1) * 8, ta)?;
            let tb = emitter.load_u64(ub_ptr, (limb_count - 1) * 8)?;
            let tb = emitter.bin(SelectedInstructionKind::BitwiseAndI64, tb, mask)?;
            emitter.store_u64(ub_ptr, (limb_count - 1) * 8, tb)?;
        }
        (Some(sa), Some(sb))
    } else {
        (None, None)
    };

    let (_, quotient_pointer) = emitter.alloc_scratch(bytes)?;
    let (_, rem_pointer) = emitter.alloc_scratch(bytes)?;
    let zero = emitter.const_u64(0)?;
    emitter.fill_limbs(quotient_pointer, 0, limb_count, zero)?;
    emitter.fill_limbs(rem_pointer, 0, limb_count, zero)?;

    // dstate: [0]=k (0..W), [8]=j (inner loop idx), [16]=carry/borrow, [24]=cmp_state (0=eq, 1=lt, 2=gt)
    let (_, dstate) = emitter.alloc_scratch(32)?;
    emitter.store_u64(dstate, 0, zero)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let bit_index = sub_emitter.load_u64(dstate, 0)?;
            let limit = sub_emitter.const_u64(bits)?;
            let cond = sub_emitter.ult(bit_index, limit)?;
            Ok(cond)
        },
        |builder| {
            // bit = (W - 1) - k
            let (limb_idx, bit_pos) = {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let bit_index = sub_emitter.load_u64(dstate, 0)?;
                let wm1 = sub_emitter.const_u64(bits - 1)?;
                let bit = sub_emitter.bin(
                    SelectedInstructionKind::WrappingSubtractI64,
                    wm1,
                    bit_index,
                )?;
                let c6 = sub_emitter.const_u64(6)?;
                let m63 = sub_emitter.const_u64(63)?;
                let limb_idx =
                    sub_emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, bit, c6)?;
                let bit_pos = sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, bit, m63)?;
                let aw = sub_emitter.load_limb(ua_ptr, limb_idx)?;
                let shifted =
                    sub_emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, aw, bit_pos)?;
                let one = sub_emitter.const_u64(1)?;
                let bit_val =
                    sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, shifted, one)?;
                let zero = sub_emitter.const_u64(0)?;
                sub_emitter.store_u64(dstate, 8, zero)?;
                sub_emitter.store_u64(dstate, 16, bit_val)?;
                (limb_idx, bit_pos)
            };

            // 1) Shift rem left by 1 bit, bringing in bit_val at LSB; final carry stays in dstate[16].
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let inner_index = sub_emitter.load_u64(dstate, 8)?;
                    let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                    let cond = sub_emitter.ult(inner_index, limit)?;
                    Ok(cond)
                },
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let inner_index = sub_emitter.load_u64(dstate, 8)?;
                    let cin = sub_emitter.load_u64(dstate, 16)?;
                    let rv = sub_emitter.load_limb(rem_pointer, inner_index)?;
                    let c63 = sub_emitter.const_u64(63)?;
                    let one = sub_emitter.const_u64(1)?;
                    let cout =
                        sub_emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, rv, c63)?;
                    let shl =
                        sub_emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, rv, one)?;
                    let new_r = sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, shl, cin)?;
                    sub_emitter.store_limb(rem_pointer, inner_index, new_r)?;
                    sub_emitter.store_u64(dstate, 16, cout)?;
                    let nj = sub_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        inner_index,
                        one,
                    )?;
                    sub_emitter.store_u64(dstate, 8, nj)?;
                    Ok(())
                },
            )?;

            // 2) Compare (rem_carry, rem) >= ub from MSB down to LSB.
            {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let rem_carry = sub_emitter.load_u64(dstate, 16)?;
                let zero = sub_emitter.const_u64(0)?;
                let two = sub_emitter.const_u64(2)?;
                // If rem_carry != 0, start cmp_state = 2 (gt), else 0 (eq).
                let init_cmp = sub_emitter.bin(
                    SelectedInstructionKind::WrappingMultiplyI64,
                    rem_carry,
                    two,
                )?;
                sub_emitter.store_u64(dstate, 24, init_cmp)?;
                let nn = sub_emitter.const_u64(u64::from(limb_count))?;
                sub_emitter.store_u64(dstate, 8, nn)?;
                let _ = zero;
            }
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let inner_index = sub_emitter.load_u64(dstate, 8)?;
                    let cmp = sub_emitter.load_u64(dstate, 24)?;
                    let zero = sub_emitter.const_u64(0)?;
                    let j_nz = sub_emitter.ne(inner_index, zero)?;
                    let cmp_eq = sub_emitter.eq(cmp, zero)?;
                    let cond =
                        sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, j_nz, cmp_eq)?;
                    Ok(cond)
                },
                |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let inner_index = sub_emitter.load_u64(dstate, 8)?;
                    let one = sub_emitter.const_u64(1)?;
                    let limb_index = sub_emitter.bin(
                        SelectedInstructionKind::WrappingSubtractI64,
                        inner_index,
                        one,
                    )?;
                    sub_emitter.store_u64(dstate, 8, limb_index)?;
                    let rv = sub_emitter.load_limb(rem_pointer, limb_index)?;
                    let bv = sub_emitter.load_limb(ub_ptr, limb_index)?;
                    let lt = sub_emitter.ult(rv, bv)?;
                    let gt = sub_emitter.ult(bv, rv)?;
                    let two = sub_emitter.const_u64(2)?;
                    let gt2 =
                        sub_emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, gt, two)?;
                    let st = sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, lt, gt2)?;
                    sub_emitter.store_u64(dstate, 24, st)?;
                    Ok(())
                },
            )?;

            // 3) If cmp_state != 1 (i.e. rem >= ub): rem -= ub, quot[limb_idx] |= 1 << bit_pos.
            let ge = {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let cmp = sub_emitter.load_u64(dstate, 24)?;
                let one = sub_emitter.const_u64(1)?;
                sub_emitter.ne(cmp, one)?
            };
            operation_control::when_nonzero(builder, row, ge, |builder| {
                {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let zero = sub_emitter.const_u64(0)?;
                    sub_emitter.store_u64(dstate, 8, zero)?;
                    sub_emitter.store_u64(dstate, 16, zero)?;
                }
                operation_control::while_nonzero(
                    builder,
                    row,
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let inner_index = sub_emitter.load_u64(dstate, 8)?;
                        let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                        let cond = sub_emitter.ult(inner_index, limit)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let inner_index = sub_emitter.load_u64(dstate, 8)?;
                        let bin = sub_emitter.load_u64(dstate, 16)?;
                        let rv = sub_emitter.load_limb(rem_pointer, inner_index)?;
                        let bv = sub_emitter.load_limb(ub_ptr, inner_index)?;
                        let d1 = sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            rv,
                            bv,
                        )?;
                        let b1 = sub_emitter.ult(rv, bv)?;
                        let d2 = sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            d1,
                            bin,
                        )?;
                        let b2 = sub_emitter.ult(d1, bin)?;
                        let bout =
                            sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
                        sub_emitter.store_limb(rem_pointer, inner_index, d2)?;
                        sub_emitter.store_u64(dstate, 16, bout)?;
                        let one = sub_emitter.const_u64(1)?;
                        let nj = sub_emitter.bin(
                            SelectedInstructionKind::WrappingAddI64,
                            inner_index,
                            one,
                        )?;
                        sub_emitter.store_u64(dstate, 8, nj)?;
                        Ok(())
                    },
                )?;
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let one = sub_emitter.const_u64(1)?;
                let mask =
                    sub_emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, one, bit_pos)?;
                let qv = sub_emitter.load_limb(quotient_pointer, limb_idx)?;
                let qv = sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, qv, mask)?;
                sub_emitter.store_limb(quotient_pointer, limb_idx, qv)?;
                Ok(())
            })?;

            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let bit_index = sub_emitter.load_u64(dstate, 0)?;
            let one = sub_emitter.const_u64(1)?;
            let nk = sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, bit_index, one)?;
            sub_emitter.store_u64(dstate, 0, nk)?;
            Ok(())
        },
    )?;

    if !is_rem {
        emitter.copy_limbs(quotient_pointer, destination_pointer, limb_count)?;
        if let (Some(sa), Some(sb)) = (sa, sb) {
            let neg_q = emitter.bin(SelectedInstructionKind::BitwiseXorI64, sa, sb)?;
            let prov2 = emitter.provenance.clone();
            let s2 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, neg_q, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub_emitter.next_scratch_slot = *s2;
                emit_negate_in_place(&mut sub_emitter, destination_pointer, limb_count)?;
                *s2 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        }
    } else {
        emitter.copy_limbs(rem_pointer, destination_pointer, limb_count)?;
        if let Some(sa) = sa {
            let prov2 = emitter.provenance.clone();
            let s2 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, sa, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub_emitter.next_scratch_slot = *s2;
                emit_negate_in_place(&mut sub_emitter, destination_pointer, limb_count)?;
                *s2 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    if let Some(hit) = min_div_neg1 {
        if policy == WidePolicy::Saturating && !is_rem {
            let prov2 = emitter.provenance.clone();
            let s2 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, hit, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub_emitter.next_scratch_slot = *s2;
                sub_emitter.write_max(destination_pointer, integer)?;
                *s2 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        } else if is_rem {
            let prov2 = emitter.provenance.clone();
            let s2 = &mut emitter.next_scratch_slot;
            operation_control::when_nonzero(emitter.builder, row, hit, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub_emitter.next_scratch_slot = *s2;
                let zero = sub_emitter.const_u64(0)?;
                sub_emitter.fill_limbs(destination_pointer, 0, limb_count, zero)?;
                *s2 = sub_emitter.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    emitter.canonicalize_top_limb(destination_pointer, integer)?;
    builder.wide_definitions.push((
        result.value,
        destination_slot,
        result.definition_site,
        integer,
    ));
    Ok(())
}
