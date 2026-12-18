// Lowers N-limb constants, bitwise ops, addition, subtraction, multiplication, division, and remainder for `65..=4096`-bit fixed integers.

use super::{WideEmitter, ensure_wide_slot, limbs, slot_bytes};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, IntegerSign, SelectedInstructionKind, VirtualRegisterId, operation_control,
};
use legalized_operations::{LegalizedScalarInstruction, LegalizedValueDefinition};
use semantic_vocabulary::{ClosedIntegerType, IntegerValue, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WidePolicy {
    Exact,
    Wrapping,
    Saturating,
    Trapping,
}

pub(crate) fn emit_constant(
    row: &LegalizedScalarInstruction,
    value: IntegerValue,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let slot = ensure_wide_slot(builder, result.value, integer);
    let mut e = WideEmitter::new(builder, row, vec![result.value]);
    let dst_ptr = e.slot_addr(slot)?;
    let n = limbs(integer);
    let (lo, hi, ext) = match value {
        IntegerValue::Unsigned(v) => (v as u64, (v >> 64) as u64, 0u64),
        IntegerValue::Signed(v) => {
            let bits = v as u128;
            let ext = if v < 0 { u64::MAX } else { 0u64 };
            (bits as u64, (bits >> 64) as u64, ext)
        }
    };
    let lo_reg = e.const_u64(lo)?;
    e.store_u64(dst_ptr, 0, lo_reg)?;
    let hi_reg = e.const_u64(hi)?;
    e.store_u64(dst_ptr, 8, hi_reg)?;
    if integer.bits() == 128 {
        let extension = if hi == 0 {
            Some(IntegerSign::Unsigned)
        } else if hi == u64::MAX && lo >> 63 == 1 {
            Some(IntegerSign::Signed)
        } else {
            None
        };
        e.remember_pair(result.value, [lo_reg, hi_reg], extension);
    }
    if n > 2 {
        let ext_reg = e.const_u64(ext)?;
        e.fill_limbs(dst_ptr, 2, n, ext_reg)?;
    }
    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, slot, result.definition_site, integer));
    Ok(())
}

pub(crate) fn emit_bitwise_binary(
    row: &LegalizedScalarInstruction,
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
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);

    let mut e = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_ptr = e.slot_addr(a_slot)?;
    let b_ptr = e.slot_addr(b_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;
    if integer.bits() == 128 {
        let [a, b] = e.pair_input(left, a_ptr)?;
        let [c, d] = e.pair_input(right, b_ptr)?;
        let lo = e.bin(kind, a, c)?;
        let hi = e.bin(kind, b, d)?;
        e.pair_output(result.value, dst_ptr, lo, hi)?;
        builder
            .wide_definitions
            .push((result.value, dst_slot, result.definition_site, integer));
        return Ok(());
    }
    let (_, idx_ptr) = e.alloc_scratch(8)?;
    let zero = e.const_u64(0)?;
    e.store_u64(idx_ptr, 0, zero)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(idx_ptr, 0)?;
            let limit = sub.const_u64(u64::from(n))?;
            let cond = sub.ult(i, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(idx_ptr, 0)?;
            let av = sub.load_limb(a_ptr, i)?;
            let bv = sub.load_limb(b_ptr, i)?;
            let rv = sub.bin(kind, av, bv)?;
            sub.store_limb(dst_ptr, i, rv)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            sub.store_u64(idx_ptr, 0, ni)?;
            Ok(())
        },
    )?;
    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}

pub(crate) fn emit_bitwise_not(
    row: &LegalizedScalarInstruction,
    operand: ValueId,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (a_slot, _) = builder
        .resolve_wide(operand)
        .ok_or_else(SelectedInstructionError::custody)?;
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);

    let mut e = WideEmitter::new(builder, row, vec![operand, result.value]);
    let a_ptr = e.slot_addr(a_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;
    let (_, idx_ptr) = e.alloc_scratch(8)?;
    let zero = e.const_u64(0)?;
    e.store_u64(idx_ptr, 0, zero)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(idx_ptr, 0)?;
            let limit = sub.const_u64(u64::from(n))?;
            let cond = sub.ult(i, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(idx_ptr, 0)?;
            let av = sub.load_limb(a_ptr, i)?;
            let rv = sub.not(av)?;
            sub.store_limb(dst_ptr, i, rv)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            sub.store_u64(idx_ptr, 0, ni)?;
            Ok(())
        },
    )?;
    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}

/// Negate `n` limbs in-place at `ptr` (`0 - x` modulo `2^(64*n)`).
pub(crate) fn emit_negate_in_place(
    e: &mut WideEmitter<'_, '_>,
    ptr: VirtualRegisterId,
    n: u32,
) -> Result<(), SelectedInstructionError> {
    let (_, state_ptr) = e.alloc_scratch(16)?; // [0]: idx, [8]: borrow
    let zero = e.const_u64(0)?;
    e.store_u64(state_ptr, 0, zero)?;
    e.store_u64(state_ptr, 8, zero)?;
    let row = e.row;
    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(state_ptr, 0)?;
            let limit = sub.const_u64(u64::from(n))?;
            let cond = sub.ult(i, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(state_ptr, 0)?;
            let bin = sub.load_u64(state_ptr, 8)?;
            let x = sub.load_limb(ptr, i)?;
            let z = sub.const_u64(0)?;
            let d1 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, z, x)?;
            let b1 = sub.ne(x, z)?;
            let d2 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, d1, bin)?;
            let b2 = sub.ult(d1, bin)?;
            let bout = sub.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
            sub.store_limb(ptr, i, d2)?;
            sub.store_u64(state_ptr, 8, bout)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            sub.store_u64(state_ptr, 0, ni)?;
            Ok(())
        },
    )
}

pub(crate) fn emit_add_sub(
    row: &LegalizedScalarInstruction,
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
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);
    let signed = integer.sign() == IntegerSign::Signed;

    let mut e = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_ptr = e.slot_addr(a_slot)?;
    let b_ptr = e.slot_addr(b_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;
    // A full two-word result only needs the carry from the low word.
    if integer.bits() == 128 && matches!(policy, WidePolicy::Wrapping | WidePolicy::Exact) {
        use SelectedInstructionKind::{WrappingAddI64, WrappingSubtractI64};
        let op = if is_sub {
            WrappingSubtractI64
        } else {
            WrappingAddI64
        };
        let [x, xh] = e.pair_input(left, a_ptr)?;
        let [y, yh] = e.pair_input(right, b_ptr)?;
        let lo = e.bin(op, x, y)?;
        let carry = if is_sub { e.ult(x, y)? } else { e.ult(lo, x)? };
        let high = e.bin(op, xh, yh)?;
        let hi = e.bin(op, high, carry)?;
        e.pair_output(result.value, dst_ptr, lo, hi)?;
        builder
            .wide_definitions
            .push((result.value, dst_slot, result.definition_site, integer));
        return Ok(());
    }
    let (_, state_ptr) = e.alloc_scratch(16)?; // [0]: idx, [8]: carry/borrow
    let zero = e.const_u64(0)?;
    e.store_u64(state_ptr, 0, zero)?;
    e.store_u64(state_ptr, 8, zero)?;

    let sa = if signed && matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        Some(e.sign_bit(a_ptr, integer)?)
    } else {
        None
    };
    let sb = if signed && matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        Some(e.sign_bit(b_ptr, integer)?)
    } else {
        None
    };

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(state_ptr, 0)?;
            let limit = sub.const_u64(u64::from(n))?;
            let cond = sub.ult(i, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(state_ptr, 0)?;
            let cin = sub.load_u64(state_ptr, 8)?;
            let av = sub.load_limb(a_ptr, i)?;
            let bv = sub.load_limb(b_ptr, i)?;
            let (out, cout) = if !is_sub {
                let s1 = sub.bin(SelectedInstructionKind::WrappingAddI64, av, bv)?;
                let c1 = sub.ult(s1, av)?;
                let s2 = sub.bin(SelectedInstructionKind::WrappingAddI64, s1, cin)?;
                let c2 = sub.ult(s2, s1)?;
                let c = sub.bin(SelectedInstructionKind::BitwiseOrI64, c1, c2)?;
                (s2, c)
            } else {
                let d1 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, av, bv)?;
                let b1 = sub.ult(av, bv)?;
                let d2 = sub.bin(SelectedInstructionKind::WrappingSubtractI64, d1, cin)?;
                let b2 = sub.ult(d1, cin)?;
                let b = sub.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
                (d2, b)
            };
            sub.store_limb(dst_ptr, i, out)?;
            sub.store_u64(state_ptr, 8, cout)?;
            let one = sub.const_u64(1)?;
            let ni = sub.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            sub.store_u64(state_ptr, 0, ni)?;
            Ok(())
        },
    )?;

    if matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping) {
        let ovf = if !signed {
            let carry_out = e.load_u64(state_ptr, 8)?;
            let rem = integer.bits() % 64;
            if !is_sub && rem != 0 {
                let raw_top = e.load_u64(dst_ptr, (n - 1) * 8)?;
                let sh = e.const_u64(u64::from(rem))?;
                let hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, raw_top, sh)?;
                let z = e.const_u64(0)?;
                let hi_nz = e.ne(hi, z)?;
                e.bin(SelectedInstructionKind::BitwiseOrI64, carry_out, hi_nz)?
            } else {
                carry_out
            }
        } else {
            e.canonicalize_top_limb(dst_ptr, integer)?;
            let sa = sa.ok_or_else(SelectedInstructionError::custody)?;
            let sb = sb.ok_or_else(SelectedInstructionError::custody)?;
            let sr = e.sign_bit(dst_ptr, integer)?;
            let input_cond = if !is_sub {
                e.eq(sa, sb)?
            } else {
                e.ne(sa, sb)?
            };
            let flipped = e.ne(sr, sa)?;
            e.bin(SelectedInstructionKind::BitwiseAndI64, input_cond, flipped)?
        };

        if policy == WidePolicy::Trapping {
            e.trap_if_nonzero(ovf)?;
        } else {
            let sa_val = sa;
            let prov2 = e.provenance.clone();
            let next_slot2 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, ovf, |builder| {
                let mut sub = WideEmitter::sub(builder, row, prov2.clone(), 0);
                sub.next_scratch_slot = *next_slot2;
                if !signed {
                    if is_sub {
                        sub.write_min(dst_ptr, integer)?;
                    } else {
                        sub.write_max(dst_ptr, integer)?;
                    }
                } else {
                    let sa = sa_val.ok_or_else(SelectedInstructionError::custody)?;
                    let zero = sub.const_u64(0)?;
                    let is_pos = sub.eq(sa, zero)?;
                    let prov3 = sub.provenance.clone();
                    let s3 = &mut sub.next_scratch_slot;
                    operation_control::when_nonzero(sub.builder, row, sa, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
                        s.next_scratch_slot = *s3;
                        s.write_min(dst_ptr, integer)?;
                        *s3 = s.next_scratch_slot;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(sub.builder, row, is_pos, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
                        s.next_scratch_slot = *s3;
                        s.write_max(dst_ptr, integer)?;
                        *s3 = s.next_scratch_slot;
                        Ok(())
                    })?;
                }
                *next_slot2 = sub.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}

// Compute exact 64x64 -> (lo64, hi64) unsigned product using 32-bit halves so
// the general N-limb multiply loop stays target-neutral without requiring
// fixed-register `MUL` constraints inside nested operation loops.
fn mul64_wide(
    e: &mut WideEmitter<'_, '_>,
    x: VirtualRegisterId,
    y: VirtualRegisterId,
) -> Result<(VirtualRegisterId, VirtualRegisterId), SelectedInstructionError> {
    let mask32 = e.const_u64(0xFFFF_FFFF)?;
    let c32 = e.const_u64(32)?;
    let x0 = e.bin(SelectedInstructionKind::BitwiseAndI64, x, mask32)?;
    let x1 = e.bin(SelectedInstructionKind::WrappingShiftRightU64, x, c32)?;
    let y0 = e.bin(SelectedInstructionKind::BitwiseAndI64, y, mask32)?;
    let y1 = e.bin(SelectedInstructionKind::WrappingShiftRightU64, y, c32)?;

    let p00 = e.bin(SelectedInstructionKind::WrappingMultiplyI64, x0, y0)?;
    let p01 = e.bin(SelectedInstructionKind::WrappingMultiplyI64, x0, y1)?;
    let p10 = e.bin(SelectedInstructionKind::WrappingMultiplyI64, x1, y0)?;
    let p11 = e.bin(SelectedInstructionKind::WrappingMultiplyI64, x1, y1)?;

    let p00_hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, p00, c32)?;
    let p01_lo = e.bin(SelectedInstructionKind::BitwiseAndI64, p01, mask32)?;
    let p10_lo = e.bin(SelectedInstructionKind::BitwiseAndI64, p10, mask32)?;
    let mid_a = e.bin(SelectedInstructionKind::WrappingAddI64, p00_hi, p01_lo)?;
    let mid = e.bin(SelectedInstructionKind::WrappingAddI64, mid_a, p10_lo)?;

    let p00_lo = e.bin(SelectedInstructionKind::BitwiseAndI64, p00, mask32)?;
    let mid_lo_sh = e.bin(SelectedInstructionKind::WrappingShiftLeftI64, mid, c32)?;
    let lo = e.bin(SelectedInstructionKind::BitwiseOrI64, p00_lo, mid_lo_sh)?;

    let p01_hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, p01, c32)?;
    let p10_hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, p10, c32)?;
    let mid_hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, mid, c32)?;
    let hi_a = e.bin(SelectedInstructionKind::WrappingAddI64, p11, p01_hi)?;
    let hi_b = e.bin(SelectedInstructionKind::WrappingAddI64, hi_a, p10_hi)?;
    let hi = e.bin(SelectedInstructionKind::WrappingAddI64, hi_b, mid_hi)?;
    Ok((lo, hi))
}

pub(crate) fn emit_multiply(
    row: &LegalizedScalarInstruction,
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
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);
    let bytes = slot_bytes(integer);
    let signed = integer.sign() == IntegerSign::Signed;
    let need_full = matches!(policy, WidePolicy::Saturating | WidePolicy::Trapping);

    let mut e = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_orig = e.slot_addr(a_slot)?;
    let b_orig = e.slot_addr(b_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;

    // Modulo 2^128, the high-high term vanishes. The low words are
    // unsigned even for signed two's-complement operands.
    if integer.bits() == 128 && !need_full {
        use SelectedInstructionKind::{MultiplyHighU64, WrappingAddI64, WrappingMultiplyI64};
        let [x, xh] = e.pair_input(left, a_orig)?;
        let [y, yh] = e.pair_input(right, b_orig)?;
        let x_ext = e.pair(left).and_then(|p| p.extension);
        let y_ext = e.pair(right).and_then(|p| p.extension);
        let signed_product = x_ext == Some(IntegerSign::Signed)
            && x_ext == y_ext
            && e.builder.environment.target().architecture == target::Architecture::X86_64;
        let key = e.builder.constraints.keys.remainder_u64;
        let (lo, hi) =
            if e.builder.environment.target().architecture == target::Architecture::X86_64 {
                // MUL produces both halves. Copy out of the fixed registers
                // promptly so the next multiply can reuse them.
                // A shared pair may feed many products, including x*x. Only
                // the transient left input should be pinned to RAX.
                let pinned = if e.pair(left).is_some() {
                    let pinned = e.reg()?;
                    e.builder.emit_copy_i64(x, pinned, Default::default())?;
                    pinned
                } else {
                    x
                };
                let low_fixed = e.reg()?;
                let high_fixed = e.reg()?;
                let prov = e.take_provenance();
                e.builder.emit_integer(
                    if signed_product {
                        SelectedInstructionKind::MultiplyHighI64
                    } else {
                        MultiplyHighU64
                    },
                    key,
                    &[pinned, y, low_fixed, high_fixed],
                    prov,
                )?;
                let lo = e.reg()?;
                e.builder.emit_copy_i64(low_fixed, lo, Default::default())?;
                let hi = e.reg()?;
                e.builder
                    .emit_copy_i64(high_fixed, hi, Default::default())?;
                (lo, hi)
            } else {
                let lo = e.bin(WrappingMultiplyI64, x, y)?;
                let hi = e.reg()?;
                let prov = e.take_provenance();
                e.builder
                    .emit_integer(MultiplyHighU64, key, &[x, y, hi], prov)?;
                (lo, hi)
            };
        // Form the two cross products independently of the fixed high
        // output, and omit a term only when its high factor is known zero.
        let high = if signed_product {
            hi
        } else {
            let xy = if y_ext == Some(IntegerSign::Unsigned) {
                None
            } else {
                Some(e.bin(WrappingMultiplyI64, x, yh)?)
            };
            let yx = if x_ext == Some(IntegerSign::Unsigned) {
                None
            } else {
                Some(e.bin(WrappingMultiplyI64, y, xh)?)
            };
            match (xy, yx) {
                (Some(a), Some(b)) => {
                    let cross = e.bin(WrappingAddI64, a, b)?;
                    e.bin(WrappingAddI64, hi, cross)?
                }
                (Some(cross), None) | (None, Some(cross)) => e.bin(WrappingAddI64, hi, cross)?,
                (None, None) => hi,
            }
        };
        e.pair_output(result.value, dst_ptr, lo, high)?;
        builder
            .wide_definitions
            .push((result.value, dst_slot, result.definition_site, integer));
        return Ok(());
    }

    let (a_ptr, b_ptr, result_neg) = if need_full && signed {
        let (_, ua_ptr) = e.alloc_scratch(bytes)?;
        let (_, ub_ptr) = e.alloc_scratch(bytes)?;
        e.copy_limbs(a_orig, ua_ptr, n)?;
        e.copy_limbs(b_orig, ub_ptr, n)?;
        let sa = e.sign_bit(a_orig, integer)?;
        let sb = e.sign_bit(b_orig, integer)?;
        let rneg = e.bin(SelectedInstructionKind::BitwiseXorI64, sa, sb)?;
        let prov = e.provenance.clone();
        let next_slot = &mut e.next_scratch_slot;
        operation_control::when_nonzero(e.builder, row, sa, |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub, ua_ptr, n)?;
            *next_slot = sub.next_scratch_slot;
            Ok(())
        })?;
        operation_control::when_nonzero(e.builder, row, sb, |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            sub.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut sub, ub_ptr, n)?;
            *next_slot = sub.next_scratch_slot;
            Ok(())
        })?;
        (ua_ptr, ub_ptr, Some(rneg))
    } else {
        (a_orig, b_orig, None)
    };

    let prod_limbs = if need_full { n * 2 } else { n };
    let (_, prod_ptr) = e.alloc_scratch(prod_limbs * 8)?;
    let zero = e.const_u64(0)?;
    e.fill_limbs(prod_ptr, 0, prod_limbs, zero)?;

    // state_ptr: [0]=i, [8]=j, [16]=carry
    let (_, state_ptr) = e.alloc_scratch(24)?;
    e.store_u64(state_ptr, 0, zero)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = sub.load_u64(state_ptr, 0)?;
            let limit = sub.const_u64(u64::from(n))?;
            let cond = sub.ult(i, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub = WideEmitter::sub(builder, row, prov.clone(), 0);
            let z = sub.const_u64(0)?;
            sub.store_u64(state_ptr, 8, z)?;
            sub.store_u64(state_ptr, 16, z)?;
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let i = s.load_u64(state_ptr, 0)?;
                    let j = s.load_u64(state_ptr, 8)?;
                    let j_limit = if need_full {
                        s.const_u64(u64::from(n))?
                    } else {
                        let nn = s.const_u64(u64::from(n))?;
                        s.bin(SelectedInstructionKind::WrappingSubtractI64, nn, i)?
                    };
                    let cond = s.ult(j, j_limit)?;
                    Ok(cond)
                },
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let i = s.load_u64(state_ptr, 0)?;
                    let j = s.load_u64(state_ptr, 8)?;
                    let carry = s.load_u64(state_ptr, 16)?;
                    let av = s.load_limb(a_ptr, i)?;
                    let bv = s.load_limb(b_ptr, j)?;
                    let (lo, hi) = mul64_wide(&mut s, av, bv)?;
                    let ij = s.bin(SelectedInstructionKind::WrappingAddI64, i, j)?;
                    let cur = s.load_limb(prod_ptr, ij)?;

                    let sum1 = s.bin(SelectedInstructionKind::WrappingAddI64, cur, lo)?;
                    let c1 = s.ult(sum1, cur)?;
                    let sum2 = s.bin(SelectedInstructionKind::WrappingAddI64, sum1, carry)?;
                    let c2 = s.ult(sum2, sum1)?;
                    let hi1 = s.bin(SelectedInstructionKind::WrappingAddI64, hi, c1)?;
                    let next_carry = s.bin(SelectedInstructionKind::WrappingAddI64, hi1, c2)?;

                    s.store_limb(prod_ptr, ij, sum2)?;
                    s.store_u64(state_ptr, 16, next_carry)?;
                    let one = s.const_u64(1)?;
                    let nj = s.bin(SelectedInstructionKind::WrappingAddI64, j, one)?;
                    s.store_u64(state_ptr, 8, nj)?;
                    Ok(())
                },
            )?;
            if need_full {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(state_ptr, 0)?;
                let nn = s.const_u64(u64::from(n))?;
                let i_plus_n = s.bin(SelectedInstructionKind::WrappingAddI64, i, nn)?;
                let carry = s.load_u64(state_ptr, 16)?;
                s.store_limb(prod_ptr, i_plus_n, carry)?;
            }
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = s.load_u64(state_ptr, 0)?;
            let one = s.const_u64(1)?;
            let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            s.store_u64(state_ptr, 0, ni)?;
            Ok(())
        },
    )?;

    if !need_full {
        e.copy_limbs(prod_ptr, dst_ptr, n)?;
        e.canonicalize_top_limb(dst_ptr, integer)?;
        builder
            .wide_definitions
            .push((result.value, dst_slot, result.definition_site, integer));
        return Ok(());
    }

    // Check overflow on the 2*n-limb unsigned product `prod_ptr`:
    // 1) Any upper limb prod[n..2*n] != 0 -> overflow.
    let (_, ovf_state) = e.alloc_scratch(16)?; // [0]=idx, [8]=ovf
    let n_reg = e.const_u64(u64::from(n))?;
    let z = e.const_u64(0)?;
    e.store_u64(ovf_state, 0, n_reg)?;
    e.store_u64(ovf_state, 8, z)?;
    let prov2 = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
            let i = s.load_u64(ovf_state, 0)?;
            let lim = s.const_u64(u64::from(prod_limbs))?;
            let cond = s.ult(i, lim)?;
            Ok(cond)
        },
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
            let i = s.load_u64(ovf_state, 0)?;
            let v = s.load_limb(prod_ptr, i)?;
            let z = s.const_u64(0)?;
            let nz = s.ne(v, z)?;
            let cur = s.load_u64(ovf_state, 8)?;
            let next = s.bin(SelectedInstructionKind::BitwiseOrI64, cur, nz)?;
            s.store_u64(ovf_state, 8, next)?;
            let one = s.const_u64(1)?;
            let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            s.store_u64(ovf_state, 0, ni)?;
            Ok(())
        },
    )?;

    let rem = integer.bits() % 64;
    if !signed {
        if rem != 0 {
            let top = e.load_u64(prod_ptr, (n - 1) * 8)?;
            let sh = e.const_u64(u64::from(rem))?;
            let hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, top, sh)?;
            let z = e.const_u64(0)?;
            let hi_nz = e.ne(hi, z)?;
            let cur = e.load_u64(ovf_state, 8)?;
            let next = e.bin(SelectedInstructionKind::BitwiseOrI64, cur, hi_nz)?;
            e.store_u64(ovf_state, 8, next)?;
        }
    } else {
        // Signed magnitude limit: 2^(W-1) if result_neg == 1, else 2^(W-1) - 1.
        let rneg = result_neg.ok_or_else(SelectedInstructionError::custody)?;
        let top = e.load_u64(prod_ptr, (n - 1) * 8)?;
        let limit_top = if rem == 0 {
            1u64 << 63
        } else {
            1u64 << (rem - 1)
        };
        let lim_reg = e.const_u64(limit_top)?;
        // If top > limit_top -> overflow.
        let gt_lim = e.ult(lim_reg, top)?;
        let cur = e.load_u64(ovf_state, 8)?;
        let next = e.bin(SelectedInstructionKind::BitwiseOrI64, cur, gt_lim)?;
        e.store_u64(ovf_state, 8, next)?;

        // If top == limit_top: valid ONLY if rneg == 1 AND all lower limbs [0..n-1] == 0.
        let eq_lim = e.eq(top, lim_reg)?;
        let prov3 = e.provenance.clone();
        let s3 = &mut e.next_scratch_slot;
        operation_control::when_nonzero(e.builder, row, eq_lim, |builder| {
            let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
            s.next_scratch_slot = *s3;
            let z = s.const_u64(0)?;
            let not_neg = s.eq(rneg, z)?;
            let (_, low_state) = s.alloc_scratch(16)?;
            s.store_u64(low_state, 0, z)?;
            s.store_u64(low_state, 8, not_neg)?;
            let p4 = s.provenance.clone();
            operation_control::while_nonzero(
                s.builder,
                row,
                |builder| {
                    let mut u = WideEmitter::sub(builder, row, p4.clone(), 0);
                    let i = u.load_u64(low_state, 0)?;
                    let lim = u.const_u64(u64::from(n - 1))?;
                    let cond = u.ult(i, lim)?;
                    Ok(cond)
                },
                |builder| {
                    let mut u = WideEmitter::sub(builder, row, p4.clone(), 0);
                    let i = u.load_u64(low_state, 0)?;
                    let v = u.load_limb(prod_ptr, i)?;
                    let z = u.const_u64(0)?;
                    let nz = u.ne(v, z)?;
                    let c = u.load_u64(low_state, 8)?;
                    let nxt = u.bin(SelectedInstructionKind::BitwiseOrI64, c, nz)?;
                    u.store_u64(low_state, 8, nxt)?;
                    let one = u.const_u64(1)?;
                    let ni = u.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                    u.store_u64(low_state, 0, ni)?;
                    Ok(())
                },
            )?;
            let bad = s.load_u64(low_state, 8)?;
            let cur = s.load_u64(ovf_state, 8)?;
            let next = s.bin(SelectedInstructionKind::BitwiseOrI64, cur, bad)?;
            s.store_u64(ovf_state, 8, next)?;
            *s3 = s.next_scratch_slot;
            Ok(())
        })?;
    }

    let ovf = e.load_u64(ovf_state, 8)?;
    if policy == WidePolicy::Trapping {
        e.trap_if_nonzero(ovf)?;
        e.copy_limbs(prod_ptr, dst_ptr, n)?;
        if let Some(rneg) = result_neg {
            let prov3 = e.provenance.clone();
            let s3 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, rneg, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
                s.next_scratch_slot = *s3;
                emit_negate_in_place(&mut s, dst_ptr, n)?;
                *s3 = s.next_scratch_slot;
                Ok(())
            })?;
        }
    } else {
        // Saturating
        e.copy_limbs(prod_ptr, dst_ptr, n)?;
        if let Some(rneg) = result_neg {
            let prov3 = e.provenance.clone();
            let s3 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, rneg, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
                s.next_scratch_slot = *s3;
                emit_negate_in_place(&mut s, dst_ptr, n)?;
                *s3 = s.next_scratch_slot;
                Ok(())
            })?;
        }
        let prov3 = e.provenance.clone();
        let s3 = &mut e.next_scratch_slot;
        operation_control::when_nonzero(e.builder, row, ovf, |builder| {
            let mut s = WideEmitter::sub(builder, row, prov3.clone(), 0);
            s.next_scratch_slot = *s3;
            if let Some(rneg) = result_neg {
                let z = s.const_u64(0)?;
                let is_pos = s.eq(rneg, z)?;
                let p4 = s.provenance.clone();
                let s4 = &mut s.next_scratch_slot;
                operation_control::when_nonzero(s.builder, row, rneg, |builder| {
                    let mut u = WideEmitter::sub(builder, row, p4.clone(), 0);
                    u.next_scratch_slot = *s4;
                    u.write_min(dst_ptr, integer)?;
                    *s4 = u.next_scratch_slot;
                    Ok(())
                })?;
                operation_control::when_nonzero(s.builder, row, is_pos, |builder| {
                    let mut u = WideEmitter::sub(builder, row, p4.clone(), 0);
                    u.next_scratch_slot = *s4;
                    u.write_max(dst_ptr, integer)?;
                    *s4 = u.next_scratch_slot;
                    Ok(())
                })?;
            } else {
                s.write_max(dst_ptr, integer)?;
            }
            *s3 = s.next_scratch_slot;
            Ok(())
        })?;
    }

    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}

/// Unsigned restoring binary long division over `W` bits with `rem_carry` bit.
pub(crate) fn emit_div_rem(
    row: &LegalizedScalarInstruction,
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
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);
    let bytes = slot_bytes(integer);
    let bits = u64::from(integer.bits());
    let signed = integer.sign() == IntegerSign::Signed;

    let mut e = WideEmitter::new(builder, row, vec![left, right, result.value]);
    let a_orig = e.slot_addr(a_slot)?;
    let b_orig = e.slot_addr(b_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;

    // Check b == 0 for Trapping.
    if policy == WidePolicy::Trapping {
        let (_, zstate) = e.alloc_scratch(16)?; // [0]=idx, [8]=or_acc
        let zero = e.const_u64(0)?;
        e.store_u64(zstate, 0, zero)?;
        e.store_u64(zstate, 8, zero)?;
        let prov = e.provenance.clone();
        operation_control::while_nonzero(
            e.builder,
            row,
            |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(zstate, 0)?;
                let lim = s.const_u64(u64::from(n))?;
                let cond = s.ult(i, lim)?;
                Ok(cond)
            },
            |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(zstate, 0)?;
                let v = s.load_limb(b_orig, i)?;
                let acc = s.load_u64(zstate, 8)?;
                let next = s.bin(SelectedInstructionKind::BitwiseOrI64, acc, v)?;
                s.store_u64(zstate, 8, next)?;
                let one = s.const_u64(1)?;
                let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                s.store_u64(zstate, 0, ni)?;
                Ok(())
            },
        )?;
        let or_acc = e.load_u64(zstate, 8)?;
        let zero = e.const_u64(0)?;
        let is_zero = e.eq(or_acc, zero)?;
        e.trap_if_nonzero(is_zero)?;
    }

    // Check signed MIN / -1 (or MIN % -1) for Trapping / Saturating / Wrapping.
    let min_div_neg1 = if signed && policy != WidePolicy::Exact {
        let (_, mstate) = e.alloc_scratch(16)?; // [0]=idx, [8]=ok (1 while matching)
        let zero = e.const_u64(0)?;
        let one = e.const_u64(1)?;
        e.store_u64(mstate, 0, zero)?;
        e.store_u64(mstate, 8, one)?;
        let rem_bits = integer.bits() % 64;
        let min_top = if rem_bits == 0 {
            1u64 << 63
        } else {
            !((1u64 << (rem_bits - 1)) - 1)
        };
        let prov = e.provenance.clone();
        operation_control::while_nonzero(
            e.builder,
            row,
            |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(mstate, 0)?;
                let lim = s.const_u64(u64::from(n))?;
                let cond = s.ult(i, lim)?;
                Ok(cond)
            },
            |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(mstate, 0)?;
                let av = s.load_limb(a_orig, i)?;
                let bv = s.load_limb(b_orig, i)?;
                let neg1 = s.const_u64(u64::MAX)?;
                let b_ok = s.eq(bv, neg1)?;
                let last_idx = s.const_u64(u64::from(n - 1))?;
                let is_last = s.eq(i, last_idx)?;
                let exp_a = {
                    let z = s.const_u64(0)?;
                    let mt = s.const_u64(min_top)?;
                    // select: is_last ? min_top : 0
                    let mask = s.bin(SelectedInstructionKind::WrappingSubtractI64, z, is_last)?;
                    s.bin(SelectedInstructionKind::BitwiseAndI64, mt, mask)?
                };
                let a_ok = s.eq(av, exp_a)?;
                let both = s.bin(SelectedInstructionKind::BitwiseAndI64, a_ok, b_ok)?;
                let cur = s.load_u64(mstate, 8)?;
                let next = s.bin(SelectedInstructionKind::BitwiseAndI64, cur, both)?;
                s.store_u64(mstate, 8, next)?;
                let one = s.const_u64(1)?;
                let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                s.store_u64(mstate, 0, ni)?;
                Ok(())
            },
        )?;
        let hit = e.load_u64(mstate, 8)?;
        if policy == WidePolicy::Trapping {
            e.trap_if_nonzero(hit)?;
        }
        Some(hit)
    } else {
        None
    };

    // Prepare unsigned magnitudes ua, ub and remember operand signs.
    let (_, ua_ptr) = e.alloc_scratch(bytes)?;
    let (_, ub_ptr) = e.alloc_scratch(bytes)?;
    e.copy_limbs(a_orig, ua_ptr, n)?;
    e.copy_limbs(b_orig, ub_ptr, n)?;

    let (sa, sb) = if signed {
        let sa = e.sign_bit(a_orig, integer)?;
        let sb = e.sign_bit(b_orig, integer)?;
        let prov = e.provenance.clone();
        let next_slot = &mut e.next_scratch_slot;
        operation_control::when_nonzero(e.builder, row, sa, |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            s.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut s, ua_ptr, n)?;
            *next_slot = s.next_scratch_slot;
            Ok(())
        })?;
        operation_control::when_nonzero(e.builder, row, sb, |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            s.next_scratch_slot = *next_slot;
            emit_negate_in_place(&mut s, ub_ptr, n)?;
            *next_slot = s.next_scratch_slot;
            Ok(())
        })?;
        // Mask top limb of unsigned magnitudes to W bits (handles non-64-multiple signed MIN).
        let rem_bits = integer.bits() % 64;
        if rem_bits != 0 {
            let mask = e.const_u64((1u64 << rem_bits) - 1)?;
            let ta = e.load_u64(ua_ptr, (n - 1) * 8)?;
            let ta = e.bin(SelectedInstructionKind::BitwiseAndI64, ta, mask)?;
            e.store_u64(ua_ptr, (n - 1) * 8, ta)?;
            let tb = e.load_u64(ub_ptr, (n - 1) * 8)?;
            let tb = e.bin(SelectedInstructionKind::BitwiseAndI64, tb, mask)?;
            e.store_u64(ub_ptr, (n - 1) * 8, tb)?;
        }
        (Some(sa), Some(sb))
    } else {
        (None, None)
    };

    let (_, quot_ptr) = e.alloc_scratch(bytes)?;
    let (_, rem_ptr) = e.alloc_scratch(bytes)?;
    let zero = e.const_u64(0)?;
    e.fill_limbs(quot_ptr, 0, n, zero)?;
    e.fill_limbs(rem_ptr, 0, n, zero)?;

    // dstate: [0]=k (0..W), [8]=j (inner loop idx), [16]=carry/borrow, [24]=cmp_state (0=eq, 1=lt, 2=gt)
    let (_, dstate) = e.alloc_scratch(32)?;
    e.store_u64(dstate, 0, zero)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let k = s.load_u64(dstate, 0)?;
            let lim = s.const_u64(bits)?;
            let cond = s.ult(k, lim)?;
            Ok(cond)
        },
        |builder| {
            // bit = (W - 1) - k
            let (limb_idx, bit_pos) = {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let k = s.load_u64(dstate, 0)?;
                let wm1 = s.const_u64(bits - 1)?;
                let bit = s.bin(SelectedInstructionKind::WrappingSubtractI64, wm1, k)?;
                let c6 = s.const_u64(6)?;
                let m63 = s.const_u64(63)?;
                let limb_idx = s.bin(SelectedInstructionKind::WrappingShiftRightU64, bit, c6)?;
                let bit_pos = s.bin(SelectedInstructionKind::BitwiseAndI64, bit, m63)?;
                let aw = s.load_limb(ua_ptr, limb_idx)?;
                let shifted = s.bin(SelectedInstructionKind::WrappingShiftRightU64, aw, bit_pos)?;
                let one = s.const_u64(1)?;
                let bit_val = s.bin(SelectedInstructionKind::BitwiseAndI64, shifted, one)?;
                let z = s.const_u64(0)?;
                s.store_u64(dstate, 8, z)?;
                s.store_u64(dstate, 16, bit_val)?;
                (limb_idx, bit_pos)
            };

            // 1) Shift rem left by 1 bit, bringing in bit_val at LSB; final carry stays in dstate[16].
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let j = s.load_u64(dstate, 8)?;
                    let lim = s.const_u64(u64::from(n))?;
                    let cond = s.ult(j, lim)?;
                    Ok(cond)
                },
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let j = s.load_u64(dstate, 8)?;
                    let cin = s.load_u64(dstate, 16)?;
                    let rv = s.load_limb(rem_ptr, j)?;
                    let c63 = s.const_u64(63)?;
                    let one = s.const_u64(1)?;
                    let cout = s.bin(SelectedInstructionKind::WrappingShiftRightU64, rv, c63)?;
                    let shl = s.bin(SelectedInstructionKind::WrappingShiftLeftI64, rv, one)?;
                    let new_r = s.bin(SelectedInstructionKind::BitwiseOrI64, shl, cin)?;
                    s.store_limb(rem_ptr, j, new_r)?;
                    s.store_u64(dstate, 16, cout)?;
                    let nj = s.bin(SelectedInstructionKind::WrappingAddI64, j, one)?;
                    s.store_u64(dstate, 8, nj)?;
                    Ok(())
                },
            )?;

            // 2) Compare (rem_carry, rem) >= ub from MSB down to LSB.
            {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let rem_carry = s.load_u64(dstate, 16)?;
                let z = s.const_u64(0)?;
                let two = s.const_u64(2)?;
                // If rem_carry != 0, start cmp_state = 2 (gt), else 0 (eq).
                let init_cmp =
                    s.bin(SelectedInstructionKind::WrappingMultiplyI64, rem_carry, two)?;
                s.store_u64(dstate, 24, init_cmp)?;
                let nn = s.const_u64(u64::from(n))?;
                s.store_u64(dstate, 8, nn)?;
                let _ = z;
            }
            operation_control::while_nonzero(
                builder,
                row,
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let j = s.load_u64(dstate, 8)?;
                    let cmp = s.load_u64(dstate, 24)?;
                    let z = s.const_u64(0)?;
                    let j_nz = s.ne(j, z)?;
                    let cmp_eq = s.eq(cmp, z)?;
                    let cond = s.bin(SelectedInstructionKind::BitwiseAndI64, j_nz, cmp_eq)?;
                    Ok(cond)
                },
                |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let j = s.load_u64(dstate, 8)?;
                    let one = s.const_u64(1)?;
                    let idx = s.bin(SelectedInstructionKind::WrappingSubtractI64, j, one)?;
                    s.store_u64(dstate, 8, idx)?;
                    let rv = s.load_limb(rem_ptr, idx)?;
                    let bv = s.load_limb(ub_ptr, idx)?;
                    let lt = s.ult(rv, bv)?;
                    let gt = s.ult(bv, rv)?;
                    let two = s.const_u64(2)?;
                    let gt2 = s.bin(SelectedInstructionKind::WrappingMultiplyI64, gt, two)?;
                    let st = s.bin(SelectedInstructionKind::BitwiseOrI64, lt, gt2)?;
                    s.store_u64(dstate, 24, st)?;
                    Ok(())
                },
            )?;

            // 3) If cmp_state != 1 (i.e. rem >= ub): rem -= ub, quot[limb_idx] |= 1 << bit_pos.
            let ge = {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let cmp = s.load_u64(dstate, 24)?;
                let one = s.const_u64(1)?;
                s.ne(cmp, one)?
            };
            operation_control::when_nonzero(builder, row, ge, |builder| {
                {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let z = s.const_u64(0)?;
                    s.store_u64(dstate, 8, z)?;
                    s.store_u64(dstate, 16, z)?;
                }
                operation_control::while_nonzero(
                    builder,
                    row,
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let j = s.load_u64(dstate, 8)?;
                        let lim = s.const_u64(u64::from(n))?;
                        let cond = s.ult(j, lim)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let j = s.load_u64(dstate, 8)?;
                        let bin = s.load_u64(dstate, 16)?;
                        let rv = s.load_limb(rem_ptr, j)?;
                        let bv = s.load_limb(ub_ptr, j)?;
                        let d1 = s.bin(SelectedInstructionKind::WrappingSubtractI64, rv, bv)?;
                        let b1 = s.ult(rv, bv)?;
                        let d2 = s.bin(SelectedInstructionKind::WrappingSubtractI64, d1, bin)?;
                        let b2 = s.ult(d1, bin)?;
                        let bout = s.bin(SelectedInstructionKind::BitwiseOrI64, b1, b2)?;
                        s.store_limb(rem_ptr, j, d2)?;
                        s.store_u64(dstate, 16, bout)?;
                        let one = s.const_u64(1)?;
                        let nj = s.bin(SelectedInstructionKind::WrappingAddI64, j, one)?;
                        s.store_u64(dstate, 8, nj)?;
                        Ok(())
                    },
                )?;
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let one = s.const_u64(1)?;
                let mask = s.bin(SelectedInstructionKind::WrappingShiftLeftI64, one, bit_pos)?;
                let qv = s.load_limb(quot_ptr, limb_idx)?;
                let qv = s.bin(SelectedInstructionKind::BitwiseOrI64, qv, mask)?;
                s.store_limb(quot_ptr, limb_idx, qv)?;
                Ok(())
            })?;

            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let k = s.load_u64(dstate, 0)?;
            let one = s.const_u64(1)?;
            let nk = s.bin(SelectedInstructionKind::WrappingAddI64, k, one)?;
            s.store_u64(dstate, 0, nk)?;
            Ok(())
        },
    )?;

    if !is_rem {
        e.copy_limbs(quot_ptr, dst_ptr, n)?;
        if let (Some(sa), Some(sb)) = (sa, sb) {
            let neg_q = e.bin(SelectedInstructionKind::BitwiseXorI64, sa, sb)?;
            let prov2 = e.provenance.clone();
            let s2 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, neg_q, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
                s.next_scratch_slot = *s2;
                emit_negate_in_place(&mut s, dst_ptr, n)?;
                *s2 = s.next_scratch_slot;
                Ok(())
            })?;
        }
    } else {
        e.copy_limbs(rem_ptr, dst_ptr, n)?;
        if let Some(sa) = sa {
            let prov2 = e.provenance.clone();
            let s2 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, sa, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
                s.next_scratch_slot = *s2;
                emit_negate_in_place(&mut s, dst_ptr, n)?;
                *s2 = s.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    if let Some(hit) = min_div_neg1 {
        if policy == WidePolicy::Saturating && !is_rem {
            let prov2 = e.provenance.clone();
            let s2 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, hit, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
                s.next_scratch_slot = *s2;
                s.write_max(dst_ptr, integer)?;
                *s2 = s.next_scratch_slot;
                Ok(())
            })?;
        } else if is_rem {
            let prov2 = e.provenance.clone();
            let s2 = &mut e.next_scratch_slot;
            operation_control::when_nonzero(e.builder, row, hit, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov2.clone(), 0);
                s.next_scratch_slot = *s2;
                let z = s.const_u64(0)?;
                s.fill_limbs(dst_ptr, 0, n, z)?;
                *s2 = s.next_scratch_slot;
                Ok(())
            })?;
        }
    }

    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}
