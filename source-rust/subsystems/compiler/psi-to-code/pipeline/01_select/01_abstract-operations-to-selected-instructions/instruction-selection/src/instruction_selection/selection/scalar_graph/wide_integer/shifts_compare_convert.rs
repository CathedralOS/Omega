// Lowers N-limb shifts, mixed-width integer comparisons, and exact/trapping/saturating conversions for `65..=4096`-bit fixed integers.

use super::arithmetic::WidePolicy;
use super::{WideEmitter, ensure_wide_slot, is_wide_integer, limbs};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, IntegerSign, SelectedInstructionKind, VirtualRegisterId, operation_control,
};
use legalized_operations::{
    LegalizedScalarComparison, LegalizedScalarInstruction, LegalizedValueDefinition,
};
use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, ValueId};

/// Reduce or validate a shift count for a `W`-bit wide integer (`65..=4096`).
/// Returns a 64-bit register holding `k` in `0..W`.
fn prepare_shift_count(
    e: &mut WideEmitter<'_, '_>,
    count_value: ValueId,
    width: u64,
    policy: WidePolicy,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some((c_slot, c_int)) = e.builder.resolve_wide(count_value) {
        // Wide shift count: check or reduce modulo `width` (which fits in u16 <= 4096).
        let c_ptr = e.slot_addr(c_slot)?;
        // A power-of-two modulus depends only on the low bits, including
        // for a negative two's-complement count.
        if width.is_power_of_two() && matches!(policy, WidePolicy::Wrapping) {
            let low = e.load_u64(c_ptr, 0)?;
            let mask = e.const_u64(width - 1)?;
            return e.bin(SelectedInstructionKind::BitwiseAndI64, low, mask);
        }
        let c_limbs = limbs(c_int);
        let c_signed = c_int.sign() == IntegerSign::Signed;
        match policy {
            WidePolicy::Exact => e.load_u64(c_ptr, 0),
            WidePolicy::Trapping => {
                // Must have 0 <= count < width: sign == 0, upper limbs == 0, limb0 < width.
                let (_, sptr) = e.alloc_scratch(16)?;
                let one = e.const_u64(1)?;
                let zero = e.const_u64(0)?;
                e.store_u64(sptr, 0, one)?;
                e.store_u64(sptr, 8, zero)?;
                let row = e.row;
                let prov = e.provenance.clone();
                operation_control::while_nonzero(
                    e.builder,
                    row,
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let i = s.load_u64(sptr, 0)?;
                        let lim = s.const_u64(u64::from(c_limbs))?;
                        let cond = s.ult(i, lim)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let i = s.load_u64(sptr, 0)?;
                        let v = s.load_limb(c_ptr, i)?;
                        let acc = s.load_u64(sptr, 8)?;
                        let nxt = s.bin(SelectedInstructionKind::BitwiseOrI64, acc, v)?;
                        s.store_u64(sptr, 8, nxt)?;
                        let one = s.const_u64(1)?;
                        let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                        s.store_u64(sptr, 0, ni)?;
                        Ok(())
                    },
                )?;
                let hi_or = e.load_u64(sptr, 8)?;
                let z = e.const_u64(0)?;
                let hi_nz = e.ne(hi_or, z)?;
                let lo = e.load_u64(c_ptr, 0)?;
                let w_reg = e.const_u64(width)?;
                let ge_w = e.ule(w_reg, lo)?;
                let bad = e.bin(SelectedInstructionKind::BitwiseOrI64, hi_nz, ge_w)?;
                e.trap_if_nonzero(bad)?;
                Ok(lo)
            }
            WidePolicy::Wrapping => {
                // Compute unsigned `|c| mod width` via Horner's method over limbs:
                // Since width <= 4096, `(rem * (2^64 mod width) + (limb mod width)) mod width`
                // never overflows 64 bits (`4095 * 4095 + 4095 < 2^25`)!
                let base_mod = ((1u128 << 64) % u128::from(width)) as u64;
                let (_, work_ptr) = e.alloc_scratch(c_limbs * 8)?;
                e.copy_limbs(c_ptr, work_ptr, c_limbs)?;
                let neg = if c_signed {
                    let sb = e.sign_bit(c_ptr, c_int)?;
                    let row = e.row;
                    let prov = e.provenance.clone();
                    let next_slot = &mut e.next_scratch_slot;
                    operation_control::when_nonzero(e.builder, row, sb, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        s.next_scratch_slot = *next_slot;
                        super::arithmetic::emit_negate_in_place(&mut s, work_ptr, c_limbs)?;
                        *next_slot = s.next_scratch_slot;
                        Ok(())
                    })?;
                    let rem_bits = c_int.bits() % 64;
                    if rem_bits != 0 {
                        let mask = e.const_u64((1u64 << rem_bits) - 1)?;
                        let top = e.load_u64(work_ptr, (c_limbs - 1) * 8)?;
                        let top = e.bin(SelectedInstructionKind::BitwiseAndI64, top, mask)?;
                        e.store_u64(work_ptr, (c_limbs - 1) * 8, top)?;
                    }
                    Some(sb)
                } else {
                    None
                };
                // state: [0]=j (c_limbs down to 0), [8]=rem
                let (_, rstate) = e.alloc_scratch(16)?;
                let cl_reg = e.const_u64(u64::from(c_limbs))?;
                let z = e.const_u64(0)?;
                e.store_u64(rstate, 0, cl_reg)?;
                e.store_u64(rstate, 8, z)?;
                let row = e.row;
                let prov = e.provenance.clone();
                operation_control::while_nonzero(
                    e.builder,
                    row,
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let j = s.load_u64(rstate, 0)?;
                        let z = s.const_u64(0)?;
                        let cond = s.ne(j, z)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let j = s.load_u64(rstate, 0)?;
                        let one = s.const_u64(1)?;
                        let idx = s.bin(SelectedInstructionKind::WrappingSubtractI64, j, one)?;
                        s.store_u64(rstate, 0, idx)?;
                        let limb = s.load_limb(work_ptr, idx)?;
                        let bm = s.const_u64(base_mod)?;
                        let rem = s.load_u64(rstate, 8)?;
                        let limb_mod = u64_mod_width(&mut s, limb, width)?;
                        let scaled =
                            s.bin(SelectedInstructionKind::WrappingMultiplyI64, rem, bm)?;
                        let sum =
                            s.bin(SelectedInstructionKind::WrappingAddI64, scaled, limb_mod)?;
                        let next_rem = u64_mod_width(&mut s, sum, width)?;
                        s.store_u64(rstate, 8, next_rem)?;
                        Ok(())
                    },
                )?;
                let rem = e.load_u64(rstate, 8)?;
                if let Some(neg) = neg {
                    // Euclidean mod for negative: if rem != 0 { width - rem } else { 0 }.
                    let z = e.const_u64(0)?;
                    let rem_nz = e.ne(rem, z)?;
                    let need_flip = e.bin(SelectedInstructionKind::BitwiseAndI64, neg, rem_nz)?;
                    let w_reg = e.const_u64(width)?;
                    let flipped =
                        e.bin(SelectedInstructionKind::WrappingSubtractI64, w_reg, rem)?;
                    let mask = e.bin(SelectedInstructionKind::WrappingSubtractI64, z, need_flip)?;
                    let nmask = e.not(mask)?;
                    let a = e.bin(SelectedInstructionKind::BitwiseAndI64, flipped, mask)?;
                    let b = e.bin(SelectedInstructionKind::BitwiseAndI64, rem, nmask)?;
                    e.bin(SelectedInstructionKind::BitwiseOrI64, a, b)
                } else {
                    Ok(rem)
                }
            }
            WidePolicy::Saturating => Err(SelectedInstructionError::custody()),
        }
    } else {
        // Narrow (<= 64-bit) shift count.
        let (_, count_reg, _, count_scalar) = e
            .builder
            .resolve(count_value)
            .ok_or_else(SelectedInstructionError::custody)?;
        let count_signed = matches!(
            count_scalar,
            ClosedScalarType::Integer(int) if int.sign() == IntegerSign::Signed
        );
        match policy {
            WidePolicy::Exact => Ok(count_reg),
            WidePolicy::Trapping => {
                // Unsigned comparison `count_reg < width` rejects both negative signed counts and >= width!
                let w_reg = e.const_u64(width)?;
                let bad = e.ule(w_reg, count_reg)?;
                e.trap_if_nonzero(bad)?;
                Ok(count_reg)
            }
            WidePolicy::Wrapping => {
                if !count_signed {
                    u64_mod_width(e, count_reg, width)
                } else {
                    // Bias signed 64-bit count by 2^63 into [0, 2^64), reduce mod width,
                    // then add modular complement of 2^63 mod width (exact Euclidean mod!).
                    let bias = e.const_u64(1u64 << 63)?;
                    let biased = e.bin(SelectedInstructionKind::BitwiseXorI64, count_reg, bias)?;
                    let r = u64_mod_width(e, biased, width)?;
                    let corr = (width - ((1u64 << 63) % width)) % width;
                    if corr == 0 {
                        Ok(r)
                    } else {
                        let c_reg = e.const_u64(corr)?;
                        let sum = e.bin(SelectedInstructionKind::WrappingAddI64, r, c_reg)?;
                        let w_reg = e.const_u64(width)?;
                        let ge = e.ule(w_reg, sum)?;
                        let z = e.const_u64(0)?;
                        let mask = e.bin(SelectedInstructionKind::WrappingSubtractI64, z, ge)?;
                        let sub_w = e.bin(SelectedInstructionKind::BitwiseAndI64, w_reg, mask)?;
                        e.bin(SelectedInstructionKind::WrappingSubtractI64, sum, sub_w)
                    }
                }
            }
            WidePolicy::Saturating => Err(SelectedInstructionError::custody()),
        }
    }
}

/// Exact unsigned `x mod d` for `d in 65..=4096` using division-free Barrett/fold reduction.
fn u64_mod_width(
    e: &mut WideEmitter<'_, '_>,
    input: VirtualRegisterId,
    divisor: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if divisor.is_power_of_two() {
        let mask = e.const_u64(divisor - 1)?;
        return e.bin(SelectedInstructionKind::BitwiseAndI64, input, mask);
    }
    let fold = |e: &mut WideEmitter<'_, '_>,
                x: VirtualRegisterId,
                shift: u32|
     -> Result<VirtualRegisterId, SelectedInstructionError> {
        let radix = 1u64 << shift;
        let low_mask = e.const_u64(radix - 1)?;
        let low = e.bin(SelectedInstructionKind::BitwiseAndI64, x, low_mask)?;
        let sh = e.const_u64(u64::from(shift))?;
        let high = e.bin(SelectedInstructionKind::WrappingShiftRightU64, x, sh)?;
        let weight = e.const_u64(radix % divisor)?;
        let weighted = e.bin(SelectedInstructionKind::WrappingMultiplyI64, high, weight)?;
        e.bin(SelectedInstructionKind::WrappingAddI64, weighted, low)
    };
    // 3-fold reduction (`32 -> 24 -> 16`) for `divisor in 65..=4096` (non-power-of-two <= 4095):
    //   after fold(32): x < 4095 * 2^32 < 2^44
    //   after fold(24): x < 4095 * 2^20 + 2^24 < 4.31e9
    //   after fold(16): x < 65_744 * 4095 + 65_535 < 2.70e8 < 2^29
    // Using M = floor(2^35 / d), x * M < 1.43e17 << u64::MAX and
    // q = (x * M) >> 35 satisfies 0 <= true_q - q <= 1, so r = x - q*d in [0, 2*d).
    let x = fold(e, input, 32)?;
    let x = fold(e, x, 24)?;
    let x = fold(e, x, 16)?;
    let recip = e.const_u64((1u64 << 35) / divisor)?;
    let prod = e.bin(SelectedInstructionKind::WrappingMultiplyI64, x, recip)?;
    let c35 = e.const_u64(35)?;
    let q = e.bin(SelectedInstructionKind::WrappingShiftRightU64, prod, c35)?;
    let d_reg = e.const_u64(divisor)?;
    let mult = e.bin(SelectedInstructionKind::WrappingMultiplyI64, q, d_reg)?;
    let r = e.bin(SelectedInstructionKind::WrappingSubtractI64, x, mult)?;
    let ge = e.ule(d_reg, r)?;
    let z = e.const_u64(0)?;
    let mask = e.bin(SelectedInstructionKind::WrappingSubtractI64, z, ge)?;
    let sub_d = e.bin(SelectedInstructionKind::BitwiseAndI64, d_reg, mask)?;
    e.bin(SelectedInstructionKind::WrappingSubtractI64, r, sub_d)
}

pub(crate) fn emit_shift(
    row: &LegalizedScalarInstruction,
    value: ValueId,
    count: ValueId,
    is_left: bool,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (src_slot, _) = builder
        .resolve_wide(value)
        .ok_or_else(SelectedInstructionError::custody)?;
    let dst_slot = ensure_wide_slot(builder, result.value, integer);
    let n = limbs(integer);
    let width = u64::from(integer.bits());

    let mut e = WideEmitter::new(builder, row, vec![value, count, result.value]);
    let src_ptr = e.slot_addr(src_slot)?;
    let dst_ptr = e.slot_addr(dst_slot)?;
    let k = prepare_shift_count(&mut e, count, width, policy)?;

    // Two limbs fit in a straight-line sequence. First shift by k % 64,
    // then select the word shift. Split the complementary shift into
    // 1 + (63 - bits) to avoid a native shift by 64 when bits == 0.
    if width == 128 {
        use SelectedInstructionKind::{
            BitwiseAndI64 as And, BitwiseOrI64 as Or, WrappingShiftLeftI64 as Shl,
            WrappingShiftRightI64 as Sar, WrappingShiftRightU64 as Shr, WrappingSubtractI64 as Sub,
        };
        let [lo, hi] = e.pair_input(value, src_ptr)?;
        let zero = e.const_u64(0)?;
        let one = e.const_u64(1)?;
        let six = e.const_u64(6)?;
        let max = e.const_u64(63)?;
        let words = e.bin(Shr, k, six)?;
        let bits = e.bin(And, k, max)?;
        let inv = e.bin(Sub, max, bits)?;
        let moved = e.bin(Sub, zero, words)?;
        let same = e.bin(Sub, words, one)?;
        let signed = integer.sign() == IntegerSign::Signed;
        let (outer, inner, fill) = if is_left {
            let outer = e.bin(Shl, lo, bits)?;
            let high = e.bin(Shl, hi, bits)?;
            let half = e.bin(Shr, lo, one)?;
            let cross = e.bin(Shr, half, inv)?;
            (outer, e.bin(Or, high, cross)?, zero)
        } else {
            let outer = e.bin(if signed { Sar } else { Shr }, hi, bits)?;
            let low = e.bin(Shr, lo, bits)?;
            let half = e.bin(Shl, hi, one)?;
            let cross = e.bin(Shl, half, inv)?;
            let fill = if signed { e.bin(Sar, hi, max)? } else { zero };
            (outer, e.bin(Or, low, cross)?, fill)
        };
        let kept = e.bin(And, inner, same)?;
        let shifted = e.bin(And, outer, moved)?;
        let inner = e.bin(Or, kept, shifted)?;
        let kept = e.bin(And, outer, same)?;
        let pad = e.bin(And, fill, moved)?;
        let outer = e.bin(Or, kept, pad)?;
        let (lo, hi) = if is_left {
            (outer, inner)
        } else {
            (inner, outer)
        };
        e.pair_output(result.value, dst_ptr, lo, hi)?;
        builder
            .wide_definitions
            .push((result.value, dst_slot, result.definition_site, integer));
        return Ok(());
    }
    // sstate layout (64 bytes, 8 x u64) — keeps loop-live register pressure minimal for x86_64:
    // [0]=i, [8]=tmp_val, [16]=word_shift, [24]=bit_shift,
    // [32]=inv_shift, [40]=has_bit_shift, [48]=fill, [56]=aux (src_idx / lo_part)
    let (_, sstate) = e.alloc_scratch(64)?;
    let c6 = e.const_u64(6)?;
    let m63 = e.const_u64(63)?;
    let word_shift = e.bin(SelectedInstructionKind::WrappingShiftRightU64, k, c6)?;
    let bit_shift = e.bin(SelectedInstructionKind::BitwiseAndI64, k, m63)?;
    let c64 = e.const_u64(64)?;
    let inv_shift = e.bin(SelectedInstructionKind::WrappingSubtractI64, c64, bit_shift)?;
    let z = e.const_u64(0)?;
    let has_bit_shift = e.ne(bit_shift, z)?;
    let fill = if is_left {
        e.const_u64(0)?
    } else {
        e.sign_ext_word(src_ptr, integer)?
    };
    e.store_u64(sstate, 0, z)?;
    e.store_u64(sstate, 16, word_shift)?;
    e.store_u64(sstate, 24, bit_shift)?;
    e.store_u64(sstate, 32, inv_shift)?;
    e.store_u64(sstate, 40, has_bit_shift)?;
    e.store_u64(sstate, 48, fill)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = s.load_u64(sstate, 0)?;
            let lim = s.const_u64(u64::from(n))?;
            let cond = s.ult(i, lim)?;
            Ok(cond)
        },
        |builder| {
            if is_left {
                let in_range = {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let i = s.load_u64(sstate, 0)?;
                    let ws = s.load_u64(sstate, 16)?;
                    let z = s.const_u64(0)?;
                    s.store_u64(sstate, 8, z)?;
                    s.ule(ws, i)?
                };
                operation_control::when_nonzero(builder, row, in_range, |builder| {
                    let need_hi = {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let i = s.load_u64(sstate, 0)?;
                        let ws = s.load_u64(sstate, 16)?;
                        let bs = s.load_u64(sstate, 24)?;
                        let hbs = s.load_u64(sstate, 40)?;
                        let src_idx = s.bin(SelectedInstructionKind::WrappingSubtractI64, i, ws)?;
                        s.store_u64(sstate, 56, src_idx)?;
                        let lo_word = s.load_limb(src_ptr, src_idx)?;
                        let lo =
                            s.bin(SelectedInstructionKind::WrappingShiftLeftI64, lo_word, bs)?;
                        s.store_u64(sstate, 8, lo)?;
                        let z = s.const_u64(0)?;
                        let idx_nz = s.ne(src_idx, z)?;
                        s.bin(SelectedInstructionKind::BitwiseAndI64, hbs, idx_nz)?
                    };
                    operation_control::when_nonzero(builder, row, need_hi, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let src_idx = s.load_u64(sstate, 56)?;
                        let inv = s.load_u64(sstate, 32)?;
                        let one = s.const_u64(1)?;
                        let prev_idx =
                            s.bin(SelectedInstructionKind::WrappingSubtractI64, src_idx, one)?;
                        let prev_word = s.load_limb(src_ptr, prev_idx)?;
                        let hi = s.bin(
                            SelectedInstructionKind::WrappingShiftRightU64,
                            prev_word,
                            inv,
                        )?;
                        let lo = s.load_u64(sstate, 8)?;
                        let combined = s.bin(SelectedInstructionKind::BitwiseOrI64, lo, hi)?;
                        s.store_u64(sstate, 8, combined)
                    })
                })?;
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let i = s.load_u64(sstate, 0)?;
                let out = s.load_u64(sstate, 8)?;
                s.store_limb(dst_ptr, i, out)?;
                let one = s.const_u64(1)?;
                let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                s.store_u64(sstate, 0, ni)?;
                Ok(())
            } else {
                // Right shift:
                let lo_in = {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let i = s.load_u64(sstate, 0)?;
                    let ws = s.load_u64(sstate, 16)?;
                    let fill_v = s.load_u64(sstate, 48)?;
                    let src_idx = s.bin(SelectedInstructionKind::WrappingAddI64, i, ws)?;
                    s.store_u64(sstate, 56, src_idx)?;
                    s.store_u64(sstate, 8, fill_v)?;
                    let lim = s.const_u64(u64::from(n))?;
                    s.ult(src_idx, lim)?
                };
                operation_control::when_nonzero(builder, row, lo_in, |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let src_idx = s.load_u64(sstate, 56)?;
                    let w = s.load_limb(src_ptr, src_idx)?;
                    s.store_u64(sstate, 8, w)
                })?;
                let hi_in = {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let lo_word = s.load_u64(sstate, 8)?;
                    let bs = s.load_u64(sstate, 24)?;
                    let lo_part =
                        s.bin(SelectedInstructionKind::WrappingShiftRightU64, lo_word, bs)?;
                    let src_idx = s.load_u64(sstate, 56)?;
                    let one = s.const_u64(1)?;
                    let next_idx = s.bin(SelectedInstructionKind::WrappingAddI64, src_idx, one)?;
                    // Temporarily store lo_part in [8] and next_idx in [56]? We need both:
                    // compute hi_word into [8] after saving lo_part into dst[i]!
                    let i = s.load_u64(sstate, 0)?;
                    s.store_limb(dst_ptr, i, lo_part)?;
                    s.store_u64(sstate, 56, next_idx)?;
                    let fill_v = s.load_u64(sstate, 48)?;
                    s.store_u64(sstate, 8, fill_v)?;
                    let lim = s.const_u64(u64::from(n))?;
                    s.ult(next_idx, lim)?
                };
                operation_control::when_nonzero(builder, row, hi_in, |builder| {
                    let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let next_idx = s.load_u64(sstate, 56)?;
                    let w = s.load_limb(src_ptr, next_idx)?;
                    s.store_u64(sstate, 8, w)
                })?;
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let hi_word = s.load_u64(sstate, 8)?;
                let inv = s.load_u64(sstate, 32)?;
                let hbs = s.load_u64(sstate, 40)?;
                let hi_shifted =
                    s.bin(SelectedInstructionKind::WrappingShiftLeftI64, hi_word, inv)?;
                let z = s.const_u64(0)?;
                let hmask = s.bin(SelectedInstructionKind::WrappingSubtractI64, z, hbs)?;
                let hi_part = s.bin(SelectedInstructionKind::BitwiseAndI64, hi_shifted, hmask)?;
                let i = s.load_u64(sstate, 0)?;
                let lo_part = s.load_limb(dst_ptr, i)?;
                let out = s.bin(SelectedInstructionKind::BitwiseOrI64, lo_part, hi_part)?;
                s.store_limb(dst_ptr, i, out)?;
                let one = s.const_u64(1)?;
                let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
                s.store_u64(sstate, 0, ni)?;
                Ok(())
            }
        },
    )?;

    e.canonicalize_top_limb(dst_ptr, integer)?;
    builder
        .wide_definitions
        .push((result.value, dst_slot, result.definition_site, integer));
    Ok(())
}

/// Compare two integers (where at least one is wide `> 64` bits) across ANY
/// width pair and sign pair (`i200 < u257`, `u129 == u129`, `i64 < u128`, etc.).
pub(crate) fn emit_compare(
    row: &LegalizedScalarInstruction,
    comparison: LegalizedScalarComparison,
    left: ValueId,
    right: ValueId,
    result: LegalizedValueDefinition,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let left_wide = builder.resolve_wide(left);
    let right_wide = builder.resolve_wide(right);

    let mut e = WideEmitter::new(builder, row, vec![left, right, result.value]);

    // Extract (ptr, limbs, signed, ext_word, sign_bit) for each operand.
    let (a_ptr, a_limbs, a_ext, a_neg) = if let Some((slot, int)) = left_wide {
        let ptr = e.slot_addr(slot)?;
        let ext = e.sign_ext_word(ptr, int)?;
        let neg = e.sign_bit(ptr, int)?;
        (ptr, limbs(int), ext, neg)
    } else {
        let (_, reg, _, scalar) = e
            .builder
            .resolve(left)
            .ok_or_else(SelectedInstructionError::custody)?;
        let signed =
            matches!(scalar, ClosedScalarType::Integer(i) if i.sign() == IntegerSign::Signed);
        let (_, ptr) = e.alloc_scratch(8)?;
        e.store_u64(ptr, 0, reg)?;
        let (ext, neg) = if signed {
            let c63 = e.const_u64(63)?;
            (
                e.bin(SelectedInstructionKind::WrappingShiftRightI64, reg, c63)?,
                e.bin(SelectedInstructionKind::WrappingShiftRightU64, reg, c63)?,
            )
        } else {
            (e.const_u64(0)?, e.const_u64(0)?)
        };
        (ptr, 1, ext, neg)
    };

    let (b_ptr, b_limbs, b_ext, b_neg) = if let Some((slot, int)) = right_wide {
        let ptr = e.slot_addr(slot)?;
        let ext = e.sign_ext_word(ptr, int)?;
        let neg = e.sign_bit(ptr, int)?;
        (ptr, limbs(int), ext, neg)
    } else {
        let (_, reg, _, scalar) = e
            .builder
            .resolve(right)
            .ok_or_else(SelectedInstructionError::custody)?;
        let signed =
            matches!(scalar, ClosedScalarType::Integer(i) if i.sign() == IntegerSign::Signed);
        let (_, ptr) = e.alloc_scratch(8)?;
        e.store_u64(ptr, 0, reg)?;
        let (ext, neg) = if signed {
            let c63 = e.const_u64(63)?;
            (
                e.bin(SelectedInstructionKind::WrappingShiftRightI64, reg, c63)?,
                e.bin(SelectedInstructionKind::WrappingShiftRightU64, reg, c63)?,
            )
        } else {
            (e.const_u64(0)?, e.const_u64(0)?)
        };
        (ptr, 1, ext, neg)
    };

    let max_limbs = a_limbs.max(b_limbs);

    // cstate: [0]=idx (max_limbs down to 0), [8]=ord (0=eq, 1=lt, 2=gt), [16]=av_tmp, [24]=bv_tmp
    let (_, cstate) = e.alloc_scratch(32)?;
    let ml_reg = e.const_u64(u64::from(max_limbs))?;
    e.store_u64(cstate, 0, ml_reg)?;

    // Check sign mismatch first: when the signs differ we already know the
    // ordering and `init_ord != 0` skips the MSB-to-LSB limb loop entirely.
    // If a_neg == 1 && b_neg == 0 -> ord = 1 (lt)
    // If a_neg == 0 && b_neg == 1 -> ord = 2 (gt)
    // Else -> ord = 0 (eq, enter loop)
    let z = e.const_u64(0)?;
    let a_pos = e.eq(a_neg, z)?;
    let b_pos = e.eq(b_neg, z)?;
    let a_lt_b_sign = e.bin(SelectedInstructionKind::BitwiseAndI64, a_neg, b_pos)?;
    let a_gt_b_sign = e.bin(SelectedInstructionKind::BitwiseAndI64, a_pos, b_neg)?;
    let two = e.const_u64(2)?;
    let gt2 = e.bin(
        SelectedInstructionKind::WrappingMultiplyI64,
        a_gt_b_sign,
        two,
    )?;
    let init_ord = e.bin(SelectedInstructionKind::BitwiseOrI64, a_lt_b_sign, gt2)?;
    e.store_u64(cstate, 8, init_ord)?;

    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let j = s.load_u64(cstate, 0)?;
            let ord = s.load_u64(cstate, 8)?;
            let z = s.const_u64(0)?;
            let j_nz = s.ne(j, z)?;
            let ord_eq = s.eq(ord, z)?;
            let cond = s.bin(SelectedInstructionKind::BitwiseAndI64, j_nz, ord_eq)?;
            Ok(cond)
        },
        |builder| {
            let (idx, a_in, b_in) = {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let j = s.load_u64(cstate, 0)?;
                let one = s.const_u64(1)?;
                let idx = s.bin(SelectedInstructionKind::WrappingSubtractI64, j, one)?;
                s.store_u64(cstate, 0, idx)?;
                s.store_u64(cstate, 16, a_ext)?;
                s.store_u64(cstate, 24, b_ext)?;
                let al = s.const_u64(u64::from(a_limbs))?;
                let bl = s.const_u64(u64::from(b_limbs))?;
                let a_in = s.ult(idx, al)?;
                let b_in = s.ult(idx, bl)?;
                (idx, a_in, b_in)
            };
            operation_control::when_nonzero(builder, row, a_in, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let v = s.load_limb(a_ptr, idx)?;
                s.store_u64(cstate, 16, v)?;
                Ok(())
            })?;
            operation_control::when_nonzero(builder, row, b_in, |builder| {
                let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                let v = s.load_limb(b_ptr, idx)?;
                s.store_u64(cstate, 24, v)?;
                Ok(())
            })?;
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let av = s.load_u64(cstate, 16)?;
            let bv = s.load_u64(cstate, 24)?;
            let lt = s.ult(av, bv)?;
            let gt = s.ult(bv, av)?;
            let two = s.const_u64(2)?;
            let gt2 = s.bin(SelectedInstructionKind::WrappingMultiplyI64, gt, two)?;
            let st = s.bin(SelectedInstructionKind::BitwiseOrI64, lt, gt2)?;
            s.store_u64(cstate, 8, st)?;
            Ok(())
        },
    )?;

    let ord = e.load_u64(cstate, 8)?;
    let bool_val = match comparison {
        LegalizedScalarComparison::Equal => {
            let z = e.const_u64(0)?;
            e.eq(ord, z)?
        }
        LegalizedScalarComparison::LessThan => {
            let one = e.const_u64(1)?;
            e.eq(ord, one)?
        }
        LegalizedScalarComparison::LessOrEqual => {
            let two = e.const_u64(2)?;
            e.ne(ord, two)?
        }
    };
    let out = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_copy_i64(
        bool_val,
        out,
        super::operation_provenance(row, vec![result.value]),
    )?;
    Ok(out)
}

pub(crate) fn emit_convert_with_policy(
    row: &LegalizedScalarInstruction,
    operand: ValueId,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let dst_int = match result.scalar_type {
        ClosedScalarType::Integer(i) => i,
        ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::IeeeFloat(_)
        | ClosedScalarType::Callable(_) => return Err(SelectedInstructionError::custody()),
    };
    let src_wide = builder.resolve_wide(operand);
    let dst_wide = is_wide_integer(result.scalar_type);

    match (src_wide, dst_wide) {
        // Case 1: Narrow (<= 64) -> Wide (> 64)
        (None, Some(dst_int)) => {
            let (_, src_reg, _, src_scalar) = builder
                .resolve(operand)
                .ok_or_else(SelectedInstructionError::custody)?;
            let src_signed = matches!(
                src_scalar,
                ClosedScalarType::Integer(i) if i.sign() == IntegerSign::Signed
            );
            let dst_signed = dst_int.sign() == IntegerSign::Signed;
            let dst_slot = ensure_wide_slot(builder, result.value, dst_int);
            let n = limbs(dst_int);

            let mut e = WideEmitter::new(builder, row, vec![operand, result.value]);
            let dst_ptr = e.slot_addr(dst_slot)?;
            let ext = if src_signed {
                let c63 = e.const_u64(63)?;
                e.bin(SelectedInstructionKind::WrappingShiftRightI64, src_reg, c63)?
            } else {
                e.const_u64(0)?
            };
            e.store_u64(dst_ptr, 0, src_reg)?;
            e.fill_limbs(dst_ptr, 1, n, ext)?;
            if dst_int.bits() == 128
                && !(src_signed
                    && !dst_signed
                    && matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating))
            {
                let extension = if src_signed {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                e.remember_pair(result.value, [src_reg, ext], Some(extension));
            }

            if src_signed
                && !dst_signed
                && matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating)
            {
                let z = e.const_u64(0)?;
                let is_neg = e.slt(src_reg, z)?;
                if policy == WidePolicy::Trapping {
                    e.trap_if_nonzero(is_neg)?;
                } else {
                    let prov = e.provenance.clone();
                    let next_slot = &mut e.next_scratch_slot;
                    operation_control::when_nonzero(e.builder, row, is_neg, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        s.next_scratch_slot = *next_slot;
                        s.write_min(dst_ptr, dst_int)?;
                        *next_slot = s.next_scratch_slot;
                        Ok(())
                    })?;
                }
            }
            e.canonicalize_top_limb(dst_ptr, dst_int)?;
            builder.wide_definitions.push((
                result.value,
                dst_slot,
                result.definition_site,
                dst_int,
            ));
            Ok(())
        }
        // Case 2: Wide (> 64) -> Narrow (<= 64)
        (Some((src_slot, src_int)), None) => {
            let src_limbs = limbs(src_int);
            let src_signed = src_int.sign() == IntegerSign::Signed;
            let dst_bits = dst_int.bits();
            let dst_signed = dst_int.sign() == IntegerSign::Signed;

            let mut e = WideEmitter::new(builder, row, vec![operand, result.value]);
            let src_ptr = e.slot_addr(src_slot)?;
            let low = e.load_u64(src_ptr, 0)?;

            let raw = if matches!(policy, WidePolicy::Exact | WidePolicy::Wrapping) {
                low
            } else {
                // Check range: does source fit in [dst_min, dst_max]?
                // Expected upper limbs: 0 if result is non-negative, !0u64 if signed negative.
                let (_, res_slot) = e.alloc_scratch(8)?;
                e.store_u64(res_slot, 0, low)?;
                let src_neg = if src_signed {
                    e.sign_bit(src_ptr, src_int)?
                } else {
                    e.const_u64(0)?
                };
                // Determine expected fill word for upper limbs [1..src_limbs] and top bits of limb 0.
                let (too_low, too_high) = if !dst_signed {
                    // Unsigned target [0 .. 2^dst_bits - 1]:
                    // too_low iff src_neg != 0.
                    // too_high iff !src_neg && (any upper limb != 0 || (dst_bits < 64 && (low >> dst_bits) != 0)).
                    let hi_nz = any_upper_limb_ne(&mut e, src_ptr, 1, src_limbs, 0)?;
                    let lo_hi = if dst_bits < 64 {
                        let sh = e.const_u64(u64::from(dst_bits))?;
                        let shifted =
                            e.bin(SelectedInstructionKind::WrappingShiftRightU64, low, sh)?;
                        let z = e.const_u64(0)?;
                        e.ne(shifted, z)?
                    } else {
                        e.const_u64(0)?
                    };
                    let any_hi = e.bin(SelectedInstructionKind::BitwiseOrI64, hi_nz, lo_hi)?;
                    let z = e.const_u64(0)?;
                    let not_neg = e.eq(src_neg, z)?;
                    let too_high =
                        e.bin(SelectedInstructionKind::BitwiseAndI64, not_neg, any_hi)?;
                    (src_neg, too_high)
                } else {
                    // Signed target [-2^(dst_bits-1) .. 2^(dst_bits-1) - 1]:
                    // Fits iff:
                    // - if src_neg == 0: upper limbs == 0 AND low <= max_pos (2^(dst_bits-1) - 1)
                    // - if src_neg == 1: upper limbs == !0 AND low >= min_neg (sign-extended -2^(dst_bits-1))
                    let max_pos = if dst_bits == 64 {
                        i64::MAX as u64
                    } else {
                        (1u64 << (dst_bits - 1)) - 1
                    };
                    let min_neg = if dst_bits == 64 {
                        i64::MIN as u64
                    } else {
                        !((1u64 << (dst_bits - 1)) - 1)
                    };
                    let z = e.const_u64(0)?;
                    let not_neg = e.eq(src_neg, z)?;

                    let hi_ne_0 = any_upper_limb_ne(&mut e, src_ptr, 1, src_limbs, 0)?;
                    let max_reg = e.const_u64(max_pos)?;
                    let lo_gt_max = e.ult(max_reg, low)?;
                    let pos_ovf =
                        e.bin(SelectedInstructionKind::BitwiseOrI64, hi_ne_0, lo_gt_max)?;
                    let too_high =
                        e.bin(SelectedInstructionKind::BitwiseAndI64, not_neg, pos_ovf)?;

                    let too_low = if src_signed {
                        let hi_ne_ones =
                            any_upper_limb_ne(&mut e, src_ptr, 1, src_limbs, u64::MAX)?;
                        let min_reg = e.const_u64(min_neg)?;
                        let lo_lt_min = e.ult(low, min_reg)?;
                        let neg_ovf =
                            e.bin(SelectedInstructionKind::BitwiseOrI64, hi_ne_ones, lo_lt_min)?;
                        e.bin(SelectedInstructionKind::BitwiseAndI64, src_neg, neg_ovf)?
                    } else {
                        e.const_u64(0)?
                    };
                    (too_low, too_high)
                };

                if policy == WidePolicy::Trapping {
                    let bad = e.bin(SelectedInstructionKind::BitwiseOrI64, too_low, too_high)?;
                    e.trap_if_nonzero(bad)?;
                } else {
                    let (min_val, max_val) = if !dst_signed {
                        (
                            0u64,
                            if dst_bits == 64 {
                                u64::MAX
                            } else {
                                (1u64 << dst_bits) - 1
                            },
                        )
                    } else if dst_bits == 64 {
                        (i64::MIN as u64, i64::MAX as u64)
                    } else {
                        (
                            !((1u64 << (dst_bits - 1)) - 1),
                            (1u64 << (dst_bits - 1)) - 1,
                        )
                    };
                    let prov = e.provenance.clone();
                    operation_control::when_nonzero(e.builder, row, too_low, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let mv = s.const_u64(min_val)?;
                        s.store_u64(res_slot, 0, mv)?;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(e.builder, row, too_high, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let mv = s.const_u64(max_val)?;
                        s.store_u64(res_slot, 0, mv)?;
                        Ok(())
                    })?;
                }
                e.load_u64(res_slot, 0)?
            };

            // Normalize narrow result to its canonical 64-bit carrier (mask or sign-extend for < 64 bits).
            let normalized = if dst_bits < 64 {
                if !dst_signed {
                    let mask = e.const_u64((1u64 << dst_bits) - 1)?;
                    e.bin(SelectedInstructionKind::BitwiseAndI64, raw, mask)?
                } else {
                    let sh = e.const_u64(u64::from(64 - dst_bits))?;
                    let shl = e.bin(SelectedInstructionKind::WrappingShiftLeftI64, raw, sh)?;
                    e.bin(SelectedInstructionKind::WrappingShiftRightI64, shl, sh)?
                }
            } else {
                raw
            };
            let out = builder.register(result.value, result.definition_site, result.scalar_type)?;
            builder.emit_copy_i64(
                normalized,
                out,
                super::operation_provenance(row, vec![result.value]),
            )?;
            builder.definitions.push((
                result.value,
                out,
                result.definition_site,
                result.scalar_type,
            ));
            Ok(())
        }
        // Case 3: Wide (> 64) -> Wide (> 64)
        (Some((src_slot, src_int)), Some(dst_int)) => {
            let src_limbs = limbs(src_int);
            let dst_limbs = limbs(dst_int);
            let dst_slot = ensure_wide_slot(builder, result.value, dst_int);

            let mut e = WideEmitter::new(builder, row, vec![operand, result.value]);
            let src_ptr = e.slot_addr(src_slot)?;
            let dst_ptr = e.slot_addr(dst_slot)?;

            let copy_n = src_limbs.min(dst_limbs);
            e.copy_limbs(src_ptr, dst_ptr, copy_n)?;
            if dst_limbs > src_limbs {
                let ext = e.sign_ext_word(src_ptr, src_int)?;
                e.fill_limbs(dst_ptr, src_limbs, dst_limbs, ext)?;
            }

            if matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating) {
                // Check if source fits in dst_int by checking:
                // 1) negative src into unsigned dst -> too_low
                // 2) any bits at or above dst_int's value width differ from expected sign-ext
                let src_signed = src_int.sign() == IntegerSign::Signed;
                let dst_signed = dst_int.sign() == IntegerSign::Signed;
                let src_neg = if src_signed {
                    e.sign_bit(src_ptr, src_int)?
                } else {
                    e.const_u64(0)?
                };
                let z = e.const_u64(0)?;
                let not_neg = e.eq(src_neg, z)?;

                // Canonicalize dst_ptr temporarily to check round-trip equivalence against src_ptr!
                // Wait: a canonical N-bit integer `src` fits in `dst_int` IFF:
                // - if `!dst_signed`: `src_neg == 0` AND all bits of `src` at position >= `dst_bits` are 0!
                // - if `dst_signed`: all bits of `src` at position >= `dst_bits - 1` equal `src_neg`!
                let dst_bits = dst_int.bits();
                let (too_low, too_high) = if !dst_signed {
                    let hi_nz = wide_has_bits_at_or_above(&mut e, src_ptr, src_limbs, dst_bits, 0)?;
                    let too_high = e.bin(SelectedInstructionKind::BitwiseAndI64, not_neg, hi_nz)?;
                    (src_neg, too_high)
                } else {
                    let pos_bad =
                        wide_has_bits_at_or_above(&mut e, src_ptr, src_limbs, dst_bits - 1, 0)?;
                    let too_high =
                        e.bin(SelectedInstructionKind::BitwiseAndI64, not_neg, pos_bad)?;
                    let too_low = if src_signed {
                        let neg_bad = wide_has_bits_at_or_above(
                            &mut e,
                            src_ptr,
                            src_limbs,
                            dst_bits - 1,
                            u64::MAX,
                        )?;
                        e.bin(SelectedInstructionKind::BitwiseAndI64, src_neg, neg_bad)?
                    } else {
                        e.const_u64(0)?
                    };
                    (too_low, too_high)
                };

                if policy == WidePolicy::Trapping {
                    let bad = e.bin(SelectedInstructionKind::BitwiseOrI64, too_low, too_high)?;
                    e.trap_if_nonzero(bad)?;
                } else {
                    let prov = e.provenance.clone();
                    let next_slot = &mut e.next_scratch_slot;
                    operation_control::when_nonzero(e.builder, row, too_low, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        s.next_scratch_slot = *next_slot;
                        s.write_min(dst_ptr, dst_int)?;
                        *next_slot = s.next_scratch_slot;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(e.builder, row, too_high, |builder| {
                        let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
                        s.next_scratch_slot = *next_slot;
                        s.write_max(dst_ptr, dst_int)?;
                        *next_slot = s.next_scratch_slot;
                        Ok(())
                    })?;
                }
            }

            e.canonicalize_top_limb(dst_ptr, dst_int)?;
            builder.wide_definitions.push((
                result.value,
                dst_slot,
                result.definition_site,
                dst_int,
            ));
            Ok(())
        }
        (None, None) => Err(SelectedInstructionError::custody()),
    }
}

/// Returns 1 if any limb in `[start..end)` of `ptr` differs from `expected`.
fn any_upper_limb_ne(
    e: &mut WideEmitter<'_, '_>,
    ptr: VirtualRegisterId,
    start: u32,
    end: u32,
    expected: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if start >= end {
        return e.const_u64(0);
    }
    let (_, st) = e.alloc_scratch(16)?; // [0]=idx, [8]=found
    let s_reg = e.const_u64(u64::from(start))?;
    let z = e.const_u64(0)?;
    e.store_u64(st, 0, s_reg)?;
    e.store_u64(st, 8, z)?;
    let row = e.row;
    let prov = e.provenance.clone();
    operation_control::while_nonzero(
        e.builder,
        row,
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = s.load_u64(st, 0)?;
            let lim = s.const_u64(u64::from(end))?;
            let cond = s.ult(i, lim)?;
            Ok(cond)
        },
        |builder| {
            let mut s = WideEmitter::sub(builder, row, prov.clone(), 0);
            let i = s.load_u64(st, 0)?;
            let v = s.load_limb(ptr, i)?;
            let exp = s.const_u64(expected)?;
            let ne = s.ne(v, exp)?;
            let cur = s.load_u64(st, 8)?;
            let nxt = s.bin(SelectedInstructionKind::BitwiseOrI64, cur, ne)?;
            s.store_u64(st, 8, nxt)?;
            let one = s.const_u64(1)?;
            let ni = s.bin(SelectedInstructionKind::WrappingAddI64, i, one)?;
            s.store_u64(st, 0, ni)?;
            Ok(())
        },
    )?;
    e.load_u64(st, 8)
}

/// Returns 1 if any bit at position `>= bit_pos` in `ptr[0..src_limbs]` differs from `expected_fill` (`0` or `u64::MAX`).
fn wide_has_bits_at_or_above(
    e: &mut WideEmitter<'_, '_>,
    ptr: VirtualRegisterId,
    src_limbs: u32,
    bit_pos: u16,
    expected_fill: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let start_limb = u32::from(bit_pos / 64);
    let bit_in_limb = bit_pos % 64;
    if start_limb >= src_limbs {
        return e.const_u64(0);
    }
    if bit_in_limb == 0 {
        return any_upper_limb_ne(e, ptr, start_limb, src_limbs, expected_fill);
    }
    let w = e.load_u64(ptr, start_limb * 8)?;
    let sh = e.const_u64(u64::from(bit_in_limb))?;
    let hi = e.bin(SelectedInstructionKind::WrappingShiftRightU64, w, sh)?;
    let exp = e.const_u64(expected_fill >> bit_in_limb)?;
    let partial = e.ne(hi, exp)?;
    let full_start = start_limb + 1;
    if full_start >= src_limbs {
        return Ok(partial);
    }
    let upper = any_upper_limb_ne(e, ptr, full_start, src_limbs, expected_fill)?;
    e.bin(SelectedInstructionKind::BitwiseOrI64, partial, upper)
}

#[cfg(test)]
mod tests {
    #[test]
    fn three_fold_barrett_matches_exact_mod_across_wide_divisors() {
        fn fold(x: u64, shift: u32, d: u64) -> u64 {
            let radix = 1u64 << shift;
            let low = x & (radix - 1);
            let high = x >> shift;
            high.wrapping_mul(radix % d).wrapping_add(low)
        }
        fn mod_3fold(input: u64, d: u64) -> u64 {
            if d.is_power_of_two() {
                return input & (d - 1);
            }
            let x = fold(input, 32, d);
            let x = fold(x, 24, d);
            let x = fold(x, 16, d);
            let recip = (1u64 << 35) / d;
            let q = x.checked_mul(recip).expect("no overflow") >> 35;
            let r = x - q * d;
            if r >= d { r - d } else { r }
        }
        let samples = [
            0u64,
            1,
            64,
            65,
            4095,
            4096,
            (1u64 << 32) - 1,
            1u64 << 32,
            (1u64 << 63) - 1,
            1u64 << 63,
            u64::MAX - 1,
            u64::MAX,
            0x1234_5678_9abc_def0,
            0xfedc_ba98_7654_3210,
        ];
        for d in 65u64..=4096 {
            for &x in &samples {
                assert_eq!(mod_3fold(x, d), x % d, "mismatch for x={x} d={d}");
            }
        }
    }
}
