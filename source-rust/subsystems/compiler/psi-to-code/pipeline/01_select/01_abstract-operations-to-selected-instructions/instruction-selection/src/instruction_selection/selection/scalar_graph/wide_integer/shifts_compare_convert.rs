// Lowers N-limb shifts, mixed-width integer comparisons, and exact/trapping/saturating conversions for `65..=4096`-bit fixed integers.

use super::arithmetic::WidePolicy;
use super::{WideEmitter, ensure_wide_slot, is_wide_integer, limbs};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, IntegerSign, SelectedInstructionKind, VirtualRegisterId, operation_control,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::{LegalizedScalarComparison, LegalizedValueDefinition};
use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, ValueId};

/// Reduce or validate a shift count for a `W`-bit wide integer (`65..=4096`).
/// Returns a 64-bit register holding `k` in `0..W`.
fn prepare_shift_count(
    emitter: &mut WideEmitter<'_, '_>,
    count_value: ValueId,
    width: u64,
    policy: WidePolicy,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some((c_slot, c_int)) = emitter.builder.resolve_wide(count_value) {
        // Wide shift count: check or reduce modulo `width` (which fits in u16 <= 4096).
        let c_ptr = emitter.slot_addr(c_slot)?;
        // A power-of-two modulus depends only on the low bits, including
        // for a negative two's-complement count.
        if width.is_power_of_two() && matches!(policy, WidePolicy::Wrapping) {
            let low = emitter.load_u64(c_ptr, 0)?;
            let mask = emitter.const_u64(width - 1)?;
            return emitter.bin(SelectedInstructionKind::BitwiseAndI64, low, mask);
        }
        let c_limbs = limbs(c_int);
        let c_signed = c_int.sign() == IntegerSign::Signed;
        match policy {
            WidePolicy::Exact => emitter.load_u64(c_ptr, 0),
            WidePolicy::Trapping => {
                // Must have 0 <= count < width: sign == 0, upper limbs == 0, limb0 < width.
                let (_, sptr) = emitter.alloc_scratch(16)?;
                let one = emitter.const_u64(1)?;
                let zero = emitter.const_u64(0)?;
                emitter.store_u64(sptr, 0, one)?;
                emitter.store_u64(sptr, 8, zero)?;
                let row = emitter.row;
                let prov = emitter.provenance.clone();
                operation_control::while_nonzero(
                    emitter.builder,
                    row,
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let limb_index = sub_emitter.load_u64(sptr, 0)?;
                        let limit = sub_emitter.const_u64(u64::from(c_limbs))?;
                        let cond = sub_emitter.ult(limb_index, limit)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let limb_index = sub_emitter.load_u64(sptr, 0)?;
                        let limb_value = sub_emitter.load_limb(c_ptr, limb_index)?;
                        let accumulator = sub_emitter.load_u64(sptr, 8)?;
                        let next_flag = sub_emitter.bin(
                            SelectedInstructionKind::BitwiseOrI64,
                            accumulator,
                            limb_value,
                        )?;
                        sub_emitter.store_u64(sptr, 8, next_flag)?;
                        let one = sub_emitter.const_u64(1)?;
                        let ni = sub_emitter.bin(
                            SelectedInstructionKind::WrappingAddI64,
                            limb_index,
                            one,
                        )?;
                        sub_emitter.store_u64(sptr, 0, ni)?;
                        Ok(())
                    },
                )?;
                let hi_or = emitter.load_u64(sptr, 8)?;
                let zero = emitter.const_u64(0)?;
                let hi_nz = emitter.ne(hi_or, zero)?;
                let low_limb = emitter.load_u64(c_ptr, 0)?;
                let w_reg = emitter.const_u64(width)?;
                let ge_w = emitter.ule(w_reg, low_limb)?;
                let bad = emitter.bin(SelectedInstructionKind::BitwiseOrI64, hi_nz, ge_w)?;
                emitter.trap_if_nonzero(bad)?;
                Ok(low_limb)
            }
            WidePolicy::Wrapping => {
                // Compute unsigned `|c| mod width` via Horner's method over limbs:
                // Since width <= 4096, `(rem * (2^64 mod width) + (limb mod width)) mod width`
                // never overflows 64 bits (`4095 * 4095 + 4095 < 2^25`)!
                let base_mod = ((1u128 << 64) % u128::from(width)) as u64;
                let (_, work_pointer) = emitter.alloc_scratch(c_limbs * 8)?;
                emitter.copy_limbs(c_ptr, work_pointer, c_limbs)?;
                let neg = if c_signed {
                    let sb = emitter.sign_bit(c_ptr, c_int)?;
                    let row = emitter.row;
                    let prov = emitter.provenance.clone();
                    let next_slot = &mut emitter.next_scratch_slot;
                    operation_control::when_nonzero(emitter.builder, row, sb, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        sub_emitter.next_scratch_slot = *next_slot;
                        super::arithmetic::emit_negate_in_place(
                            &mut sub_emitter,
                            work_pointer,
                            c_limbs,
                        )?;
                        *next_slot = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                    let rem_bits = c_int.bits() % 64;
                    if rem_bits != 0 {
                        let mask = emitter.const_u64((1u64 << rem_bits) - 1)?;
                        let top = emitter.load_u64(work_pointer, (c_limbs - 1) * 8)?;
                        let top = emitter.bin(SelectedInstructionKind::BitwiseAndI64, top, mask)?;
                        emitter.store_u64(work_pointer, (c_limbs - 1) * 8, top)?;
                    }
                    Some(sb)
                } else {
                    None
                };
                // state: [0]=j (c_limbs down to 0), [8]=rem
                let (_, rstate) = emitter.alloc_scratch(16)?;
                let cl_reg = emitter.const_u64(u64::from(c_limbs))?;
                let zero = emitter.const_u64(0)?;
                emitter.store_u64(rstate, 0, cl_reg)?;
                emitter.store_u64(rstate, 8, zero)?;
                let row = emitter.row;
                let prov = emitter.provenance.clone();
                operation_control::while_nonzero(
                    emitter.builder,
                    row,
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let loop_index = sub_emitter.load_u64(rstate, 0)?;
                        let zero = sub_emitter.const_u64(0)?;
                        let cond = sub_emitter.ne(loop_index, zero)?;
                        Ok(cond)
                    },
                    |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let loop_index = sub_emitter.load_u64(rstate, 0)?;
                        let one = sub_emitter.const_u64(1)?;
                        let limb_index = sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            loop_index,
                            one,
                        )?;
                        sub_emitter.store_u64(rstate, 0, limb_index)?;
                        let limb = sub_emitter.load_limb(work_pointer, limb_index)?;
                        let bm = sub_emitter.const_u64(base_mod)?;
                        let remainder = sub_emitter.load_u64(rstate, 8)?;
                        let limb_mod = u64_mod_width(&mut sub_emitter, limb, width)?;
                        let scaled = sub_emitter.bin(
                            SelectedInstructionKind::WrappingMultiplyI64,
                            remainder,
                            bm,
                        )?;
                        let sum = sub_emitter.bin(
                            SelectedInstructionKind::WrappingAddI64,
                            scaled,
                            limb_mod,
                        )?;
                        let next_rem = u64_mod_width(&mut sub_emitter, sum, width)?;
                        sub_emitter.store_u64(rstate, 8, next_rem)?;
                        Ok(())
                    },
                )?;
                let remainder = emitter.load_u64(rstate, 8)?;
                if let Some(neg) = neg {
                    // Euclidean mod for negative: if rem != 0 { width - rem } else { 0 }.
                    let zero = emitter.const_u64(0)?;
                    let rem_nz = emitter.ne(remainder, zero)?;
                    let need_flip =
                        emitter.bin(SelectedInstructionKind::BitwiseAndI64, neg, rem_nz)?;
                    let w_reg = emitter.const_u64(width)?;
                    let flipped = emitter.bin(
                        SelectedInstructionKind::WrappingSubtractI64,
                        w_reg,
                        remainder,
                    )?;
                    let mask = emitter.bin(
                        SelectedInstructionKind::WrappingSubtractI64,
                        zero,
                        need_flip,
                    )?;
                    let nmask = emitter.not(mask)?;
                    let flipped_part =
                        emitter.bin(SelectedInstructionKind::BitwiseAndI64, flipped, mask)?;
                    let kept_part =
                        emitter.bin(SelectedInstructionKind::BitwiseAndI64, remainder, nmask)?;
                    emitter.bin(
                        SelectedInstructionKind::BitwiseOrI64,
                        flipped_part,
                        kept_part,
                    )
                } else {
                    Ok(remainder)
                }
            }
            WidePolicy::Saturating => Err(SelectedInstructionError::custody()),
        }
    } else {
        // Narrow (<= 64-bit) shift count.
        let (_, count_reg, _, count_scalar) = emitter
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
                let w_reg = emitter.const_u64(width)?;
                let bad = emitter.ule(w_reg, count_reg)?;
                emitter.trap_if_nonzero(bad)?;
                Ok(count_reg)
            }
            WidePolicy::Wrapping => {
                if !count_signed {
                    u64_mod_width(emitter, count_reg, width)
                } else {
                    // Bias signed 64-bit count by 2^63 into [0, 2^64), reduce mod width,
                    // then add modular complement of 2^63 mod width (exact Euclidean mod!).
                    let bias = emitter.const_u64(1u64 << 63)?;
                    let biased =
                        emitter.bin(SelectedInstructionKind::BitwiseXorI64, count_reg, bias)?;
                    let reduced = u64_mod_width(emitter, biased, width)?;
                    let corr = (width - ((1u64 << 63) % width)) % width;
                    if corr == 0 {
                        Ok(reduced)
                    } else {
                        let c_reg = emitter.const_u64(corr)?;
                        let sum =
                            emitter.bin(SelectedInstructionKind::WrappingAddI64, reduced, c_reg)?;
                        let w_reg = emitter.const_u64(width)?;
                        let ge = emitter.ule(w_reg, sum)?;
                        let zero = emitter.const_u64(0)?;
                        let mask =
                            emitter.bin(SelectedInstructionKind::WrappingSubtractI64, zero, ge)?;
                        let sub_w =
                            emitter.bin(SelectedInstructionKind::BitwiseAndI64, w_reg, mask)?;
                        emitter.bin(SelectedInstructionKind::WrappingSubtractI64, sum, sub_w)
                    }
                }
            }
            WidePolicy::Saturating => Err(SelectedInstructionError::custody()),
        }
    }
}

/// Exact unsigned `x mod d` for `d in 65..=4096` using division-free Barrett/fold reduction.
fn u64_mod_width(
    emitter: &mut WideEmitter<'_, '_>,
    input: VirtualRegisterId,
    divisor: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if divisor.is_power_of_two() {
        let mask = emitter.const_u64(divisor - 1)?;
        return emitter.bin(SelectedInstructionKind::BitwiseAndI64, input, mask);
    }
    let fold = |fold_emitter: &mut WideEmitter<'_, '_>,
                value: VirtualRegisterId,
                shift: u32|
     -> Result<VirtualRegisterId, SelectedInstructionError> {
        let radix = 1u64 << shift;
        let low_mask = fold_emitter.const_u64(radix - 1)?;
        let low = fold_emitter.bin(SelectedInstructionKind::BitwiseAndI64, value, low_mask)?;
        let sh = fold_emitter.const_u64(u64::from(shift))?;
        let high = fold_emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, value, sh)?;
        let weight = fold_emitter.const_u64(radix % divisor)?;
        let weighted =
            fold_emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, high, weight)?;
        fold_emitter.bin(SelectedInstructionKind::WrappingAddI64, weighted, low)
    };
    // 3-fold reduction (`32 -> 24 -> 16`) for `divisor in 65..=4096` (non-power-of-two <= 4095):
    //   after fold(32): x < 4095 * 2^32 < 2^44
    //   after fold(24): x < 4095 * 2^20 + 2^24 < 4.31e9
    //   after fold(16): x < 65_744 * 4095 + 65_535 < 2.70e8 < 2^29
    // Using M = floor(2^35 / d), x * M < 1.43e17 << u64::MAX and
    // q = (x * M) >> 35 satisfies 0 <= true_q - q <= 1, so r = x - q*d in [0, 2*d).
    let folded = fold(emitter, input, 32)?;
    let folded = fold(emitter, folded, 24)?;
    let folded = fold(emitter, folded, 16)?;
    let recip = emitter.const_u64((1u64 << 35) / divisor)?;
    let prod = emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, folded, recip)?;
    let c35 = emitter.const_u64(35)?;
    let quotient = emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, prod, c35)?;
    let d_reg = emitter.const_u64(divisor)?;
    let mult = emitter.bin(
        SelectedInstructionKind::WrappingMultiplyI64,
        quotient,
        d_reg,
    )?;
    let remainder = emitter.bin(SelectedInstructionKind::WrappingSubtractI64, folded, mult)?;
    let ge = emitter.ule(d_reg, remainder)?;
    let zero = emitter.const_u64(0)?;
    let mask = emitter.bin(SelectedInstructionKind::WrappingSubtractI64, zero, ge)?;
    let sub_d = emitter.bin(SelectedInstructionKind::BitwiseAndI64, d_reg, mask)?;
    emitter.bin(
        SelectedInstructionKind::WrappingSubtractI64,
        remainder,
        sub_d,
    )
}

pub(crate) fn emit_shift(
    row: &EmissionRow<'_>,
    value: ValueId,
    count: ValueId,
    is_left: bool,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    integer: ClosedIntegerType,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (source_slot, _) = builder
        .resolve_wide(value)
        .ok_or_else(SelectedInstructionError::custody)?;
    let destination_slot = ensure_wide_slot(builder, result.value, integer);
    let limb_count = limbs(integer);
    let width = u64::from(integer.bits());

    let mut emitter = WideEmitter::new(builder, row, vec![value, count, result.value]);
    let source_pointer = emitter.slot_addr(source_slot)?;
    let destination_pointer = emitter.slot_addr(destination_slot)?;
    let shift_count = prepare_shift_count(&mut emitter, count, width, policy)?;

    // Two limbs fit in a straight-line sequence. First shift by k % 64,
    // then select the word shift. Split the complementary shift into
    // 1 + (63 - bits) to avoid a native shift by 64 when bits == 0.
    if width == 128 {
        use SelectedInstructionKind::{
            BitwiseAndI64 as And, BitwiseOrI64 as Or, WrappingShiftLeftI64 as Shl,
            WrappingShiftRightI64 as Sar, WrappingShiftRightU64 as Shr, WrappingSubtractI64 as Sub,
        };
        let [low_word, high_word] = emitter.pair_input(value, source_pointer)?;
        let zero = emitter.const_u64(0)?;
        let one = emitter.const_u64(1)?;
        let six = emitter.const_u64(6)?;
        let max = emitter.const_u64(63)?;
        let words = emitter.bin(Shr, shift_count, six)?;
        let bits = emitter.bin(And, shift_count, max)?;
        let inv = emitter.bin(Sub, max, bits)?;
        let moved = emitter.bin(Sub, zero, words)?;
        let same = emitter.bin(Sub, words, one)?;
        let signed = integer.sign() == IntegerSign::Signed;
        let (outer, inner, fill) = if is_left {
            let outer = emitter.bin(Shl, low_word, bits)?;
            let high = emitter.bin(Shl, high_word, bits)?;
            let half = emitter.bin(Shr, low_word, one)?;
            let cross = emitter.bin(Shr, half, inv)?;
            (outer, emitter.bin(Or, high, cross)?, zero)
        } else {
            let outer = emitter.bin(if signed { Sar } else { Shr }, high_word, bits)?;
            let low = emitter.bin(Shr, low_word, bits)?;
            let half = emitter.bin(Shl, high_word, one)?;
            let cross = emitter.bin(Shl, half, inv)?;
            let fill = if signed {
                emitter.bin(Sar, high_word, max)?
            } else {
                zero
            };
            (outer, emitter.bin(Or, low, cross)?, fill)
        };
        let kept = emitter.bin(And, inner, same)?;
        let shifted = emitter.bin(And, outer, moved)?;
        let inner = emitter.bin(Or, kept, shifted)?;
        let kept = emitter.bin(And, outer, same)?;
        let pad = emitter.bin(And, fill, moved)?;
        let outer = emitter.bin(Or, kept, pad)?;
        let (result_low, result_high) = if is_left {
            (outer, inner)
        } else {
            (inner, outer)
        };
        emitter.pair_output(result.value, destination_pointer, result_low, result_high)?;
        builder.wide_definitions.push((
            result.value,
            destination_slot,
            result.definition_site,
            integer,
        ));
        return Ok(());
    }
    // sstate layout (64 bytes, 8 x u64) — keeps loop-live register pressure minimal for x86_64:
    // [0]=i, [8]=tmp_val, [16]=word_shift, [24]=bit_shift,
    // [32]=inv_shift, [40]=has_bit_shift, [48]=fill, [56]=aux (src_idx / lo_part)
    let (_, sstate) = emitter.alloc_scratch(64)?;
    let c6 = emitter.const_u64(6)?;
    let m63 = emitter.const_u64(63)?;
    let word_shift = emitter.bin(
        SelectedInstructionKind::WrappingShiftRightU64,
        shift_count,
        c6,
    )?;
    let bit_shift = emitter.bin(SelectedInstructionKind::BitwiseAndI64, shift_count, m63)?;
    let c64 = emitter.const_u64(64)?;
    let inv_shift = emitter.bin(SelectedInstructionKind::WrappingSubtractI64, c64, bit_shift)?;
    let zero = emitter.const_u64(0)?;
    let has_bit_shift = emitter.ne(bit_shift, zero)?;
    let fill = if is_left {
        emitter.const_u64(0)?
    } else {
        emitter.sign_ext_word(source_pointer, integer)?
    };
    emitter.store_u64(sstate, 0, zero)?;
    emitter.store_u64(sstate, 16, word_shift)?;
    emitter.store_u64(sstate, 24, bit_shift)?;
    emitter.store_u64(sstate, 32, inv_shift)?;
    emitter.store_u64(sstate, 40, has_bit_shift)?;
    emitter.store_u64(sstate, 48, fill)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub_emitter.load_u64(sstate, 0)?;
            let limit = sub_emitter.const_u64(u64::from(limb_count))?;
            let cond = sub_emitter.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            if is_left {
                let in_range = {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let limb_index = sub_emitter.load_u64(sstate, 0)?;
                    let ws = sub_emitter.load_u64(sstate, 16)?;
                    let zero = sub_emitter.const_u64(0)?;
                    sub_emitter.store_u64(sstate, 8, zero)?;
                    sub_emitter.ule(ws, limb_index)?
                };
                operation_control::when_nonzero(builder, row, in_range, |builder| {
                    let need_hi = {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let limb_index = sub_emitter.load_u64(sstate, 0)?;
                        let ws = sub_emitter.load_u64(sstate, 16)?;
                        let bs = sub_emitter.load_u64(sstate, 24)?;
                        let hbs = sub_emitter.load_u64(sstate, 40)?;
                        let source_index = sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            limb_index,
                            ws,
                        )?;
                        sub_emitter.store_u64(sstate, 56, source_index)?;
                        let lo_word = sub_emitter.load_limb(source_pointer, source_index)?;
                        let low_word = sub_emitter.bin(
                            SelectedInstructionKind::WrappingShiftLeftI64,
                            lo_word,
                            bs,
                        )?;
                        sub_emitter.store_u64(sstate, 8, low_word)?;
                        let zero = sub_emitter.const_u64(0)?;
                        let idx_nz = sub_emitter.ne(source_index, zero)?;
                        sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, hbs, idx_nz)?
                    };
                    operation_control::when_nonzero(builder, row, need_hi, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let source_index = sub_emitter.load_u64(sstate, 56)?;
                        let inv = sub_emitter.load_u64(sstate, 32)?;
                        let one = sub_emitter.const_u64(1)?;
                        let previous_limb_index = sub_emitter.bin(
                            SelectedInstructionKind::WrappingSubtractI64,
                            source_index,
                            one,
                        )?;
                        let previous_limb =
                            sub_emitter.load_limb(source_pointer, previous_limb_index)?;
                        let high_word = sub_emitter.bin(
                            SelectedInstructionKind::WrappingShiftRightU64,
                            previous_limb,
                            inv,
                        )?;
                        let low_word = sub_emitter.load_u64(sstate, 8)?;
                        let combined = sub_emitter.bin(
                            SelectedInstructionKind::BitwiseOrI64,
                            low_word,
                            high_word,
                        )?;
                        sub_emitter.store_u64(sstate, 8, combined)
                    })
                })?;
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(sstate, 0)?;
                let out = sub_emitter.load_u64(sstate, 8)?;
                sub_emitter.store_limb(destination_pointer, limb_index, out)?;
                let one = sub_emitter.const_u64(1)?;
                let ni =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(sstate, 0, ni)?;
                Ok(())
            } else {
                // Right shift:
                let lo_in = {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let limb_index = sub_emitter.load_u64(sstate, 0)?;
                    let ws = sub_emitter.load_u64(sstate, 16)?;
                    let fill_v = sub_emitter.load_u64(sstate, 48)?;
                    let source_index =
                        sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, ws)?;
                    sub_emitter.store_u64(sstate, 56, source_index)?;
                    sub_emitter.store_u64(sstate, 8, fill_v)?;
                    let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                    sub_emitter.ult(source_index, limit)?
                };
                operation_control::when_nonzero(builder, row, lo_in, |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let source_index = sub_emitter.load_u64(sstate, 56)?;
                    let limb_word = sub_emitter.load_limb(source_pointer, source_index)?;
                    sub_emitter.store_u64(sstate, 8, limb_word)
                })?;
                let hi_in = {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let lo_word = sub_emitter.load_u64(sstate, 8)?;
                    let bs = sub_emitter.load_u64(sstate, 24)?;
                    let lo_part = sub_emitter.bin(
                        SelectedInstructionKind::WrappingShiftRightU64,
                        lo_word,
                        bs,
                    )?;
                    let source_index = sub_emitter.load_u64(sstate, 56)?;
                    let one = sub_emitter.const_u64(1)?;
                    let next_index = sub_emitter.bin(
                        SelectedInstructionKind::WrappingAddI64,
                        source_index,
                        one,
                    )?;
                    // Temporarily store lo_part in [8] and next_idx in [56]? We need both:
                    // compute hi_word into [8] after saving lo_part into dst[i]!
                    let limb_index = sub_emitter.load_u64(sstate, 0)?;
                    sub_emitter.store_limb(destination_pointer, limb_index, lo_part)?;
                    sub_emitter.store_u64(sstate, 56, next_index)?;
                    let fill_v = sub_emitter.load_u64(sstate, 48)?;
                    sub_emitter.store_u64(sstate, 8, fill_v)?;
                    let limit = sub_emitter.const_u64(u64::from(limb_count))?;
                    sub_emitter.ult(next_index, limit)?
                };
                operation_control::when_nonzero(builder, row, hi_in, |builder| {
                    let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                    let next_index = sub_emitter.load_u64(sstate, 56)?;
                    let limb_word = sub_emitter.load_limb(source_pointer, next_index)?;
                    sub_emitter.store_u64(sstate, 8, limb_word)
                })?;
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let hi_word = sub_emitter.load_u64(sstate, 8)?;
                let inv = sub_emitter.load_u64(sstate, 32)?;
                let hbs = sub_emitter.load_u64(sstate, 40)?;
                let hi_shifted =
                    sub_emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, hi_word, inv)?;
                let zero = sub_emitter.const_u64(0)?;
                let hmask =
                    sub_emitter.bin(SelectedInstructionKind::WrappingSubtractI64, zero, hbs)?;
                let hi_part =
                    sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, hi_shifted, hmask)?;
                let limb_index = sub_emitter.load_u64(sstate, 0)?;
                let lo_part = sub_emitter.load_limb(destination_pointer, limb_index)?;
                let out =
                    sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, lo_part, hi_part)?;
                sub_emitter.store_limb(destination_pointer, limb_index, out)?;
                let one = sub_emitter.const_u64(1)?;
                let ni =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(sstate, 0, ni)?;
                Ok(())
            }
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

/// Compare two integers (where at least one is wide `> 64` bits) across ANY
/// width pair and sign pair (`i200 < u257`, `u129 == u129`, `i64 < u128`, etc.).
pub(crate) fn emit_compare(
    row: &EmissionRow<'_>,
    comparison: LegalizedScalarComparison,
    left: ValueId,
    right: ValueId,
    result: LegalizedValueDefinition,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let left_wide = builder.resolve_wide(left);
    let right_wide = builder.resolve_wide(right);

    let mut emitter = WideEmitter::new(builder, row, vec![left, right, result.value]);

    // Extract (ptr, limbs, signed, ext_word, sign_bit) for each operand.
    let (a_ptr, a_limbs, a_ext, a_neg) = if let Some((slot, int)) = left_wide {
        let limbs_pointer = emitter.slot_addr(slot)?;
        let ext = emitter.sign_ext_word(limbs_pointer, int)?;
        let neg = emitter.sign_bit(limbs_pointer, int)?;
        (limbs_pointer, limbs(int), ext, neg)
    } else {
        let (_, reg, _, scalar) = emitter
            .builder
            .resolve(left)
            .ok_or_else(SelectedInstructionError::custody)?;
        let signed = matches!(scalar, ClosedScalarType::Integer(integer_type) if integer_type.sign() == IntegerSign::Signed);
        let (_, limbs_pointer) = emitter.alloc_scratch(8)?;
        emitter.store_u64(limbs_pointer, 0, reg)?;
        let (ext, neg) = if signed {
            let c63 = emitter.const_u64(63)?;
            (
                emitter.bin(SelectedInstructionKind::WrappingShiftRightI64, reg, c63)?,
                emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, reg, c63)?,
            )
        } else {
            (emitter.const_u64(0)?, emitter.const_u64(0)?)
        };
        (limbs_pointer, 1, ext, neg)
    };

    let (b_ptr, b_limbs, b_ext, b_neg) = if let Some((slot, int)) = right_wide {
        let limbs_pointer = emitter.slot_addr(slot)?;
        let ext = emitter.sign_ext_word(limbs_pointer, int)?;
        let neg = emitter.sign_bit(limbs_pointer, int)?;
        (limbs_pointer, limbs(int), ext, neg)
    } else {
        let (_, reg, _, scalar) = emitter
            .builder
            .resolve(right)
            .ok_or_else(SelectedInstructionError::custody)?;
        let signed = matches!(scalar, ClosedScalarType::Integer(integer_type) if integer_type.sign() == IntegerSign::Signed);
        let (_, limbs_pointer) = emitter.alloc_scratch(8)?;
        emitter.store_u64(limbs_pointer, 0, reg)?;
        let (ext, neg) = if signed {
            let c63 = emitter.const_u64(63)?;
            (
                emitter.bin(SelectedInstructionKind::WrappingShiftRightI64, reg, c63)?,
                emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, reg, c63)?,
            )
        } else {
            (emitter.const_u64(0)?, emitter.const_u64(0)?)
        };
        (limbs_pointer, 1, ext, neg)
    };

    let max_limbs = a_limbs.max(b_limbs);

    // cstate: [0]=idx (max_limbs down to 0), [8]=ord (0=eq, 1=lt, 2=gt), [16]=av_tmp, [24]=bv_tmp
    let (_, cstate) = emitter.alloc_scratch(32)?;
    let ml_reg = emitter.const_u64(u64::from(max_limbs))?;
    emitter.store_u64(cstate, 0, ml_reg)?;

    // Check sign mismatch first: when the signs differ we already know the
    // ordering and `init_ord != 0` skips the MSB-to-LSB limb loop entirely.
    // If a_neg == 1 && b_neg == 0 -> ord = 1 (lt)
    // If a_neg == 0 && b_neg == 1 -> ord = 2 (gt)
    // Else -> ord = 0 (eq, enter loop)
    let zero = emitter.const_u64(0)?;
    let a_pos = emitter.eq(a_neg, zero)?;
    let b_pos = emitter.eq(b_neg, zero)?;
    let a_lt_b_sign = emitter.bin(SelectedInstructionKind::BitwiseAndI64, a_neg, b_pos)?;
    let a_gt_b_sign = emitter.bin(SelectedInstructionKind::BitwiseAndI64, a_pos, b_neg)?;
    let two = emitter.const_u64(2)?;
    let gt2 = emitter.bin(
        SelectedInstructionKind::WrappingMultiplyI64,
        a_gt_b_sign,
        two,
    )?;
    let init_ord = emitter.bin(SelectedInstructionKind::BitwiseOrI64, a_lt_b_sign, gt2)?;
    emitter.store_u64(cstate, 8, init_ord)?;

    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let loop_index = sub_emitter.load_u64(cstate, 0)?;
            let ord = sub_emitter.load_u64(cstate, 8)?;
            let zero = sub_emitter.const_u64(0)?;
            let j_nz = sub_emitter.ne(loop_index, zero)?;
            let ord_eq = sub_emitter.eq(ord, zero)?;
            let cond = sub_emitter.bin(SelectedInstructionKind::BitwiseAndI64, j_nz, ord_eq)?;
            Ok(cond)
        },
        |builder| {
            let (limb_index, a_in, b_in) = {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let loop_index = sub_emitter.load_u64(cstate, 0)?;
                let one = sub_emitter.const_u64(1)?;
                let limb_index = sub_emitter.bin(
                    SelectedInstructionKind::WrappingSubtractI64,
                    loop_index,
                    one,
                )?;
                sub_emitter.store_u64(cstate, 0, limb_index)?;
                sub_emitter.store_u64(cstate, 16, a_ext)?;
                sub_emitter.store_u64(cstate, 24, b_ext)?;
                let al = sub_emitter.const_u64(u64::from(a_limbs))?;
                let bl = sub_emitter.const_u64(u64::from(b_limbs))?;
                let a_in = sub_emitter.ult(limb_index, al)?;
                let b_in = sub_emitter.ult(limb_index, bl)?;
                (limb_index, a_in, b_in)
            };
            operation_control::when_nonzero(builder, row, a_in, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_value = sub_emitter.load_limb(a_ptr, limb_index)?;
                sub_emitter.store_u64(cstate, 16, limb_value)?;
                Ok(())
            })?;
            operation_control::when_nonzero(builder, row, b_in, |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_value = sub_emitter.load_limb(b_ptr, limb_index)?;
                sub_emitter.store_u64(cstate, 24, limb_value)?;
                Ok(())
            })?;
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let av = sub_emitter.load_u64(cstate, 16)?;
            let bv = sub_emitter.load_u64(cstate, 24)?;
            let lt = sub_emitter.ult(av, bv)?;
            let gt = sub_emitter.ult(bv, av)?;
            let two = sub_emitter.const_u64(2)?;
            let gt2 = sub_emitter.bin(SelectedInstructionKind::WrappingMultiplyI64, gt, two)?;
            let st = sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, lt, gt2)?;
            sub_emitter.store_u64(cstate, 8, st)?;
            Ok(())
        },
    )?;

    let ord = emitter.load_u64(cstate, 8)?;
    let bool_val = match comparison {
        LegalizedScalarComparison::Equal => {
            let zero = emitter.const_u64(0)?;
            emitter.eq(ord, zero)?
        }
        LegalizedScalarComparison::LessThan => {
            let one = emitter.const_u64(1)?;
            emitter.eq(ord, one)?
        }
        LegalizedScalarComparison::LessOrEqual => {
            let two = emitter.const_u64(2)?;
            emitter.ne(ord, two)?
        }
    };
    let out = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_copy_i64(
        bool_val,
        out,
        super::operation_provenance(row, [result.value]),
    )?;
    Ok(out)
}

pub(crate) fn emit_convert_with_policy(
    row: &EmissionRow<'_>,
    operand: ValueId,
    policy: WidePolicy,
    result: LegalizedValueDefinition,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let destination_int = match result.scalar_type {
        ClosedScalarType::Integer(integer_type) => integer_type,
        ClosedScalarType::UnsizedBoolean
        | ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::IeeeFloat(_)
        | ClosedScalarType::Callable(_) => return Err(SelectedInstructionError::custody()),
    };
    let source_wide = builder.resolve_wide(operand);
    let destination_wide = is_wide_integer(result.scalar_type);

    match (source_wide, destination_wide) {
        // Case 1: Narrow (<= 64) -> Wide (> 64)
        (None, Some(destination_int)) => {
            let (_, src_reg, _, src_scalar) = builder
                .resolve(operand)
                .ok_or_else(SelectedInstructionError::custody)?;
            let source_signed = matches!(
                src_scalar,
                ClosedScalarType::Integer(integer_type) if integer_type.sign() == IntegerSign::Signed
            );
            let destination_signed = destination_int.sign() == IntegerSign::Signed;
            let destination_slot = ensure_wide_slot(builder, result.value, destination_int);
            let limb_count = limbs(destination_int);

            let mut emitter = WideEmitter::new(builder, row, vec![operand, result.value]);
            let destination_pointer = emitter.slot_addr(destination_slot)?;
            let ext = if source_signed {
                let c63 = emitter.const_u64(63)?;
                emitter.bin(SelectedInstructionKind::WrappingShiftRightI64, src_reg, c63)?
            } else {
                emitter.const_u64(0)?
            };
            emitter.store_u64(destination_pointer, 0, src_reg)?;
            emitter.fill_limbs(destination_pointer, 1, limb_count, ext)?;
            if destination_int.bits() == 128
                && !(source_signed
                    && !destination_signed
                    && matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating))
            {
                let extension = if source_signed {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                emitter.remember_pair(result.value, [src_reg, ext], Some(extension));
            }

            if source_signed
                && !destination_signed
                && matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating)
            {
                let zero = emitter.const_u64(0)?;
                let is_neg = emitter.slt(src_reg, zero)?;
                if policy == WidePolicy::Trapping {
                    emitter.trap_if_nonzero(is_neg)?;
                } else {
                    let prov = emitter.provenance.clone();
                    let next_slot = &mut emitter.next_scratch_slot;
                    operation_control::when_nonzero(emitter.builder, row, is_neg, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        sub_emitter.next_scratch_slot = *next_slot;
                        sub_emitter.write_min(destination_pointer, destination_int)?;
                        *next_slot = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                }
            }
            emitter.canonicalize_top_limb(destination_pointer, destination_int)?;
            builder.wide_definitions.push((
                result.value,
                destination_slot,
                result.definition_site,
                destination_int,
            ));
            Ok(())
        }
        // Case 2: Wide (> 64) -> Narrow (<= 64)
        (Some((src_slot, src_int)), None) => {
            let source_limbs = limbs(src_int);
            let source_signed = src_int.sign() == IntegerSign::Signed;
            let destination_bits = destination_int.bits();
            let destination_signed = destination_int.sign() == IntegerSign::Signed;

            let mut emitter = WideEmitter::new(builder, row, vec![operand, result.value]);
            let source_pointer = emitter.slot_addr(src_slot)?;
            let low = emitter.load_u64(source_pointer, 0)?;

            let raw = if matches!(policy, WidePolicy::Exact | WidePolicy::Wrapping) {
                low
            } else {
                // Check range: does source fit in [dst_min, dst_max]?
                // Expected upper limbs: 0 if result is non-negative, !0u64 if signed negative.
                let (_, res_slot) = emitter.alloc_scratch(8)?;
                emitter.store_u64(res_slot, 0, low)?;
                let source_sign_bit = if source_signed {
                    emitter.sign_bit(source_pointer, src_int)?
                } else {
                    emitter.const_u64(0)?
                };
                // Determine expected fill word for upper limbs [1..src_limbs] and top bits of limb 0.
                let (too_low, too_high) = if !destination_signed {
                    // Unsigned target [0 .. 2^dst_bits - 1]:
                    // too_low iff src_neg != 0.
                    // too_high iff !src_neg && (any upper limb != 0 || (dst_bits < 64 && (low >> dst_bits) != 0)).
                    let hi_nz =
                        any_upper_limb_ne(&mut emitter, source_pointer, 1, source_limbs, 0)?;
                    let lo_hi = if destination_bits < 64 {
                        let sh = emitter.const_u64(u64::from(destination_bits))?;
                        let shifted =
                            emitter.bin(SelectedInstructionKind::WrappingShiftRightU64, low, sh)?;
                        let zero = emitter.const_u64(0)?;
                        emitter.ne(shifted, zero)?
                    } else {
                        emitter.const_u64(0)?
                    };
                    let any_hi =
                        emitter.bin(SelectedInstructionKind::BitwiseOrI64, hi_nz, lo_hi)?;
                    let zero = emitter.const_u64(0)?;
                    let source_is_nonnegative = emitter.eq(source_sign_bit, zero)?;
                    let too_high = emitter.bin(
                        SelectedInstructionKind::BitwiseAndI64,
                        source_is_nonnegative,
                        any_hi,
                    )?;
                    (source_sign_bit, too_high)
                } else {
                    // Signed target [-2^(dst_bits-1) .. 2^(dst_bits-1) - 1]:
                    // Fits iff:
                    // - if src_neg == 0: upper limbs == 0 AND low <= max_pos (2^(dst_bits-1) - 1)
                    // - if src_neg == 1: upper limbs == !0 AND low >= min_neg (sign-extended -2^(dst_bits-1))
                    let max_pos = if destination_bits == 64 {
                        i64::MAX as u64
                    } else {
                        (1u64 << (destination_bits - 1)) - 1
                    };
                    let min_neg = if destination_bits == 64 {
                        i64::MIN as u64
                    } else {
                        !((1u64 << (destination_bits - 1)) - 1)
                    };
                    let zero = emitter.const_u64(0)?;
                    let source_is_nonnegative = emitter.eq(source_sign_bit, zero)?;

                    let hi_ne_0 =
                        any_upper_limb_ne(&mut emitter, source_pointer, 1, source_limbs, 0)?;
                    let max_register = emitter.const_u64(max_pos)?;
                    let lo_gt_max = emitter.ult(max_register, low)?;
                    let positive_overflow =
                        emitter.bin(SelectedInstructionKind::BitwiseOrI64, hi_ne_0, lo_gt_max)?;
                    let too_high = emitter.bin(
                        SelectedInstructionKind::BitwiseAndI64,
                        source_is_nonnegative,
                        positive_overflow,
                    )?;

                    let too_low = if source_signed {
                        let hi_ne_ones = any_upper_limb_ne(
                            &mut emitter,
                            source_pointer,
                            1,
                            source_limbs,
                            u64::MAX,
                        )?;
                        let min_register = emitter.const_u64(min_neg)?;
                        let lo_lt_min = emitter.ult(low, min_register)?;
                        let negative_overflow = emitter.bin(
                            SelectedInstructionKind::BitwiseOrI64,
                            hi_ne_ones,
                            lo_lt_min,
                        )?;
                        emitter.bin(
                            SelectedInstructionKind::BitwiseAndI64,
                            source_sign_bit,
                            negative_overflow,
                        )?
                    } else {
                        emitter.const_u64(0)?
                    };
                    (too_low, too_high)
                };

                if policy == WidePolicy::Trapping {
                    let bad =
                        emitter.bin(SelectedInstructionKind::BitwiseOrI64, too_low, too_high)?;
                    emitter.trap_if_nonzero(bad)?;
                } else {
                    let (minimum_value, maximum_value) = if !destination_signed {
                        (
                            0u64,
                            if destination_bits == 64 {
                                u64::MAX
                            } else {
                                (1u64 << destination_bits) - 1
                            },
                        )
                    } else if destination_bits == 64 {
                        (i64::MIN as u64, i64::MAX as u64)
                    } else {
                        (
                            !((1u64 << (destination_bits - 1)) - 1),
                            (1u64 << (destination_bits - 1)) - 1,
                        )
                    };
                    let prov = emitter.provenance.clone();
                    operation_control::when_nonzero(emitter.builder, row, too_low, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let mv = sub_emitter.const_u64(minimum_value)?;
                        sub_emitter.store_u64(res_slot, 0, mv)?;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(emitter.builder, row, too_high, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        let mv = sub_emitter.const_u64(maximum_value)?;
                        sub_emitter.store_u64(res_slot, 0, mv)?;
                        Ok(())
                    })?;
                }
                emitter.load_u64(res_slot, 0)?
            };

            // Normalize narrow result to its canonical 64-bit carrier (mask or sign-extend for < 64 bits).
            let normalized = if destination_bits < 64 {
                if !destination_signed {
                    let mask = emitter.const_u64((1u64 << destination_bits) - 1)?;
                    emitter.bin(SelectedInstructionKind::BitwiseAndI64, raw, mask)?
                } else {
                    let sh = emitter.const_u64(u64::from(64 - destination_bits))?;
                    let shl =
                        emitter.bin(SelectedInstructionKind::WrappingShiftLeftI64, raw, sh)?;
                    emitter.bin(SelectedInstructionKind::WrappingShiftRightI64, shl, sh)?
                }
            } else {
                raw
            };
            let out = builder.register(result.value, result.definition_site, result.scalar_type)?;
            builder.emit_copy_i64(
                normalized,
                out,
                super::operation_provenance(row, [result.value]),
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
        (Some((src_slot, src_int)), Some(destination_int)) => {
            let source_limbs = limbs(src_int);
            let destination_limbs = limbs(destination_int);
            let destination_slot = ensure_wide_slot(builder, result.value, destination_int);

            let mut emitter = WideEmitter::new(builder, row, vec![operand, result.value]);
            let source_pointer = emitter.slot_addr(src_slot)?;
            let destination_pointer = emitter.slot_addr(destination_slot)?;

            let copy_n = source_limbs.min(destination_limbs);
            emitter.copy_limbs(source_pointer, destination_pointer, copy_n)?;
            if destination_limbs > source_limbs {
                let ext = emitter.sign_ext_word(source_pointer, src_int)?;
                emitter.fill_limbs(destination_pointer, source_limbs, destination_limbs, ext)?;
            }

            if matches!(policy, WidePolicy::Trapping | WidePolicy::Saturating) {
                // Check if source fits in dst_int by checking:
                // 1) negative src into unsigned dst -> too_low
                // 2) any bits at or above dst_int's value width differ from expected sign-ext
                let source_signed = src_int.sign() == IntegerSign::Signed;
                let destination_signed = destination_int.sign() == IntegerSign::Signed;
                let source_sign_bit = if source_signed {
                    emitter.sign_bit(source_pointer, src_int)?
                } else {
                    emitter.const_u64(0)?
                };
                let zero = emitter.const_u64(0)?;
                let source_is_nonnegative = emitter.eq(source_sign_bit, zero)?;

                // Canonicalize dst_ptr temporarily to check round-trip equivalence against src_ptr!
                // Wait: a canonical N-bit integer `src` fits in `dst_int` IFF:
                // - if `!dst_signed`: `src_neg == 0` AND all bits of `src` at position >= `dst_bits` are 0!
                // - if `dst_signed`: all bits of `src` at position >= `dst_bits - 1` equal `src_neg`!
                let destination_bits = destination_int.bits();
                let (too_low, too_high) = if !destination_signed {
                    let hi_nz = wide_has_bits_at_or_above(
                        &mut emitter,
                        source_pointer,
                        source_limbs,
                        destination_bits,
                        0,
                    )?;
                    let too_high = emitter.bin(
                        SelectedInstructionKind::BitwiseAndI64,
                        source_is_nonnegative,
                        hi_nz,
                    )?;
                    (source_sign_bit, too_high)
                } else {
                    let pos_bad = wide_has_bits_at_or_above(
                        &mut emitter,
                        source_pointer,
                        source_limbs,
                        destination_bits - 1,
                        0,
                    )?;
                    let too_high = emitter.bin(
                        SelectedInstructionKind::BitwiseAndI64,
                        source_is_nonnegative,
                        pos_bad,
                    )?;
                    let too_low = if source_signed {
                        let neg_bad = wide_has_bits_at_or_above(
                            &mut emitter,
                            source_pointer,
                            source_limbs,
                            destination_bits - 1,
                            u64::MAX,
                        )?;
                        emitter.bin(
                            SelectedInstructionKind::BitwiseAndI64,
                            source_sign_bit,
                            neg_bad,
                        )?
                    } else {
                        emitter.const_u64(0)?
                    };
                    (too_low, too_high)
                };

                if policy == WidePolicy::Trapping {
                    let bad =
                        emitter.bin(SelectedInstructionKind::BitwiseOrI64, too_low, too_high)?;
                    emitter.trap_if_nonzero(bad)?;
                } else {
                    let prov = emitter.provenance.clone();
                    let next_slot = &mut emitter.next_scratch_slot;
                    operation_control::when_nonzero(emitter.builder, row, too_low, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        sub_emitter.next_scratch_slot = *next_slot;
                        sub_emitter.write_min(destination_pointer, destination_int)?;
                        *next_slot = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                    operation_control::when_nonzero(emitter.builder, row, too_high, |builder| {
                        let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                        sub_emitter.next_scratch_slot = *next_slot;
                        sub_emitter.write_max(destination_pointer, destination_int)?;
                        *next_slot = sub_emitter.next_scratch_slot;
                        Ok(())
                    })?;
                }
            }

            emitter.canonicalize_top_limb(destination_pointer, destination_int)?;
            builder.wide_definitions.push((
                result.value,
                destination_slot,
                result.definition_site,
                destination_int,
            ));
            Ok(())
        }
        (None, None) => Err(SelectedInstructionError::custody()),
    }
}

/// Returns 1 if any limb in `[start..end)` of `limbs_pointer` differs from `expected`.
fn any_upper_limb_ne(
    emitter: &mut WideEmitter<'_, '_>,
    limbs_pointer: VirtualRegisterId,
    start: u32,
    end: u32,
    expected: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if start >= end {
        return emitter.const_u64(0);
    }
    let (_, st) = emitter.alloc_scratch(16)?; // [0]=idx, [8]=found
    let s_reg = emitter.const_u64(u64::from(start))?;
    let zero = emitter.const_u64(0)?;
    emitter.store_u64(st, 0, s_reg)?;
    emitter.store_u64(st, 8, zero)?;
    let row = emitter.row;
    let prov = emitter.provenance.clone();
    operation_control::while_nonzero(
        emitter.builder,
        row,
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub_emitter.load_u64(st, 0)?;
            let limit = sub_emitter.const_u64(u64::from(end))?;
            let cond = sub_emitter.ult(limb_index, limit)?;
            Ok(cond)
        },
        |builder| {
            let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
            let limb_index = sub_emitter.load_u64(st, 0)?;
            let limb_value = sub_emitter.load_limb(limbs_pointer, limb_index)?;
            let exp = sub_emitter.const_u64(expected)?;
            let ne = sub_emitter.ne(limb_value, exp)?;
            let current_flag = sub_emitter.load_u64(st, 8)?;
            let next_flag =
                sub_emitter.bin(SelectedInstructionKind::BitwiseOrI64, current_flag, ne)?;
            sub_emitter.store_u64(st, 8, next_flag)?;
            let one = sub_emitter.const_u64(1)?;
            let ni = sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
            sub_emitter.store_u64(st, 0, ni)?;
            Ok(())
        },
    )?;
    emitter.load_u64(st, 8)
}

/// Returns 1 if any bit at position `>= bit_pos` in `limbs_pointer[0..src_limbs]` differs from `expected_fill` (`0` or `u64::MAX`).
fn wide_has_bits_at_or_above(
    emitter: &mut WideEmitter<'_, '_>,
    limbs_pointer: VirtualRegisterId,
    source_limbs: u32,
    bit_pos: u16,
    expected_fill: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let start_limb = u32::from(bit_pos / 64);
    let bit_in_limb = bit_pos % 64;
    if start_limb >= source_limbs {
        return emitter.const_u64(0);
    }
    if bit_in_limb == 0 {
        return any_upper_limb_ne(
            emitter,
            limbs_pointer,
            start_limb,
            source_limbs,
            expected_fill,
        );
    }
    let limb_word = emitter.load_u64(limbs_pointer, start_limb * 8)?;
    let sh = emitter.const_u64(u64::from(bit_in_limb))?;
    let high_bits = emitter.bin(
        SelectedInstructionKind::WrappingShiftRightU64,
        limb_word,
        sh,
    )?;
    let exp = emitter.const_u64(expected_fill >> bit_in_limb)?;
    let partial = emitter.ne(high_bits, exp)?;
    let full_start = start_limb + 1;
    if full_start >= source_limbs {
        return Ok(partial);
    }
    let upper = any_upper_limb_ne(
        emitter,
        limbs_pointer,
        full_start,
        source_limbs,
        expected_fill,
    )?;
    emitter.bin(SelectedInstructionKind::BitwiseOrI64, partial, upper)
}

#[cfg(test)]
mod tests {
    #[test]
    fn three_fold_barrett_matches_exact_mod_across_wide_divisors() {
        fn fold(value: u64, shift: u32, divisor: u64) -> u64 {
            let radix = 1u64 << shift;
            let low = value & (radix - 1);
            let high = value >> shift;
            high.wrapping_mul(radix % divisor).wrapping_add(low)
        }
        fn mod_3fold(input: u64, divisor: u64) -> u64 {
            if divisor.is_power_of_two() {
                return input & (divisor - 1);
            }
            let folded = fold(input, 32, divisor);
            let folded = fold(folded, 24, divisor);
            let folded = fold(folded, 16, divisor);
            let recip = (1u64 << 35) / divisor;
            let quotient = folded.checked_mul(recip).expect("no overflow") >> 35;
            let remainder = folded - quotient * divisor;
            if remainder >= divisor {
                remainder - divisor
            } else {
                remainder
            }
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
        for divisor in 65u64..=4096 {
            for &sample_value in &samples {
                assert_eq!(
                    mod_3fold(sample_value, divisor),
                    sample_value % divisor,
                    "mismatch for x={sample_value} d={divisor}"
                );
            }
        }
    }
}
