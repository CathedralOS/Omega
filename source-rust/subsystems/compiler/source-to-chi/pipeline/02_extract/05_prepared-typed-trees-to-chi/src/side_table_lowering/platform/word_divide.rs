// Lower x86-64 double-width unsigned (`div`) and signed (`idiv`) division.
// Both forms read the implicit `rdx:rax` / `edx:eax` dividend and explicit
// divisor before writing quotient (`rax`/`eax`), remainder (`rdx`/`edx`), and
// clobbering all arithmetic status flags. Divide-by-zero and quotient overflow
// lower to explicit guarded `CrashCause::Trap` arms.
use super::*;
use semantic_vocabulary::ScalarBitOperation;

fn bind_local(
    lowerer: &mut BodyLowerer<'_, '_>,
    out: &mut Vec<Statement>,
    value: Expression,
    ty: ValueType,
    name: &'static str,
    source: SourceOrigin,
) -> Expression {
    let slot = lowerer.scope.push_local(ty, None, name);
    out.push(Statement::Bind { slot, value });
    slot_expr(slot, ty, source)
}

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    signed: bool,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    flags: &ObservedFlags<'_>,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "divide requires a single 32-bit or 64-bit x86-64 register operand",
        )
    };
    let &[divisor_handle] = operands else {
        return Err(invalid());
    };
    let divisor_view = view_of(lowerer, divisor_handle)
        .filter(|view| view.target() == AsmTargetApplicability::X86_64)
        .ok_or_else(invalid)?;
    let bits = divisor_view.bits();
    if bits != 32 && bits != 64 {
        return Err(invalid());
    }
    if flags.snapshot.is_some() {
        return Err(reject(
            lowerer.machine_id,
            source,
            "cannot snapshot undefined divide status",
        ));
    }

    let high_view = word_product::implicit_data(divisor_view);
    let low_view = word_product::accumulator(divisor_view);
    let carrier = word_type(bits);
    let bool_type = ValueType::plain(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));

    // Snapshot all three register inputs before any traps or writes so
    // divisor aliasing (`div rax;` / `div rdx;`) observes original values.
    let raw_high = bind_local(
        lowerer,
        out,
        registers.read(high_view, source),
        carrier,
        "asm#div_high",
        source,
    );
    let raw_low = bind_local(
        lowerer,
        out,
        registers.read(low_view, source),
        carrier,
        "asm#div_low",
        source,
    );
    let raw_divisor = bind_local(
        lowerer,
        out,
        registers.read(divisor_view, source),
        carrier,
        "asm#div_divisor",
        source,
    );

    let zero_carrier = unsigned_literal(bits, 0, source);
    let divisor_zero = strict_bin(
        Strict::Equal,
        None,
        raw_divisor.clone(),
        zero_carrier.clone(),
        bool_type,
        source,
    );
    out.push(Statement::Arm {
        guard: crate::body::ArmGuard::When(divisor_zero),
        target: crate::body::Target::Crash(semantic_vocabulary::CrashCause::Trap),
        source,
    });

    let (quotient_word, remainder_word) = if !signed {
        let overflow = strict_bin(
            Strict::GreaterOrEqual,
            None,
            raw_high.clone(),
            raw_divisor.clone(),
            bool_type,
            source,
        );
        out.push(Statement::Arm {
            guard: crate::body::ArmGuard::When(overflow),
            target: crate::body::Target::Crash(semantic_vocabulary::CrashCause::Trap),
            source,
        });
        lower_unsigned_double_width(lowerer, bits, raw_high, raw_low, raw_divisor, source, out)
    } else {
        let top_shift = unsigned_literal(bits, u64::from(bits - 1), source);
        let wrap_sub = |left, right| {
            strict_bin(
                Strict::Subtract,
                Some(Policy::Wrapping),
                left,
                right,
                carrier,
                source,
            )
        };
        let bit_xor =
            |left, right| strict_bin(Strict::BitwiseXor, None, left, right, carrier, source);
        let bit_and =
            |left, right| strict_bin(Strict::BitwiseAnd, None, left, right, carrier, source);
        let bit_or =
            |left, right| strict_bin(Strict::BitwiseOr, None, left, right, carrier, source);
        let shift_right = |left, count| {
            strict_bin(
                Strict::ShiftRight,
                Some(Policy::Wrapping),
                left,
                count,
                carrier,
                source,
            )
        };

        let neg_dividend_bit = bind_local(
            lowerer,
            out,
            shift_right(raw_high.clone(), top_shift.clone()),
            carrier,
            "asm#idiv_neg_dividend_bit",
            source,
        );
        let neg_dividend_mask = bind_local(
            lowerer,
            out,
            wrap_sub(zero_carrier.clone(), neg_dividend_bit.clone()),
            carrier,
            "asm#idiv_neg_dividend_mask",
            source,
        );
        let neg_divisor_bit = bind_local(
            lowerer,
            out,
            shift_right(raw_divisor.clone(), top_shift.clone()),
            carrier,
            "asm#idiv_neg_divisor_bit",
            source,
        );
        let neg_divisor_mask = bind_local(
            lowerer,
            out,
            wrap_sub(zero_carrier.clone(), neg_divisor_bit.clone()),
            carrier,
            "asm#idiv_neg_divisor_mask",
            source,
        );

        let low_negated = wrap_sub(zero_carrier.clone(), raw_low.clone());
        let low_nonzero = shift_right(bit_or(raw_low.clone(), low_negated), top_shift);
        let high_borrow = bit_and(low_nonzero, neg_dividend_bit.clone());
        let abs_low = bind_local(
            lowerer,
            out,
            wrap_sub(
                bit_xor(raw_low, neg_dividend_mask.clone()),
                neg_dividend_mask.clone(),
            ),
            carrier,
            "asm#idiv_abs_low",
            source,
        );
        let abs_high = bind_local(
            lowerer,
            out,
            wrap_sub(
                wrap_sub(
                    bit_xor(raw_high, neg_dividend_mask.clone()),
                    neg_dividend_mask.clone(),
                ),
                high_borrow,
            ),
            carrier,
            "asm#idiv_abs_high",
            source,
        );
        let abs_divisor = bind_local(
            lowerer,
            out,
            wrap_sub(
                bit_xor(raw_divisor, neg_divisor_mask.clone()),
                neg_divisor_mask.clone(),
            ),
            carrier,
            "asm#idiv_abs_divisor",
            source,
        );

        // Magnitude quotient >= 2^bits always overflows signed quotient.
        let wide_overflow = strict_bin(
            Strict::GreaterOrEqual,
            None,
            abs_high.clone(),
            abs_divisor.clone(),
            bool_type,
            source,
        );
        out.push(Statement::Arm {
            guard: crate::body::ArmGuard::When(wide_overflow),
            target: crate::body::Target::Crash(semantic_vocabulary::CrashCause::Trap),
            source,
        });

        let (quotient_mag, remainder_mag) =
            lower_unsigned_double_width(lowerer, bits, abs_high, abs_low, abs_divisor, source, out);

        // Signed quotient fits in `[-2^(bits-1), 2^(bits-1) - 1]` iff
        // `quotient_mag <= (2^(bits-1) - 1) + quotient_negative_bit`.
        let quotient_neg_bit = bind_local(
            lowerer,
            out,
            bit_xor(neg_dividend_bit, neg_divisor_bit),
            carrier,
            "asm#idiv_quotient_neg_bit",
            source,
        );
        let max_positive = unsigned_literal(bits, (1u64 << (bits - 1)) - 1, source);
        let max_magnitude = strict_bin(
            Strict::Add,
            Some(Policy::Wrapping),
            max_positive,
            quotient_neg_bit.clone(),
            carrier,
            source,
        );
        let signed_overflow = strict_bin(
            Strict::Greater,
            None,
            quotient_mag.clone(),
            max_magnitude,
            bool_type,
            source,
        );
        out.push(Statement::Arm {
            guard: crate::body::ArmGuard::When(signed_overflow),
            target: crate::body::Target::Crash(semantic_vocabulary::CrashCause::Trap),
            source,
        });

        let quotient_neg_mask = bind_local(
            lowerer,
            out,
            wrap_sub(zero_carrier, quotient_neg_bit),
            carrier,
            "asm#idiv_quotient_neg_mask",
            source,
        );
        let signed_quotient = wrap_sub(
            bit_xor(quotient_mag, quotient_neg_mask.clone()),
            quotient_neg_mask,
        );
        let signed_remainder = wrap_sub(
            bit_xor(remainder_mag, neg_dividend_mask.clone()),
            neg_dividend_mask,
        );
        (signed_quotient, signed_remainder)
    };

    let final_quotient = bind_local(
        lowerer,
        out,
        quotient_word,
        carrier,
        "asm#div_quotient",
        source,
    );
    let final_remainder = bind_local(
        lowerer,
        out,
        remainder_word,
        carrier,
        "asm#div_remainder",
        source,
    );
    word_flags::clobber_status(flags, out);
    out.push(registers.write(low_view, final_quotient, source));
    out.push(registers.write(high_view, final_remainder, source));
    Ok(())
}

/// Compute exact unsigned `(high * 2^bits + low) / divisor` and remainder
/// assuming `divisor > 0` and `high < divisor` (already enforced by `Trap`
/// guards above). Clamps internal helper divisors to at least 1 with
/// saturating arithmetic so proof discharge never fails on symbolic magnitudes.
fn lower_unsigned_double_width(
    lowerer: &mut BodyLowerer<'_, '_>,
    bits: u16,
    high: Expression,
    low: Expression,
    divisor: Expression,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> (Expression, Expression) {
    let full = word_type(64);
    let carrier = word_type(bits);
    let mut bind64 = |value: Expression, name: &'static str| {
        let slot = lowerer.scope.push_local(full, None, name);
        out.push(Statement::Bind { slot, value });
        slot_expr(slot, full, source)
    };
    let sat_at_least_one = |value: Expression| {
        let pred = strict_bin(
            Strict::Subtract,
            Some(Policy::Saturating),
            value,
            u64_literal(1, source),
            full,
            source,
        );
        strict_bin(
            Strict::Add,
            Some(Policy::Saturating),
            pred,
            u64_literal(1, source),
            full,
            source,
        )
    };

    if bits == 32 {
        let high64 = cast_word(high, full, source);
        let low64 = cast_word(low, full, source);
        let divisor64 = bind64(
            sat_at_least_one(cast_word(divisor, full, source)),
            "asm#div32_safe_d",
        );
        let dividend = bind64(
            strict_bin(
                Strict::BitwiseOr,
                None,
                strict_bin(
                    Strict::ShiftLeft,
                    Some(Policy::Wrapping),
                    high64,
                    u64_literal(32, source),
                    full,
                    source,
                ),
                low64,
                full,
                source,
            ),
            "asm#div32_dividend",
        );
        let quotient64 = bind64(
            strict_bin(
                Strict::Divide,
                None,
                dividend.clone(),
                divisor64.clone(),
                full,
                source,
            ),
            "asm#div32_quotient",
        );
        let remainder64 = bind64(
            strict_bin(
                Strict::Subtract,
                Some(Policy::Wrapping),
                dividend,
                strict_bin(
                    Strict::Multiply,
                    Some(Policy::Wrapping),
                    quotient64.clone(),
                    divisor64,
                    full,
                    source,
                ),
                full,
                source,
            ),
            "asm#div32_remainder",
        );
        let mask32 = u64_literal(u64::from(u32::MAX), source);
        let narrow = |word: Expression| {
            cast_word(
                strict_bin(Strict::BitwiseAnd, None, word, mask32.clone(), full, source),
                carrier,
                source,
            )
        };
        return (narrow(quotient64), narrow(remainder64));
    }

    // 64-bit double-width division `(high:low) / divisor` via straight-line
    // Knuth 2-digit base-2^32 division (`Hacker's Delight`, Fig. 9-1 `divlu`).
    let wrap_add = |left, right| {
        strict_bin(
            Strict::Add,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let wrap_sub = |left, right| {
        strict_bin(
            Strict::Subtract,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let wrap_mul = |left, right| {
        strict_bin(
            Strict::Multiply,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let shl = |left, count| {
        strict_bin(
            Strict::ShiftLeft,
            Some(Policy::Wrapping),
            left,
            count,
            full,
            source,
        )
    };
    let shr = |left, count| {
        strict_bin(
            Strict::ShiftRight,
            Some(Policy::Wrapping),
            left,
            count,
            full,
            source,
        )
    };
    let bit_and = |left, right| strict_bin(Strict::BitwiseAnd, None, left, right, full, source);
    let bit_or = |left, right| strict_bin(Strict::BitwiseOr, None, left, right, full, source);
    let bit_xor = |left, right| strict_bin(Strict::BitwiseXor, None, left, right, full, source);

    let safe_divisor = bind64(sat_at_least_one(divisor), "asm#div64_safe_d");
    let shift = bind64(
        Expression::new(
            ExpressionKind::IntegerBitOp {
                operation: ScalarBitOperation::LeadingZeros,
                operand: std::sync::Arc::new(safe_divisor.clone()),
            },
            Some(full),
            source,
        ),
        "asm#div64_shift",
    );
    let vn = bind64(shl(safe_divisor, shift.clone()), "asm#div64_vn");
    let shift_nonzero_bit = shr(
        bit_or(
            shift.clone(),
            wrap_sub(u64_literal(0, source), shift.clone()),
        ),
        u64_literal(63, source),
    );
    let shift_nonzero_mask = wrap_sub(u64_literal(0, source), shift_nonzero_bit);
    let right_shift = bit_and(
        wrap_sub(u64_literal(64, source), shift.clone()),
        u64_literal(63, source),
    );
    let un32 = bind64(
        bit_or(
            shl(high, shift.clone()),
            bit_and(shr(low.clone(), right_shift), shift_nonzero_mask),
        ),
        "asm#div64_un32",
    );
    let un10 = bind64(shl(low, shift.clone()), "asm#div64_un10");

    let low32_mask = u64_literal(u64::from(u32::MAX), source);
    let vn1 = bind64(
        sat_at_least_one(shr(vn.clone(), u64_literal(32, source))),
        "asm#div64_vn1",
    );
    let vn0 = bind64(bit_and(vn.clone(), low32_mask.clone()), "asm#div64_vn0");
    let un1 = bind64(shr(un10.clone(), u64_literal(32, source)), "asm#div64_un1");
    let un0 = bind64(bit_and(un10, low32_mask), "asm#div64_un0");

    // Branchless `a > b` returning 0 or 1 as `u64` via unsigned borrow:
    // `borrow(b - a) = ((~b & a) | (~(b ^ a) & (b -% a))) >> 63`.
    let gt_u64 = |left: Expression, right: Expression| {
        let all_ones = u64_literal(u64::MAX, source);
        let diff = wrap_sub(right.clone(), left.clone());
        let not_right = bit_xor(right.clone(), all_ones.clone());
        let not_xor = bit_xor(bit_xor(right, left.clone()), all_ones);
        shr(
            bit_or(bit_and(not_right, left), bit_and(not_xor, diff)),
            u64_literal(63, source),
        )
    };
    let ge_base = |value: Expression| {
        let upper = shr(value, u64_literal(32, source));
        shr(
            bit_or(upper.clone(), wrap_sub(u64_literal(0, source), upper)),
            u64_literal(63, source),
        )
    };
    let lt_base = |value: Expression| bit_xor(ge_base(value), u64_literal(1, source));

    let refine_digit = |bind64: &mut dyn FnMut(Expression, &'static str) -> Expression,
                        initial_q: Expression,
                        initial_r: Expression,
                        low_limb: &Expression,
                        tag: &'static str| {
        let mut q = initial_q;
        let mut r = initial_r;
        for _ in 0..2 {
            let rhs = wrap_add(shl(r.clone(), u64_literal(32, source)), low_limb.clone());
            let prod = wrap_mul(q.clone(), vn0.clone());
            let prod_gt_rhs = gt_u64(prod, rhs);
            let need_dec = bind64(
                bit_or(ge_base(q.clone()), bit_and(lt_base(r.clone()), prod_gt_rhs)),
                tag,
            );
            let dec_mask = wrap_sub(u64_literal(0, source), need_dec.clone());
            q = bind64(wrap_sub(q, need_dec), "asm#div64_q_step");
            r = bind64(
                wrap_add(r, bit_and(vn1.clone(), dec_mask)),
                "asm#div64_r_step",
            );
        }
        q
    };

    let q1_raw = bind64(
        strict_bin(
            Strict::Divide,
            None,
            un32.clone(),
            vn1.clone(),
            full,
            source,
        ),
        "asm#div64_q1_raw",
    );
    let r1_raw = bind64(
        wrap_sub(un32.clone(), wrap_mul(q1_raw.clone(), vn1.clone())),
        "asm#div64_r1_raw",
    );
    let q1 = refine_digit(&mut bind64, q1_raw, r1_raw, &un1, "asm#div64_q1_dec");
    let un21 = bind64(
        wrap_sub(
            wrap_add(shl(un32, u64_literal(32, source)), un1),
            wrap_mul(q1.clone(), vn.clone()),
        ),
        "asm#div64_un21",
    );

    let q0_raw = bind64(
        strict_bin(
            Strict::Divide,
            None,
            un21.clone(),
            vn1.clone(),
            full,
            source,
        ),
        "asm#div64_q0_raw",
    );
    let r0_raw = bind64(
        wrap_sub(un21.clone(), wrap_mul(q0_raw.clone(), vn1.clone())),
        "asm#div64_r0_raw",
    );
    let q0 = refine_digit(&mut bind64, q0_raw, r0_raw, &un0, "asm#div64_q0_dec");

    let quotient = bind64(
        wrap_add(shl(q1, u64_literal(32, source)), q0.clone()),
        "asm#div64_quotient",
    );
    let remainder = bind64(
        shr(
            wrap_sub(
                wrap_add(shl(un21, u64_literal(32, source)), un0),
                wrap_mul(q0, vn),
            ),
            shift,
        ),
        "asm#div64_remainder",
    );
    (quotient, remainder)
}

#[cfg(test)]
mod tests {
    fn divlu64_model(high: u64, low: u64, divisor: u64) -> (u64, u64) {
        assert!(divisor > 0 && high < divisor);
        let shift = u64::from(divisor.leading_zeros());
        let vn = divisor.wrapping_shl(shift as u32);
        let shift_nonzero_bit = (shift | 0u64.wrapping_sub(shift)) >> 63;
        let shift_nonzero_mask = 0u64.wrapping_sub(shift_nonzero_bit);
        let right_shift = 64u64.wrapping_sub(shift) & 63;
        let un32 = high.wrapping_shl(shift as u32)
            | (low.wrapping_shr(right_shift as u32) & shift_nonzero_mask);
        let un10 = low.wrapping_shl(shift as u32);

        let vn1 = vn >> 32;
        let vn0 = vn & u64::from(u32::MAX);
        let un1 = un10 >> 32;
        let un0 = un10 & u64::from(u32::MAX);

        let gt = |left: u64, right: u64| -> u64 {
            let diff = right.wrapping_sub(left);
            (((!right) & left) | ((!(right ^ left)) & diff)) >> 63
        };
        let ge_base = |value: u64| -> u64 {
            let upper = value >> 32;
            (upper | 0u64.wrapping_sub(upper)) >> 63
        };
        let lt_base = |value: u64| -> u64 { ge_base(value) ^ 1 };

        let refine = |mut q: u64, mut r: u64, low_limb: u64| -> u64 {
            for _ in 0..2 {
                let rhs = r.wrapping_shl(32).wrapping_add(low_limb);
                let prod = q.wrapping_mul(vn0);
                let need_dec = ge_base(q) | (lt_base(r) & gt(prod, rhs));
                let mask = 0u64.wrapping_sub(need_dec);
                q = q.wrapping_sub(need_dec);
                r = r.wrapping_add(vn1 & mask);
            }
            q
        };

        let q1_raw = un32 / vn1;
        let r1_raw = un32.wrapping_sub(q1_raw.wrapping_mul(vn1));
        let q1 = refine(q1_raw, r1_raw, un1);
        let un21 = un32
            .wrapping_shl(32)
            .wrapping_add(un1)
            .wrapping_sub(q1.wrapping_mul(vn));

        let q0_raw = un21 / vn1;
        let r0_raw = un21.wrapping_sub(q0_raw.wrapping_mul(vn1));
        let q0 = refine(q0_raw, r0_raw, un0);

        let quotient = q1.wrapping_shl(32).wrapping_add(q0);
        let remainder = un21
            .wrapping_shl(32)
            .wrapping_add(un0)
            .wrapping_sub(q0.wrapping_mul(vn))
            .wrapping_shr(shift as u32);
        (quotient, remainder)
    }

    fn idiv64_model(high: u64, low: u64, divisor: u64) -> Option<(u64, u64)> {
        if divisor == 0 {
            return None;
        }
        let neg_n_bit = high >> 63;
        let neg_n_mask = 0u64.wrapping_sub(neg_n_bit);
        let neg_d_bit = divisor >> 63;
        let neg_d_mask = 0u64.wrapping_sub(neg_d_bit);
        let low_nonzero = (low | 0u64.wrapping_sub(low)) >> 63;
        let borrow = low_nonzero & neg_n_bit;
        let abs_low = (low ^ neg_n_mask).wrapping_sub(neg_n_mask);
        let abs_high = (high ^ neg_n_mask)
            .wrapping_sub(neg_n_mask)
            .wrapping_sub(borrow);
        let abs_d = (divisor ^ neg_d_mask).wrapping_sub(neg_d_mask);
        if abs_high >= abs_d {
            return None;
        }
        let (q_mag, r_mag) = divlu64_model(abs_high, abs_low, abs_d);
        let q_neg_bit = neg_n_bit ^ neg_d_bit;
        let max_q = ((1u64 << 63) - 1).wrapping_add(q_neg_bit);
        if q_mag > max_q {
            return None;
        }
        let q_neg_mask = 0u64.wrapping_sub(q_neg_bit);
        let q = (q_mag ^ q_neg_mask).wrapping_sub(q_neg_mask);
        let r = (r_mag ^ neg_n_mask).wrapping_sub(neg_n_mask);
        Some((q, r))
    }

    #[test]
    fn divlu64_matches_u128_across_edge_boundaries() {
        let divisors = [
            1u64,
            2,
            3,
            7,
            (1u64 << 32) - 1,
            1u64 << 32,
            (1u64 << 32) + 1,
            (1u64 << 63) - 1,
            1u64 << 63,
            (1u64 << 63) + 1,
            0x8000_0000_ffff_ffff,
            0xffff_ffff_0000_0001,
            u64::MAX - 1,
            u64::MAX,
        ];
        let lows = [
            0u64,
            1,
            2,
            u64::from(u32::MAX),
            1u64 << 32,
            (1u64 << 63) - 1,
            1u64 << 63,
            u64::MAX - 1,
            u64::MAX,
        ];
        for &d in &divisors {
            let highs = [0u64, 1, d / 2, d.saturating_sub(2), d - 1];
            for &hi in &highs {
                if hi >= d {
                    continue;
                }
                for &lo in &lows {
                    let wide = (u128::from(hi) << 64) | u128::from(lo);
                    let expected_q = (wide / u128::from(d)) as u64;
                    let expected_r = (wide % u128::from(d)) as u64;
                    assert_eq!(
                        divlu64_model(hi, lo, d),
                        (expected_q, expected_r),
                        "hi={hi:#x} lo={lo:#x} d={d:#x}"
                    );
                }
            }
        }
    }

    #[test]
    fn idiv64_matches_i128_including_zero_and_overflow_faults() {
        let cases: &[(i128, i64)] = &[
            (0, 0),
            (1, 0),
            (0, 1),
            (0, -1),
            (0, i64::MIN),
            (7, 3),
            (-7, 3),
            (7, -3),
            (-7, -3),
            (i128::from(i64::MIN), 1),
            (i128::from(i64::MIN), -1),
            (i128::from(i64::MIN), i64::MIN),
            (i128::from(i64::MAX), 1),
            (i128::from(i64::MAX), -1),
            (-(1i128 << 64), 2),
            (-(1i128 << 64) - 1, 2),
            (-(1i128 << 64) - 2, 2),
            ((1i128 << 64) - 1, 2),
            ((1i128 << 64) - 2, 2),
            (-(1i128 << 126), i64::MIN),
            (i128::MIN, i64::MIN),
            (i128::MAX, i64::MAX),
            (i128::from(i64::MIN) * i128::from(i64::MAX), i64::MAX),
            (i128::from(i64::MIN) * i128::from(i64::MAX) - 1, i64::MAX),
        ];
        for &(dividend, divisor) in cases {
            let bits = dividend as u128;
            let hi = (bits >> 64) as u64;
            let lo = bits as u64;
            let expected = if divisor == 0 {
                None
            } else {
                let q = dividend / i128::from(divisor);
                let r = dividend % i128::from(divisor);
                if q < i128::from(i64::MIN) || q > i128::from(i64::MAX) {
                    None
                } else {
                    Some((q as i64 as u64, r as i64 as u64))
                }
            };
            assert_eq!(
                idiv64_model(hi, lo, divisor as u64),
                expected,
                "dividend={dividend} divisor={divisor}"
            );
        }
    }
}
