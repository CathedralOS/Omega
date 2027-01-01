// Lower x86-64 double-width unsigned (`div`) and signed (`idiv`) division.
// Reads the implicit high:low dividend (`rdx:rax` or `edx:eax`) and the
// explicit register divisor before updating either output, guards divide-by-zero
// and quotient overflow with ordinary `Trap` arms, and invalidates all x86
// status flags because Intel/AMD leave CF/OF/SF/ZF/AF/PF undefined.
use super::*;
use semantic_vocabulary::{CrashCause, ScalarBitOperation};

fn bind_word(
    lowerer: &mut BodyLowerer<'_, '_>,
    out: &mut Vec<Statement>,
    ty: ValueType,
    name: &str,
    value: Expression,
    source: SourceOrigin,
) -> Expression {
    let slot = lowerer.scope.push_local(ty, None, name);
    out.push(Statement::Bind { slot, value });
    slot_expr(slot, ty, source)
}

fn trap_when(guard: Expression, source: SourceOrigin, out: &mut Vec<Statement>) {
    out.push(Statement::Arm {
        guard: crate::body::ArmGuard::When(guard),
        target: crate::body::Target::Crash(CrashCause::Trap),
        source,
    });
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
            "division requires one 32-bit or 64-bit x86-64 register divisor",
        )
    };
    let &[divisor_handle] = operands else {
        return Err(invalid());
    };
    let divisor_view = view_of(lowerer, divisor_handle)
        .filter(|view| view.target() == AsmTargetApplicability::X86_64)
        .ok_or_else(invalid)?;
    if flags.snapshot.is_some() {
        return Err(reject(
            lowerer.machine_id,
            source,
            "cannot snapshot undefined division status",
        ));
    }

    let bits = divisor_view.bits();
    let high_view = word_product::implicit_data(divisor_view);
    let low_view = word_product::accumulator(divisor_view);
    let carrier = word_type(bits);
    let full = word_type(64);
    let bool_type = ValueType::plain(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));

    // Snapshot all three inputs before any trap check or register write so
    // `div rax`, `div rdx`, `idiv eax`, and `idiv edx` observe pre-instruction
    // register values.
    let high_in = bind_word(
        lowerer,
        out,
        carrier,
        "asm#div_high",
        registers.read(high_view, source),
        source,
    );
    let low_in = bind_word(
        lowerer,
        out,
        carrier,
        "asm#div_low",
        registers.read(low_view, source),
        source,
    );
    let divisor_in = bind_word(
        lowerer,
        out,
        carrier,
        "asm#div_divisor",
        registers.read(divisor_view, source),
        source,
    );

    let eq_zero = |value: Expression, width: u16| {
        strict_bin(
            Strict::Equal,
            None,
            value,
            unsigned_literal(width, 0, source),
            bool_type,
            source,
        )
    };
    let ge_unsigned = |left: Expression, right: Expression| {
        strict_bin(Strict::GreaterOrEqual, None, left, right, bool_type, source)
    };
    let gt_unsigned = |left: Expression, right: Expression| {
        strict_bin(Strict::Greater, None, left, right, bool_type, source)
    };

    let u64_op = |operator: Strict, policy: Option<Policy>, left: Expression, right: Expression| {
        strict_bin(operator, policy, left, right, full, source)
    };
    let safe_nonzero_u64 = |value: Expression| {
        let predecessor = u64_op(
            Strict::Subtract,
            Some(Policy::Saturating),
            value,
            u64_literal(1, source),
        );
        u64_op(
            Strict::Add,
            Some(Policy::Saturating),
            predecessor,
            u64_literal(1, source),
        )
    };
    let nonzero_bit_u64 = |value: Expression| {
        let negated = u64_op(
            Strict::Subtract,
            Some(Policy::Wrapping),
            u64_literal(0, source),
            value.clone(),
        );
        let combined = u64_op(Strict::BitwiseOr, None, value, negated);
        u64_op(Strict::ShiftRight, None, combined, u64_literal(63, source))
    };
    let apply_sign_u64 = |value: Expression, mask: Expression| {
        let flipped = u64_op(Strict::BitwiseXor, None, value, mask.clone());
        u64_op(Strict::Subtract, Some(Policy::Wrapping), flipped, mask)
    };
    let select_u64 = |when_zero: Expression, when_all_ones: Expression, mask: Expression| {
        let diff = u64_op(Strict::BitwiseXor, None, when_zero.clone(), when_all_ones);
        let masked = u64_op(Strict::BitwiseAnd, None, diff, mask);
        u64_op(Strict::BitwiseXor, None, when_zero, masked)
    };
    let narrow_u32 = |value: Expression| {
        cast_word(
            u64_op(
                Strict::BitwiseAnd,
                None,
                value,
                u64_literal(u64::from(u32::MAX), source),
            ),
            carrier,
            source,
        )
    };

    let (quotient, remainder) = if !signed && bits == 32 {
        // Unsigned 64-by-32 division faults iff divisor == 0 or high >= divisor.
        trap_when(eq_zero(divisor_in.clone(), 32), source, out);
        trap_when(
            ge_unsigned(high_in.clone(), divisor_in.clone()),
            source,
            out,
        );

        let high_u64 = cast_word(high_in, full, source);
        let low_u64 = cast_word(low_in, full, source);
        let divisor_u64 = cast_word(divisor_in, full, source);
        let dividend = bind_word(
            lowerer,
            out,
            full,
            "asm#div32_dividend",
            u64_op(
                Strict::BitwiseOr,
                None,
                u64_op(
                    Strict::ShiftLeft,
                    Some(Policy::Wrapping),
                    high_u64,
                    u64_literal(32, source),
                ),
                low_u64,
            ),
            source,
        );
        let safe_divisor = bind_word(
            lowerer,
            out,
            full,
            "asm#div32_safe_divisor",
            safe_nonzero_u64(divisor_u64),
            source,
        );
        let quotient_u64 = u64_op(
            Strict::Divide,
            Some(Policy::Wrapping),
            dividend.clone(),
            safe_divisor.clone(),
        );
        let remainder_u64 = u64_op(
            Strict::Remainder,
            Some(Policy::Wrapping),
            dividend,
            safe_divisor,
        );
        (narrow_u32(quotient_u64), narrow_u32(remainder_u64))
    } else if signed && bits == 32 {
        // Signed 64-by-32 division faults on divisor == 0 or quotient outside
        // [-2^31, 2^31 - 1]. Remainder always carries the dividend's sign.
        trap_when(eq_zero(divisor_in.clone(), 32), source, out);

        let high_u64 = cast_word(high_in, full, source);
        let low_u64 = cast_word(low_in, full, source);
        let divisor_u64 = cast_word(divisor_in, full, source);
        let dividend_bits = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_dividend",
            u64_op(
                Strict::BitwiseOr,
                None,
                u64_op(
                    Strict::ShiftLeft,
                    Some(Policy::Wrapping),
                    high_u64.clone(),
                    u64_literal(32, source),
                ),
                low_u64,
            ),
            source,
        );
        let dividend_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_dividend_neg",
            u64_op(Strict::ShiftRight, None, high_u64, u64_literal(31, source)),
            source,
        );
        let divisor_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_divisor_neg",
            u64_op(
                Strict::ShiftRight,
                None,
                divisor_u64.clone(),
                u64_literal(31, source),
            ),
            source,
        );
        let quotient_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_quotient_neg",
            u64_op(
                Strict::BitwiseXor,
                None,
                dividend_neg.clone(),
                divisor_neg.clone(),
            ),
            source,
        );
        let dividend_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_dividend_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                dividend_neg,
            ),
            source,
        );
        let divisor_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_divisor_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                divisor_neg,
            ),
            source,
        );
        let quotient_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_quotient_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                quotient_neg.clone(),
            ),
            source,
        );

        let abs_dividend = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_abs_dividend",
            apply_sign_u64(dividend_bits, dividend_mask.clone()),
            source,
        );
        let abs_divisor_raw = apply_sign_u64(divisor_u64, divisor_mask);
        let abs_divisor = u64_op(
            Strict::BitwiseAnd,
            None,
            abs_divisor_raw,
            u64_literal(u64::from(u32::MAX), source),
        );
        let safe_divisor = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_safe_divisor",
            safe_nonzero_u64(abs_divisor),
            source,
        );
        let abs_quotient = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_abs_quotient",
            u64_op(
                Strict::Divide,
                Some(Policy::Wrapping),
                abs_dividend.clone(),
                safe_divisor.clone(),
            ),
            source,
        );
        let abs_remainder = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv32_abs_remainder",
            u64_op(
                Strict::Remainder,
                Some(Policy::Wrapping),
                abs_dividend,
                safe_divisor,
            ),
            source,
        );
        let max_quotient = u64_op(
            Strict::Add,
            Some(Policy::Wrapping),
            u64_literal(i32::MAX as u64, source),
            quotient_neg,
        );
        trap_when(gt_unsigned(abs_quotient.clone(), max_quotient), source, out);

        let signed_quotient = apply_sign_u64(abs_quotient, quotient_mask);
        let signed_remainder = apply_sign_u64(abs_remainder, dividend_mask);
        (narrow_u32(signed_quotient), narrow_u32(signed_remainder))
    } else if !signed {
        // Unsigned 128-by-64 division faults iff divisor == 0 or high >= divisor.
        trap_when(eq_zero(divisor_in.clone(), 64), source, out);
        trap_when(
            ge_unsigned(high_in.clone(), divisor_in.clone()),
            source,
            out,
        );
        div_128_by_64(lowerer, high_in, low_in, divisor_in, source, out)
    } else {
        // Signed 128-by-64 division faults on divisor == 0 or signed quotient
        // outside [-2^63, 2^63 - 1]. Remainder carries the dividend's sign.
        trap_when(eq_zero(divisor_in.clone(), 64), source, out);

        let dividend_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_dividend_neg",
            u64_op(
                Strict::ShiftRight,
                None,
                high_in.clone(),
                u64_literal(63, source),
            ),
            source,
        );
        let divisor_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_divisor_neg",
            u64_op(
                Strict::ShiftRight,
                None,
                divisor_in.clone(),
                u64_literal(63, source),
            ),
            source,
        );
        let quotient_neg = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_quotient_neg",
            u64_op(
                Strict::BitwiseXor,
                None,
                dividend_neg.clone(),
                divisor_neg.clone(),
            ),
            source,
        );
        let dividend_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_dividend_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                dividend_neg,
            ),
            source,
        );
        let divisor_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_divisor_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                divisor_neg,
            ),
            source,
        );
        let quotient_mask = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_quotient_mask",
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                quotient_neg.clone(),
            ),
            source,
        );

        let neg_low = u64_op(
            Strict::Subtract,
            Some(Policy::Wrapping),
            u64_literal(0, source),
            low_in.clone(),
        );
        let low_borrow = nonzero_bit_u64(low_in.clone());
        let neg_high = u64_op(
            Strict::Subtract,
            Some(Policy::Wrapping),
            u64_op(
                Strict::Subtract,
                Some(Policy::Wrapping),
                u64_literal(0, source),
                high_in.clone(),
            ),
            low_borrow,
        );
        let abs_low = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_abs_low",
            select_u64(low_in, neg_low, dividend_mask.clone()),
            source,
        );
        let abs_high = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_abs_high",
            select_u64(high_in, neg_high, dividend_mask.clone()),
            source,
        );
        let abs_divisor = bind_word(
            lowerer,
            out,
            full,
            "asm#idiv64_abs_divisor",
            apply_sign_u64(divisor_in, divisor_mask),
            source,
        );

        // If |high| >= |divisor|, then |quotient| >= 2^64 > 2^63, so trap before
        // running the 128-by-64 unsigned kernel.
        trap_when(
            ge_unsigned(abs_high.clone(), abs_divisor.clone()),
            source,
            out,
        );

        let (abs_quotient, abs_remainder) =
            div_128_by_64(lowerer, abs_high, abs_low, abs_divisor, source, out);
        let max_quotient = u64_op(
            Strict::Add,
            Some(Policy::Wrapping),
            u64_literal(i64::MAX as u64, source),
            quotient_neg,
        );
        trap_when(gt_unsigned(abs_quotient.clone(), max_quotient), source, out);

        (
            apply_sign_u64(abs_quotient, quotient_mask),
            apply_sign_u64(abs_remainder, dividend_mask),
        )
    };

    let quotient = bind_word(lowerer, out, carrier, "asm#div_quotient", quotient, source);
    let remainder = bind_word(
        lowerer,
        out,
        carrier,
        "asm#div_remainder",
        remainder,
        source,
    );
    word_flags::WordResult::invalidate_status(flags, out);
    out.push(registers.write(low_view, quotient, source));
    out.push(registers.write(high_view, remainder, source));
    Ok(())
}

// Straight-line Knuth Algorithm D (base 2^32) for unsigned 128-by-64 division
// assuming `high < divisor` (and therefore `divisor > 0`). Uses branchless
// adjustment steps so lowering introduces zero extra control-flow joins.
fn div_128_by_64(
    lowerer: &mut BodyLowerer<'_, '_>,
    high: Expression,
    low: Expression,
    divisor: Expression,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> (Expression, Expression) {
    let full = word_type(64);
    let op = |operator: Strict, policy: Option<Policy>, left: Expression, right: Expression| {
        strict_bin(operator, policy, left, right, full, source)
    };
    let mut bind = |name: &str, value: Expression| -> Expression {
        let slot = lowerer.scope.push_local(full, None, name);
        out.push(Statement::Bind { slot, value });
        slot_expr(slot, full, source)
    };
    let safe_nonzero = |value: Expression| {
        let pred = op(
            Strict::Subtract,
            Some(Policy::Saturating),
            value,
            u64_literal(1, source),
        );
        op(
            Strict::Add,
            Some(Policy::Saturating),
            pred,
            u64_literal(1, source),
        )
    };
    let nonzero_bit = |value: Expression| {
        let neg = op(
            Strict::Subtract,
            Some(Policy::Wrapping),
            u64_literal(0, source),
            value.clone(),
        );
        op(
            Strict::ShiftRight,
            None,
            op(Strict::BitwiseOr, None, value, neg),
            u64_literal(63, source),
        )
    };
    let gt_bit = |left: Expression, right: Expression| {
        let excess = op(Strict::Subtract, Some(Policy::Saturating), left, right);
        nonzero_bit(excess)
    };
    let lower32 = |value: Expression| {
        op(
            Strict::BitwiseAnd,
            None,
            value,
            u64_literal(u64::from(u32::MAX), source),
        )
    };
    let upper32 = |value: Expression| op(Strict::ShiftRight, None, value, u64_literal(32, source));
    let shl32 = |value: Expression| {
        op(
            Strict::ShiftLeft,
            Some(Policy::Wrapping),
            value,
            u64_literal(32, source),
        )
    };

    let safe_divisor = bind("asm#div64_safe_d", safe_nonzero(divisor));
    let raw_shift = Expression::new(
        ExpressionKind::IntegerBitOp {
            operation: ScalarBitOperation::LeadingZeros,
            operand: std::sync::Arc::new(safe_divisor.clone()),
        },
        Some(full),
        source,
    );
    let shift = bind(
        "asm#div64_shift",
        op(Strict::BitwiseAnd, None, raw_shift, u64_literal(63, source)),
    );
    let dn = bind(
        "asm#div64_dn",
        op(
            Strict::ShiftLeft,
            Some(Policy::Wrapping),
            safe_divisor,
            shift.clone(),
        ),
    );
    let dn_hi = bind("asm#div64_dn_hi", upper32(dn.clone()));
    let dn_lo = bind("asm#div64_dn_lo", lower32(dn.clone()));
    let safe_dn_hi = bind("asm#div64_safe_dn_hi", safe_nonzero(dn_hi.clone()));

    // Shift `(high, low)` left by `shift` in 0..=63 without shifting by 64:
    // `(low >> 1) >> (63 - shift)` equals `0` when `shift == 0` and
    // `low >> (64 - shift)` otherwise.
    let complement_shift = op(
        Strict::BitwiseAnd,
        None,
        op(
            Strict::Subtract,
            Some(Policy::Wrapping),
            u64_literal(63, source),
            shift.clone(),
        ),
        u64_literal(63, source),
    );
    let low_carry = op(
        Strict::ShiftRight,
        Some(Policy::Wrapping),
        op(
            Strict::ShiftRight,
            None,
            low.clone(),
            u64_literal(1, source),
        ),
        complement_shift,
    );
    let un_hi = bind(
        "asm#div64_un_hi",
        op(
            Strict::BitwiseOr,
            None,
            op(
                Strict::ShiftLeft,
                Some(Policy::Wrapping),
                high,
                shift.clone(),
            ),
            low_carry,
        ),
    );
    let un_lo = bind(
        "asm#div64_un_lo",
        op(
            Strict::ShiftLeft,
            Some(Policy::Wrapping),
            low,
            shift.clone(),
        ),
    );
    let un1 = bind("asm#div64_un1", upper32(un_lo.clone()));
    let un0 = bind("asm#div64_un0", lower32(un_lo));

    let mut refine_digit =
        |top_word: Expression, low_digit: Expression| -> (Expression, Expression) {
            let mut q = bind(
                "asm#div64_q_trial",
                op(
                    Strict::Divide,
                    Some(Policy::Wrapping),
                    top_word.clone(),
                    safe_dn_hi.clone(),
                ),
            );
            let mut rhat = bind(
                "asm#div64_rhat_trial",
                op(
                    Strict::Remainder,
                    Some(Policy::Wrapping),
                    top_word.clone(),
                    safe_dn_hi.clone(),
                ),
            );
            for _ in 0..2 {
                let q_too_big = nonzero_bit(upper32(q.clone()));
                let rhat_fits = op(
                    Strict::BitwiseXor,
                    None,
                    u64_literal(1, source),
                    nonzero_bit(upper32(rhat.clone())),
                );
                let lhs = op(
                    Strict::Multiply,
                    Some(Policy::Wrapping),
                    lower32(q.clone()),
                    dn_lo.clone(),
                );
                let rhs = op(
                    Strict::BitwiseOr,
                    None,
                    shl32(rhat.clone()),
                    low_digit.clone(),
                );
                let adjust = bind(
                    "asm#div64_adjust",
                    op(
                        Strict::BitwiseOr,
                        None,
                        q_too_big,
                        op(Strict::BitwiseAnd, None, rhat_fits, gt_bit(lhs, rhs)),
                    ),
                );
                let adjust_mask = op(
                    Strict::Subtract,
                    Some(Policy::Wrapping),
                    u64_literal(0, source),
                    adjust.clone(),
                );
                q = bind(
                    "asm#div64_q_step",
                    op(Strict::Subtract, Some(Policy::Wrapping), q, adjust),
                );
                rhat = bind(
                    "asm#div64_rhat_step",
                    op(
                        Strict::Add,
                        Some(Policy::Wrapping),
                        rhat,
                        op(Strict::BitwiseAnd, None, dn_hi.clone(), adjust_mask),
                    ),
                );
            }
            let next_rem = bind(
                "asm#div64_rem_step",
                op(
                    Strict::Subtract,
                    Some(Policy::Wrapping),
                    op(Strict::BitwiseOr, None, shl32(top_word), low_digit),
                    op(
                        Strict::Multiply,
                        Some(Policy::Wrapping),
                        q.clone(),
                        dn.clone(),
                    ),
                ),
            );
            (q, next_rem)
        };

    let (q1, un21) = refine_digit(un_hi, un1);
    let (q0, rn) = refine_digit(un21, un0);

    let quotient = bind(
        "asm#div64_quotient",
        op(Strict::BitwiseOr, None, shl32(q1), q0),
    );
    let remainder = bind(
        "asm#div64_remainder",
        op(Strict::ShiftRight, Some(Policy::Wrapping), rn, shift),
    );
    (quotient, remainder)
}
