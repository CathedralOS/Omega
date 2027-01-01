// Register transforms. Decode source roles once, before
// building ordinary checked integer expressions for the selected operation.
use super::*;
use semantic_vocabulary::ScalarBitOperation;

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    contract: AsmInstructionContract,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    flags: &ObservedFlags<'_>,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "word operation requires matching register views and an in-range shift count",
        )
    };
    let AsmInstructionShape::Transform(operation, inputs) = contract.shape else {
        return Err(invalid());
    };
    let (destination, left, right) = match (inputs, operands) {
        (TransformInputs::InPlaceShift, &[destination, count]) => {
            (destination, destination, Some(count))
        }
        (TransformInputs::InPlace, &[destination]) => (destination, destination, None),
        (TransformInputs::Unary, &[destination, input]) => (destination, input, None),
        (
            TransformInputs::Pair | TransformInputs::Shift | TransformInputs::ImmediateByte,
            &[destination, left, right],
        ) => (destination, left, Some(right)),
        _ => return Err(invalid()),
    };
    let destination = view_of(lowerer, destination)
        .filter(|view| view.target() == contract.target)
        .ok_or_else(invalid)?;
    let bits = destination.bits();
    let carrier = word_type(bits);
    let read = |handle| {
        view_of(lowerer, handle)
            .filter(|view| view.bits() == bits && view.target() == contract.target)
            .map(|view| registers.read(view, source))
    };
    let input = read(left).ok_or_else(invalid)?;
    let literal = |value| unsigned_literal(bits, value, source);
    let binary = |operator, left, right| {
        let wrapping = matches!(
            operator,
            Strict::Multiply | Strict::Subtract | Strict::ShiftLeft | Strict::ShiftRight
        );
        strict_bin(
            operator,
            wrapping.then_some(Policy::Wrapping),
            left,
            right,
            carrier,
            source,
        )
    };
    let mask = u64::MAX >> (64 - bits);
    let last = u64::from(bits - 1);
    let immediate = match inputs {
        TransformInputs::Pair | TransformInputs::Unary | TransformInputs::InPlace => None,
        TransformInputs::Shift | TransformInputs::InPlaceShift | TransformInputs::ImmediateByte => {
            let handle = right.ok_or_else(invalid)?;
            match lowerer.context.syntax.expressions.expression(handle) {
                ExpressionNode::Integer(value) => {
                    let maximum = if inputs == TransformInputs::Shift {
                        last
                    } else {
                        u64::from(u8::MAX)
                    };
                    Some(
                        value
                            .value_u64()
                            .filter(|count| *count <= maximum)
                            .ok_or_else(invalid)?
                            & last,
                    )
                }
                _ if inputs == TransformInputs::Shift => None,
                _ => return Err(invalid()),
            }
        }
    };
    let other = || {
        immediate
            .map(literal)
            .or_else(|| right.and_then(read))
            .ok_or_else(invalid)
    };
    let bit_op = |operation, value| {
        Expression::new(
            ExpressionKind::IntegerBitOp {
                operation,
                operand: std::sync::Arc::new(value),
            },
            Some(carrier),
            source,
        )
    };
    let count = || other().map(|value| binary(Strict::BitwiseAnd, value, literal(last)));
    use WordTransform::*;
    let original = input.clone();
    let result = match operation {
        SwapBytes => bit_op(ScalarBitOperation::SwapBytes, input),
        Invert => binary(Strict::BitwiseXor, input, literal(mask)),
        CountOnes => bit_op(ScalarBitOperation::CountOnes, input),
        TrailingZeros => bit_op(ScalarBitOperation::TrailingZeros, input),
        LeadingZeros => bit_op(ScalarBitOperation::LeadingZeros, input),
        ReverseBits => {
            // Reverse the bits within each byte, then use the ordinary byte swap.
            let mut value = input;
            for (distance, lanes) in [
                (1, 0x5555_5555_5555_5555),
                (2, 0x3333_3333_3333_3333),
                (4, 0x0f0f_0f0f_0f0f_0f0f),
            ] {
                let high = binary(Strict::ShiftRight, value.clone(), literal(distance));
                let low = binary(Strict::BitwiseAnd, value, literal(lanes & mask));
                let merged = binary(
                    Strict::BitwiseOr,
                    binary(Strict::BitwiseAnd, high, literal(lanes & mask)),
                    binary(Strict::ShiftLeft, low, literal(distance)),
                );
                let slot = lowerer.scope.push_local(carrier, None, "asm#reverse_lanes");
                out.push(Statement::Bind {
                    slot,
                    value: merged,
                });
                value = slot_expr(slot, carrier, source);
            }
            bit_op(ScalarBitOperation::SwapBytes, value)
        }
        Multiply => binary(Strict::Multiply, input, other()?),
        SignedDivide | UnsignedDivide => {
            // Both forms return zero on zero. Clamp the unsigned magnitude
            // to at least one *before* division, and clear that case's result.
            // Applying signs in wrapping arithmetic also covers MIN / -1.
            let divisor = other()?;
            let sign_mask = |word| {
                binary(
                    Strict::Subtract,
                    literal(0),
                    binary(Strict::ShiftRight, word, literal(last)),
                )
            };
            let apply = |word, sign: Expression| {
                binary(
                    Strict::Subtract,
                    binary(Strict::BitwiseXor, word, sign.clone()),
                    sign,
                )
            };
            let (dividend, magnitude, sign) = if operation == SignedDivide {
                let first = sign_mask(input.clone());
                let second = sign_mask(divisor.clone());
                (
                    apply(input, first.clone()),
                    apply(divisor, second.clone()),
                    Some(binary(Strict::BitwiseXor, first, second)),
                )
            } else {
                (input, divisor, None)
            };
            let saturated = |operator, left| {
                strict_bin(
                    operator,
                    Some(Policy::Saturating),
                    left,
                    literal(1),
                    carrier,
                    source,
                )
            };
            let safe = saturated(Strict::Add, saturated(Strict::Subtract, magnitude.clone()));
            let nonzero = sign_mask(binary(
                Strict::BitwiseOr,
                magnitude.clone(),
                binary(Strict::Subtract, literal(0), magnitude),
            ));
            let quotient = binary(
                Strict::Divide,
                binary(Strict::BitwiseAnd, dividend, nonzero),
                safe,
            );
            match sign {
                Some(mask) => apply(quotient, mask),
                None => quotient,
            }
        }
        ShiftLeft => binary(Strict::ShiftLeft, input, count()?),
        ShiftRight => binary(Strict::ShiftRight, input, count()?),
        SignedShiftRight => {
            let sign = binary(Strict::ShiftRight, input.clone(), literal(last));
            let fill = binary(Strict::Subtract, literal(0), sign);
            let positive = binary(Strict::BitwiseXor, input, fill.clone());
            binary(
                Strict::BitwiseXor,
                binary(Strict::ShiftRight, positive, count()?),
                fill,
            )
        }
        RotateRight | RotateLeft => {
            let count = count()?;
            let complementary = binary(
                Strict::BitwiseAnd,
                binary(Strict::Subtract, literal(0), count.clone()),
                literal(last),
            );
            let (count, complementary) = if operation == RotateLeft {
                (complementary, count)
            } else {
                (count, complementary)
            };
            binary(
                Strict::BitwiseOr,
                binary(Strict::ShiftRight, input.clone(), count),
                binary(Strict::ShiftLeft, input, complementary),
            )
        }
    };
    let result = if contract.flags_data_flow == AsmFlagsDataFlow::ArithmeticResult
        && immediate != Some(0)
        && (flags.chains.live() || flags.zero.is_some() || flags.snapshot.is_some())
    {
        if flags.snapshot.is_some() {
            return Err(reject(
                lowerer.machine_id,
                source,
                "cannot snapshot partial transform status",
            ));
        }
        let slot = lowerer
            .scope
            .push_local(carrier, None, "asm#transform_result");
        out.push(Statement::Bind {
            slot,
            value: result,
        });
        let result = slot_expr(slot, carrier, source);
        let status = word_flags::WordResult {
            bits,
            result: &result,
            source,
        };
        if let Some(distance) = immediate {
            status.publish_shift(flags, operation, &original, distance, out);
        } else {
            status.publish_count(flags, operation, &original, out);
        }
        result
    } else {
        result
    };
    out.push(registers.write(destination, result, source));
    Ok(())
}
