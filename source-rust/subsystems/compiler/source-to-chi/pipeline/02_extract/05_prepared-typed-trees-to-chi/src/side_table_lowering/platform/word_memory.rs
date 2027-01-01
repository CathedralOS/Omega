// Bind memory through the ordinary typed place route. The register width
// chooses the extension result, never the amount of memory touched.
use super::*;
use language_core::inline_assembly::NarrowAccess;

fn tracked_place(
    lowerer: &mut BodyLowerer<'_, '_>,
    place: ExpressionHandle,
    bits: u16,
    source: SourceOrigin,
) -> Checked<Expression> {
    let machine = lowerer.machine_id;
    let invalid = || {
        reject(
            machine,
            source,
            "assembly transfer requires an exact-width tracked memory place",
        )
    };
    match lowerer.context.syntax.expressions.expression(place) {
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {}
        ExpressionNode::Indexed(_) => {}
        _ => return Err(invalid()),
    }
    let place = lowerer.lower_expression(place)?;
    let memory = word_type(bits);
    if place.result != Some(memory) {
        return Err(invalid());
    }
    Ok(place)
}

// SETcc writes a single byte in tracked storage. No partial-register view
// is created, even when the surrounding body uses full-width registers.
pub(super) fn store_bit(
    lowerer: &mut BodyLowerer<'_, '_>,
    operands: &[ExpressionHandle],
    bit: Expression,
    when_set: bool,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let &[handle] = operands else {
        return Err(reject(
            lowerer.machine_id,
            source,
            "SETcc requires one byte place",
        ));
    };
    let place = tracked_place(lowerer, handle, 8, source)?;
    let value = if when_set {
        bit
    } else {
        strict_bin(
            Strict::BitwiseXor,
            None,
            bit,
            u64_literal(1, source),
            word_type(64),
            source,
        )
    };
    // A compound predicate may combine several full-width flag slots. Fence
    // its single output bit before the ordinary exact byte conversion.
    let bit = strict_bin(
        Strict::BitwiseAnd,
        None,
        value,
        u64_literal(1, source),
        word_type(64),
        source,
    );
    emit_assignment(
        lowerer,
        place,
        cast_word(bit, word_type(8), source),
        source,
        out,
    );
    Ok(())
}

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    access: NarrowAccess,
    bits: u16,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let machine = lowerer.machine_id;
    let invalid = || {
        reject(
            machine,
            source,
            "assembly transfer requires a matching Arm register and an exact-width tracked memory place",
        )
    };
    let &[register, place] = operands else {
        return Err(invalid());
    };
    let view = view_of(lowerer, register)
        .filter(|view| {
            view.target() == AsmTargetApplicability::Aarch64
                && view.bits() > bits
                && (view.bits() == 32 || access == NarrowAccess::SignExtend)
        })
        .ok_or_else(invalid)?;
    let place = tracked_place(lowerer, place, bits, source)?;
    let memory = word_type(bits);
    let carrier = word_type(view.bits());
    let literal = |value| unsigned_literal(view.bits(), value, source);
    if access == NarrowAccess::StoreLow {
        let low = strict_bin(
            Strict::BitwiseAnd,
            None,
            registers.read(view, source),
            literal((1u64 << bits) - 1),
            carrier,
            source,
        );
        emit_assignment(lowerer, place, cast_word(low, memory, source), source, out);
    } else {
        let extended = cast_word(place, carrier, source);
        let value = if access == NarrowAccess::SignExtend {
            let sign = literal(1u64 << (bits - 1));
            let biased = strict_bin(
                Strict::BitwiseXor,
                None,
                extended,
                sign.clone(),
                carrier,
                source,
            );
            strict_bin(
                Strict::Subtract,
                Some(Policy::Wrapping),
                biased,
                sign,
                carrier,
                source,
            )
        } else {
            extended
        };
        out.push(registers.write(view, value, source));
    }
    Ok(())
}
