// Bind memory through the ordinary typed place route. The register width
// chooses the extension result, never the amount of memory touched.
use super::*;
use language_core::inline_assembly::{IndexMode, NarrowAccess};

// A typed element index stays an integer. Writeback never adjusts the
// borrow itself or manufactures a pointer. The index register cannot alias
// a transfer register, including its 32-bit view.
pub(super) fn transfer(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    kind: AsmMemoryTransferKind,
    mode: IndexMode,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let machine = lowerer.machine_id;
    let invalid = || {
        reject(
            machine,
            source,
            "expected Arm transfer registers, a tracked place and, for writeback, an aligned signed byte displacement and distinct X index",
        )
    };
    let count = if kind.paired() { 3 } else { 2 };
    if operands.len() != count + usize::from(mode != IndexMode::Direct) {
        return Err(invalid());
    }
    let (transfer, displacement) = operands.split_at(count);
    let (&place, data) = transfer.split_last().ok_or_else(invalid)?;
    let first = view_of(lowerer, data[0])
        .filter(|view| view.target() == AsmTargetApplicability::Aarch64)
        .ok_or_else(invalid)?;
    let mut after = None;
    if let &[literal] = displacement {
        let tree = &lowerer.context.syntax.expressions;
        let ExpressionNode::Indexed(indexed) = tree.expression(place) else {
            return Err(invalid());
        };
        let index = view_of(lowerer, indexed.index)
            .filter(|view| view.bits() == 64 && view.target() == first.target())
            .ok_or_else(invalid)?;
        for &operand in data {
            if view_of(lowerer, operand).ok_or_else(invalid)?.slot() == index.slot() {
                return Err(invalid());
            }
        }
        let ExpressionNode::Integer(offset) = tree.expression(literal) else {
            return Err(invalid());
        };
        let delta = offset
            .value_i64()
            .and_then(|bytes| kind.element_delta(first.bits(), bytes))
            .ok_or_else(invalid)?;
        let next = strict_bin(
            if delta < 0 {
                Strict::Subtract
            } else {
                Strict::Add
            },
            Some(Policy::Wrapping),
            registers.read(index, source),
            u64_literal(delta.unsigned_abs(), source),
            word_type(64),
            source,
        );
        let update = registers.write(index, next, source);
        if mode == IndexMode::Pre {
            out.push(update);
        } else {
            after = Some(update);
        }
    }
    match kind {
        AsmMemoryTransferKind::LoadPair | AsmMemoryTransferKind::StorePair => {
            pair(lowerer, registers, kind, transfer, source, out)?;
        }
        AsmMemoryTransferKind::Narrow { access, bits } => {
            narrow(lowerer, registers, access, bits, transfer, source, out)?;
        }
        AsmMemoryTransferKind::Load | AsmMemoryTransferKind::Store => {
            let memory = match lowerer.context.syntax.expressions.expression(place) {
                ExpressionNode::Name { .. } | ExpressionNode::Member(_) => {
                    check_no_zf_write(lowerer, place, source)?;
                    if view_of(lowerer, place).is_some() {
                        return Err(invalid());
                    }
                    let value = lowerer.lower_expression(place)?;
                    if value.result != Some(word_type(first.bits())) {
                        return Err(invalid());
                    }
                    value
                }
                _ => tracked_place(lowerer, place, first.bits(), source)?,
            };
            if kind == AsmMemoryTransferKind::Load {
                out.push(registers.write(first, memory, source));
            } else {
                emit_assignment(lowerer, memory, registers.read(first, source), source, out);
            }
        }
    }
    if let Some(update) = after {
        out.push(update);
    }
    Ok(())
}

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

// Effective address arithmetic has no access to storage. Only ordinary
// borrowed places can be dereferenced. An address calculation cannot
// create a loan or turn the integer result into an authorized pointer.
pub(super) fn address(
    lowerer: &BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "LEA requires a same-width x86 base, optional scaled register and signed 32-bit displacement",
        )
    };
    let &[destination, expression] = operands else {
        return Err(invalid());
    };
    let destination = view_of(lowerer, destination)
        .filter(|view| view.target() == AsmTargetApplicability::X86_64)
        .ok_or_else(invalid)?;
    let bits = destination.bits();
    let word = word_type(bits);
    let tree = &lowerer.context.syntax.expressions;
    let read = |handle| {
        view_of(lowerer, handle)
            .filter(|view| view.bits() == bits && view.target() == destination.target())
            .map(|view| registers.read(view, source))
            .ok_or_else(invalid)
    };
    let literal = |handle| match tree.expression(handle) {
        ExpressionNode::Integer(value) => value.value_u64(),
        _ => None,
    };
    let arithmetic = |operation, left, right| {
        strict_bin(operation, Some(Policy::Wrapping), left, right, word, source)
    };
    let mut address = expression;
    let mut displacement = None;
    if let ExpressionNode::Binary(binary) = tree.expression(address)
        && let Some(amount) = literal(binary.right)
    {
        let operator = match binary.operator {
            BinaryOperator::Add if amount <= i32::MAX as u64 => Strict::Add,
            BinaryOperator::Subtract if amount <= 1u64 << 31 => Strict::Subtract,
            _ => return Err(invalid()),
        };
        displacement = Some((operator, amount));
        address = binary.left;
    }
    let mut result = if let ExpressionNode::Binary(binary) = tree.expression(address) {
        if binary.operator != BinaryOperator::Add {
            return Err(invalid());
        }
        let index = if let ExpressionNode::Binary(scaled) = tree.expression(binary.right) {
            if scaled.operator != BinaryOperator::Multiply {
                return Err(invalid());
            }
            let scale = literal(scaled.right)
                .filter(|scale| matches!(scale, 1 | 2 | 4 | 8))
                .ok_or_else(invalid)?;
            arithmetic(
                Strict::Multiply,
                read(scaled.left)?,
                unsigned_literal(bits, scale, source),
            )
        } else {
            read(binary.right)?
        };
        arithmetic(Strict::Add, read(binary.left)?, index)
    } else {
        read(address)?
    };
    if let Some((operator, amount)) = displacement {
        result = arithmetic(operator, result, unsigned_literal(bits, amount, source));
    }
    out.push(registers.write(destination, result, source));
    Ok(())
}

// Pair addresses are element positions in an existing borrow. Bind a
// nonconstant index once, before either destination can replace its register.
// Both adjacent accesses retain the ordinary extent and permission checks.
fn pair(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    kind: AsmMemoryTransferKind,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let machine = lowerer.machine_id;
    let invalid = || {
        reject(
            machine,
            source,
            "assembly pair requires matching Arm registers and adjacent tracked elements",
        )
    };
    let &[first, second, memory] = operands else {
        return Err(invalid());
    };
    let first = view_of(lowerer, first).ok_or_else(invalid)?;
    let second = view_of(lowerer, second).ok_or_else(invalid)?;
    let load = kind == AsmMemoryTransferKind::LoadPair;
    if first.target() != AsmTargetApplicability::Aarch64
        || first.target() != second.target()
        || first.bits() != second.bits()
        || (load && first.slot() == second.slot())
    {
        return Err(invalid());
    }
    let carrier = word_type(first.bits());
    let place = tracked_place(lowerer, memory, first.bits(), source)?;
    let ExpressionKind::Index {
        base,
        index,
        contract,
    } = place.kind
    else {
        return Err(invalid());
    };
    if !matches!(base.kind, ExpressionKind::Slot(_)) {
        return Err(invalid());
    }
    let ExpressionNode::Indexed(indexed) = lowerer.context.syntax.expressions.expression(memory)
    else {
        return Err(invalid());
    };
    let pair_indices = if let ExpressionNode::Integer(value) =
        lowerer.context.syntax.expressions.expression(indexed.index)
    {
        let offset = value.value_u64().ok_or_else(invalid)?;
        [
            u64_literal(offset, source),
            u64_literal(offset.checked_add(1).ok_or_else(invalid)?, source),
        ]
    } else {
        let address_type = word_type(64);
        if index.result != Some(address_type) {
            return Err(invalid());
        }
        let slot = lowerer
            .scope
            .push_local(address_type, None, "asm#pair_index");
        out.push(Statement::Bind {
            slot,
            value: std::sync::Arc::unwrap_or_clone(index),
        });
        let captured = slot_expr(slot, address_type, source);
        let next = strict_bin(
            Strict::Add,
            None,
            captured.clone(),
            u64_literal(1, source),
            address_type,
            source,
        );
        [captured, next]
    };
    let elements = pair_indices.map(|position| {
        Expression::new(
            ExpressionKind::Index {
                base: base.clone(),
                index: std::sync::Arc::new(position),
                contract: contract.clone(),
            },
            Some(carrier),
            source,
        )
    });
    let views = [first, second];
    if load {
        let values = elements.map(|value| {
            let slot = lowerer.scope.push_local(carrier, None, "asm#pair_value");
            out.push(Statement::Bind { slot, value });
            slot_expr(slot, carrier, source)
        });
        for (view, value) in views.into_iter().zip(values) {
            out.push(registers.write(view, value, source));
        }
    } else {
        for (destination, view) in elements.into_iter().zip(views) {
            emit_assignment(
                lowerer,
                destination,
                registers.read(view, source),
                source,
                out,
            );
        }
    }
    Ok(())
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

fn narrow(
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
