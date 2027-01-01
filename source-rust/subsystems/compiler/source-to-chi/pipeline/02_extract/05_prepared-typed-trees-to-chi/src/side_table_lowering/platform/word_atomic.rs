// Bind one existing atomic access. No load/store expansion, even when the
// instruction discards the prior value. Arithmetic flags use that same read.
use super::*;
use crate::body::{AtomicAccess, AtomicOperation, StorageShape};
use language_core::inline_assembly::{AtomicForm, AtomicResult, AtomicUpdate};
use terminal_psi::{AtomicAccessEvent, AtomicReadModifyWrite};

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    form: AtomicForm,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    flags: &ObservedFlags<'_>,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let machine = lowerer.machine_id;
    let invalid = || {
        reject(
            machine,
            source,
            "atomic assembly requires a tracked atomic cell and matching unsigned register widths",
        )
    };
    let (place, input, output, target) = match (form.result, operands) {
        (AtomicResult::ReplaceInput, &[place, input]) => {
            (place, input, Some(input), AsmTargetApplicability::X86_64)
        }
        (AtomicResult::Separate, &[input, output, place]) => {
            (place, input, Some(output), AsmTargetApplicability::Aarch64)
        }
        (AtomicResult::Discard, &[input, place]) => {
            (place, input, None, AsmTargetApplicability::Aarch64)
        }
        _ => return Err(invalid()),
    };
    let read = |handle| {
        view_of(lowerer, handle)
            .filter(|view| view.target() == target)
            .ok_or_else(invalid)
    };
    let input = read(input)?;
    let output = output.map(read).transpose()?;
    let bits = input.bits();
    if output.is_some_and(|view| view.bits() != bits) {
        return Err(invalid());
    }
    let carrier = word_type(bits);
    let place = lowerer.lower_expression(place)?;
    let Some(ValueType::Record(record, _, _)) = place.result else {
        return Err(invalid());
    };
    let Some(StorageShape::AtomicCell(cell, qual)) = lowerer
        .context
        .records
        .get(record)
        .map(|record| &record.shape)
    else {
        return Err(invalid());
    };
    if ValueType::Scalar(cell.scalar_type(), *qual) != carrier {
        return Err(invalid());
    }
    let incoming = registers.read(input, source);
    let update = if form.update == AtomicUpdate::Clear {
        let mask = if bits == 32 {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        };
        strict_bin(
            Strict::BitwiseXor,
            None,
            incoming.clone(),
            unsigned_literal(bits, mask, source),
            carrier,
            source,
        )
    } else {
        incoming.clone()
    };
    let ordering = form.ordering;
    let modify = |operation| AtomicAccessEvent::ReadModifyWrite {
        operation,
        operand: 0,
        ordering,
    };
    let event = match form.update {
        AtomicUpdate::Exchange => AtomicAccessEvent::Swap { value: 0, ordering },
        AtomicUpdate::Add => modify(AtomicReadModifyWrite::FetchAdd),
        AtomicUpdate::Clear => modify(AtomicReadModifyWrite::FetchAnd),
        AtomicUpdate::Toggle => modify(AtomicReadModifyWrite::FetchXor),
        AtomicUpdate::Set => modify(AtomicReadModifyWrite::FetchOr),
    };
    let value = Expression::new(
        ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
            place: std::sync::Arc::new(place),
            event,
            operands: std::sync::Arc::from([update]),
            result: language_core::atomic::AtomicExpressionResultCustody::Scalar,
            installs: None,
        })),
        Some(carrier),
        source,
    );
    let slot = lowerer.scope.push_local(carrier, None, "asm#atomic_prior");
    out.push(Statement::Bind { slot, value });
    let prior = slot_expr(slot, carrier, source);
    if target == AsmTargetApplicability::X86_64
        && form.update == AtomicUpdate::Add
        && (flags.snapshot.is_some() || flags.chains.live() || flags.zero.is_some())
    {
        let sum = strict_bin(
            Strict::Add,
            Some(Policy::Wrapping),
            prior.clone(),
            incoming.clone(),
            carrier,
            source,
        );
        let sum_slot = lowerer.scope.push_local(carrier, None, "asm#atomic_sum");
        out.push(Statement::Bind {
            slot: sum_slot,
            value: sum,
        });
        ArithmeticResult {
            operation: WordOperation::Add,
            target,
            bits,
            left: prior.clone(),
            right: incoming,
            result: slot_expr(sum_slot, carrier, source),
            source,
        }
        .publish(flags, out);
    }
    if let Some(output) = output {
        out.push(registers.write(output, prior, source));
    }
    Ok(())
}
