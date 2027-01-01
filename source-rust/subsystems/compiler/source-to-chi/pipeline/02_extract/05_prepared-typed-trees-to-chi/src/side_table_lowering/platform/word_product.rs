// Produce unsigned high and low words using the existing wrapping Psi
// operations. Bind both results before committing either destination.
use super::*;

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    form: ProductForm,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "unsigned product requires three same-width register views on its architecture",
        )
    };
    let [high, second, last] = operands else {
        return Err(invalid());
    };
    let high = view_of(lowerer, *high).ok_or_else(invalid)?;
    let second = view_of(lowerer, *second).ok_or_else(invalid)?;
    let last = view_of(lowerer, *last).ok_or_else(invalid)?;
    let bits = high.bits();
    if second.bits() != bits
        || last.bits() != bits
        || second.target() != high.target()
        || last.target() != high.target()
    {
        return Err(invalid());
    }
    let (first, low) = match form {
        ProductForm::High if bits == 64 && high.target() == AsmTargetApplicability::Aarch64 => {
            (second, None)
        }
        ProductForm::Split if high.target() == AsmTargetApplicability::X86_64 => {
            if high.slot() == second.slot() {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "multiply destinations must name distinct physical registers",
                ));
            }
            (implicit_data(high), Some(second))
        }
        ProductForm::High | ProductForm::Split => return Err(invalid()),
    };

    let full = word_type(64);
    let widen = |view| cast_word(registers.read(view, source), full, source);
    let left = widen(first);
    let right = widen(last);
    let product = |left, right| {
        strict_bin(
            Strict::Multiply,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let sum = |left, right| {
        strict_bin(
            Strict::Add,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let upper = |value| {
        strict_bin(
            Strict::ShiftRight,
            None,
            value,
            u64_literal(32, source),
            full,
            source,
        )
    };
    let lower = |value| {
        strict_bin(
            Strict::BitwiseAnd,
            None,
            value,
            u64_literal(u64::from(u32::MAX), source),
            full,
            source,
        )
    };
    let mut bind = |value| {
        let slot = lowerer.scope.push_local(full, None, "asm#partial_product");
        out.push(Statement::Bind { slot, value });
        slot_expr(slot, full, source)
    };
    let bottom = low.map(|_| bind(product(left.clone(), right.clone())));
    let top = if bits == 32 {
        upper(bottom.clone().expect("split product"))
    } else {
        // Each intermediate fits a word. Propagate the low product carry
        // through the two cross terms before adding the high product.
        let left_low = bind(lower(left.clone()));
        let right_low = bind(lower(right.clone()));
        let left_high = bind(upper(left));
        let right_high = bind(upper(right));
        let carry = upper(product(left_low.clone(), right_low.clone()));
        let cross = bind(sum(product(left_high.clone(), right_low), carry));
        let middle = sum(product(left_low, right_high.clone()), lower(cross.clone()));
        sum(
            product(left_high, right_high),
            sum(upper(cross), upper(middle)),
        )
    };
    let top = bind(top);
    let narrow = |value| cast_word(value, word_type(bits), source);
    if let (Some(destination), Some(bottom)) = (low, bottom) {
        let value = if bits == 32 { lower(bottom) } else { bottom };
        out.push(registers.write(destination, narrow(value), source));
    }
    out.push(registers.write(high, narrow(top), source));
    Ok(())
}

pub(super) fn implicit_data(view: AsmRegisterView) -> AsmRegisterView {
    AsmRegisterView::from_name(if view.bits() == 64 { "rdx" } else { "edx" })
        .expect("x86 data register")
}
