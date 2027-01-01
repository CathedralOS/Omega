// Produce the high and low words using the existing wrapping Psi
// operations. Bind both results before committing either destination.
use super::*;

pub(super) fn lower(
    lowerer: &mut BodyLowerer<'_, '_>,
    registers: &RegisterBank,
    form: ProductForm,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
    flags: &ObservedFlags<'_>,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "product requires same-width register views in the selected operand form",
        )
    };
    let read = |handle| view_of(lowerer, handle).ok_or_else(invalid);
    let (high, low, first, last) = match (form, operands) {
        (ProductForm::High, &[high, left, right]) => {
            (Some(read(high)?), None, read(left)?, read(right)?)
        }
        (ProductForm::Split, &[high, low, right]) => {
            let high = read(high)?;
            let low = read(low)?;
            if high.slot() == low.slot() {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "multiply destinations must name distinct physical registers",
                ));
            }
            (Some(high), Some(low), implicit_data(high), read(right)?)
        }
        (ProductForm::Accumulator { .. }, &[right]) => {
            let right = read(right)?;
            (
                Some(implicit_data(right)),
                Some(accumulator(right)),
                accumulator(right),
                right,
            )
        }
        (ProductForm::InPlaceSigned, &[left, right]) => {
            (None, Some(read(left)?), read(left)?, read(right)?)
        }
        _ => return Err(invalid()),
    };
    let bits = first.bits();
    let target = if form == ProductForm::High {
        AsmTargetApplicability::Aarch64
    } else {
        AsmTargetApplicability::X86_64
    };
    if (form == ProductForm::High && bits != 64)
        || [high, low, Some(first), Some(last)]
            .into_iter()
            .flatten()
            .any(|view| view.bits() != bits || view.target() != target)
    {
        return Err(invalid());
    }
    let writes_status = matches!(
        form,
        ProductForm::Accumulator { .. } | ProductForm::InPlaceSigned
    );
    if writes_status && flags.snapshot.is_some() {
        return Err(reject(
            lowerer.machine_id,
            source,
            "cannot snapshot partial product status",
        ));
    }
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
        let left_high = bind(upper(left.clone()));
        let right_high = bind(upper(right.clone()));
        let carry = upper(product(left_low.clone(), right_low.clone()));
        let cross = bind(sum(product(left_high.clone(), right_low), carry));
        let middle = sum(product(left_low, right_high.clone()), lower(cross.clone()));
        sum(
            product(left_high, right_high),
            sum(upper(cross), upper(middle)),
        )
    };
    // The signed high word differs from the unsigned one by the other
    // operand for each negative input. All corrections are modulo 2^bits.
    let truncate = |word| if bits == 32 { lower(word) } else { word };
    let difference = |left, right| {
        strict_bin(
            Strict::Subtract,
            Some(Policy::Wrapping),
            left,
            right,
            full,
            source,
        )
    };
    let sign = |word| {
        strict_bin(
            Strict::ShiftRight,
            None,
            word,
            u64_literal(u64::from(bits - 1), source),
            full,
            source,
        )
    };
    let signed = matches!(
        form,
        ProductForm::Accumulator { signed: true } | ProductForm::InPlaceSigned
    );
    let top = if signed {
        let without_left = difference(top, product(sign(left.clone()), right.clone()));
        truncate(difference(without_left, product(sign(right), left)))
    } else {
        top
    };
    let top = bind(top);
    let narrow = |value| cast_word(value, word_type(bits), source);
    if let (Some(destination), Some(bottom)) = (low, bottom) {
        let value = truncate(bottom);
        if writes_status && (flags.chains.live() || flags.zero.is_some()) {
            let extension = if signed {
                truncate(difference(u64_literal(0, source), sign(value.clone())))
            } else {
                u64_literal(0, source)
            };
            let excess = bind(difference(top.clone(), extension));
            word_flags::WordResult {
                bits: 64,
                result: &excess,
                source,
            }
            .publish_product(flags, out);
        }
        out.push(registers.write(destination, narrow(value), source));
    }
    if let Some(destination) = high {
        out.push(registers.write(destination, narrow(top), source));
    }
    Ok(())
}

pub(super) fn accumulator(view: AsmRegisterView) -> AsmRegisterView {
    AsmRegisterView::from_name(if view.bits() == 64 { "rax" } else { "eax" })
        .expect("x86 accumulator")
}

pub(super) fn implicit_data(view: AsmRegisterView) -> AsmRegisterView {
    AsmRegisterView::from_name(if view.bits() == 64 { "rdx" } else { "edx" })
        .expect("x86 data register")
}
