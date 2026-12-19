// Relative additive translation form of `IntegerAffineBound`.
//
// When a witness starts from a reflexive premise `root <= root` on a
// non-literal `root` and walks only additive steps (`Add`, `Subtract`,
// `WrappingAdd`, `WrappingAddBackward`) with a nonzero net displacement, we
// certify `target < root` (negative displacement) or `root < target` (positive
// displacement). Every wrapping step records a headroom guard, and `map`
// requires the caller's provided conjuncts to match the required guards exactly.

// Scope boundary: refuses zero net displacement (`NonProgressingTranslation`),
// any non-translation step such as multiply/divide/shift
// (`StrictBoundNotTranslation`), and missing or extraneous wrapping guards.

// Provenance: unit tests live in `tests.rs`.

use super::{
    CheckedIntegerAffineForm, CheckedIntegerEndpointStep, IntegerAffineBoundConversionError,
    Proposition, ScalarTerm, push_wrapping_evidence,
};

pub(super) fn applies(form: &CheckedIntegerAffineForm, strict: bool, bound: &ScalarTerm) -> bool {
    !strict && bound == form.root() && bound.integer_value().is_none()
}

fn translation(
    form: &CheckedIntegerAffineForm,
) -> Result<(i128, Vec<Proposition>), IntegerAffineBoundConversionError> {
    let mut displacement = 0_i128;
    let mut evidence = Vec::new();
    for step in &form.endpoint_steps {
        displacement = match step {
            CheckedIntegerEndpointStep::Add(literal) => displacement.checked_add(*literal),
            CheckedIntegerEndpointStep::Subtract(literal) => displacement.checked_sub(*literal),
            CheckedIntegerEndpointStep::WrappingAdd { operand, literal } => {
                push_wrapping_evidence(&mut evidence, form.integer_type(), operand, *literal)?;
                displacement.checked_add(*literal)
            }
            CheckedIntegerEndpointStep::WrappingAddBackward { operand, literal } => {
                push_wrapping_evidence(&mut evidence, form.integer_type(), operand, *literal)?;
                displacement.checked_sub(*literal)
            }
            CheckedIntegerEndpointStep::Multiply(_)
            | CheckedIntegerEndpointStep::Divide(_)
            | CheckedIntegerEndpointStep::Remainder(_)
            | CheckedIntegerEndpointStep::ShiftLeft(_)
            | CheckedIntegerEndpointStep::ShiftRight(_)
            | CheckedIntegerEndpointStep::SaturatingAdd(_)
            | CheckedIntegerEndpointStep::BitwiseAndMask(_)
            | CheckedIntegerEndpointStep::BitwiseOrLiteralImage(_)
            | CheckedIntegerEndpointStep::CorrelatedAdd { .. }
            | CheckedIntegerEndpointStep::CorrelatedSubtractLower
            | CheckedIntegerEndpointStep::CorrelatedSubtractUpper
            | CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract
            | CheckedIntegerEndpointStep::CorrelatedUnsignedRemainder
            | CheckedIntegerEndpointStep::CorrelatedSignedRemainder { .. }
            | CheckedIntegerEndpointStep::RemainderWithinDividend { .. }
            | CheckedIntegerEndpointStep::QuotientAtMostDividend { .. }
            | CheckedIntegerEndpointStep::MultipleRemainder { .. }
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum => {
                return Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation);
            }
        }
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
    }
    if displacement == 0 {
        return Err(IntegerAffineBoundConversionError::NonProgressingTranslation);
    }
    Ok((displacement, evidence))
}

pub(super) fn evidence(
    form: &CheckedIntegerAffineForm,
) -> Result<Vec<Proposition>, IntegerAffineBoundConversionError> {
    translation(form).map(|(_, evidence)| evidence)
}

pub(super) fn map(
    form: &CheckedIntegerAffineForm,
    provided: &[Proposition],
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let (displacement, mut required) = translation(form)?;
    for member in provided {
        let Some(position) = required.iter().position(|required| required == member) else {
            return Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected);
        };
        required.swap_remove(position);
    }
    if !required.is_empty() {
        return Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing);
    }
    Ok(if displacement < 0 {
        Proposition::LessThan(form.target().clone(), form.root().clone())
    } else {
        Proposition::LessThan(form.root().clone(), form.target().clone())
    })
}

#[cfg(test)]
mod tests;
