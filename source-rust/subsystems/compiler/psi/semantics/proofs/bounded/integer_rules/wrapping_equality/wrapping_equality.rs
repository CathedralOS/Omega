// Modular equality and equality-implication decider for fixed-width wrapping
// integer expressions over Z/2^N Z.
//
// `equal` projects two same-carrier fixed-width (non-address) `ScalarTerm`s
// into `IntegerMathTerm`s under explicit node (`MAXIMUM_NODES = 8,192`) and
// depth (`MAXIMUM_DEPTH = 128`) budgets, then asks `open_terms::compare_modulo`
// whether their polynomial normal forms agree modulo `2^bits`. `implies` checks
// `(a == b) => (c == d)` by testing whether `a - b` equals `c - d` or
// `-(c - d)` modulo `2^bits`, since negating zero preserves zero without ever
// dividing by non-units.

// Scope boundary: decides only equality and equality-to-equality implications
// on a single fixed-width non-address integer carrier. Order relations (`<`,
// `<=`), saturating operations, mixed-width terms, and exact-outer terms are
// refused; exact `+`/`-`/`*` subterms project only when nested inside a
// wrapping operation (`under_wrapping == true`), because an outer wrapping
// operation already reduces its exact inner value modulo `2^bits`.

// Provenance: unit tests live in `tests.rs`.

use semantic_vocabulary::{IntegerMathTerm, IntegerType, ScalarTerm, ScalarType};

use super::{closed_integer::ClosedIntegerEvaluationError, open_terms};

const MAXIMUM_NODES: usize = 8_192;
const MAXIMUM_DEPTH: usize = 128;

pub(crate) fn equal(
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<bool, ClosedIntegerEvaluationError> {
    let Some(carrier) = left.scalar_type().as_integer() else {
        return Ok(false);
    };
    let Some(bits) = carrier.bits() else {
        return Ok(false);
    };
    if carrier.is_address() || right.scalar_type() != ScalarType::Integer(carrier) {
        return Ok(false);
    }
    let mut remaining = MAXIMUM_NODES;
    let Some(left) = project(left, carrier, &mut remaining, 0)? else {
        return Ok(false);
    };
    let Some(right) = project(right, carrier, &mut remaining, 0)? else {
        return Ok(false);
    };
    open_terms::compare_modulo(&left, &right, bits, false)
}

/// On the same word carrier, equality is equivalent to a zero modular
/// difference. A premise also proves a conclusion with the opposite
/// difference because negating zero preserves zero at every width.
pub(crate) fn implies(
    premise: &semantic_vocabulary::Proposition,
    conclusion: &semantic_vocabulary::Proposition,
) -> Result<bool, ClosedIntegerEvaluationError> {
    let (Some((premise_left, premise_right)), Some((goal_left, goal_right))) =
        (premise.as_equal(), conclusion.as_equal())
    else {
        return Ok(false);
    };
    let Some(carrier) = premise_left.scalar_type().as_integer() else {
        return Ok(false);
    };
    let Some(bits) = carrier.bits() else {
        return Ok(false);
    };
    let expected_type = ScalarType::Integer(carrier);
    if carrier.is_address()
        || premise_right.scalar_type() != expected_type
        || goal_left.scalar_type() != expected_type
        || goal_right.scalar_type() != expected_type
    {
        return Ok(false);
    }
    let mut remaining = MAXIMUM_NODES;
    let mut operand = |term| project(term, carrier, &mut remaining, 0);
    let (Some(premise_left), Some(premise_right), Some(goal_left), Some(goal_right)) = (
        operand(premise_left)?,
        operand(premise_right)?,
        operand(goal_left)?,
        operand(goal_right)?,
    ) else {
        return Ok(false);
    };
    let difference = IntegerMathTerm::Subtract(Box::new(premise_left), Box::new(premise_right));
    let goal = IntegerMathTerm::Subtract(Box::new(goal_left), Box::new(goal_right));
    open_terms::compare_modulo(&difference, &goal, bits, true)
}

fn project(
    term: &ScalarTerm,
    carrier: IntegerType,
    remaining: &mut usize,
    depth: usize,
) -> Result<Option<IntegerMathTerm>, ClosedIntegerEvaluationError> {
    project_with_context(term, carrier, remaining, depth, false)
}

fn project_with_context(
    term: &ScalarTerm,
    carrier: IntegerType,
    remaining: &mut usize,
    depth: usize,
    under_wrapping: bool,
) -> Result<Option<IntegerMathTerm>, ClosedIntegerEvaluationError> {
    if depth >= MAXIMUM_DEPTH || *remaining == 0 {
        return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
    }
    *remaining -= 1;
    if term.scalar_type() != ScalarType::Integer(carrier) {
        return Ok(None);
    }
    let (left, right) = match term {
        ScalarTerm::Value { id, .. } => {
            return Ok(Some(IntegerMathTerm::MathValue {
                source_type: carrier,
                value: *id,
            }));
        }
        ScalarTerm::Integer { value, .. } if carrier.admits(*value) => {
            return Ok(Some(IntegerMathTerm::literal(*value)));
        }
        ScalarTerm::IntegerBitwiseNot { operand, .. } => {
            // Complement flips every bit, so x + ~x is the all-ones
            // residue for both signed and unsigned interpretations.
            // We reset `under_wrapping` to `false` so an exact arithmetic term
            // directly under `~` is not silently treated as modular.
            return Ok(
                project_with_context(operand, carrier, remaining, depth + 1, false)?.map(
                    |operand| {
                        IntegerMathTerm::Subtract(
                            Box::new(IntegerMathTerm::literal(
                                semantic_vocabulary::IntegerValue::Signed(-1),
                            )),
                            Box::new(operand),
                        )
                    },
                ),
            );
        }
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } if *scalar_type == carrier => (left, right),
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } if under_wrapping && *scalar_type == carrier => (left, right),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
    };
    let Some(left) = project_with_context(left, carrier, remaining, depth + 1, true)? else {
        return Ok(None);
    };
    let Some(right) = project_with_context(right, carrier, remaining, depth + 1, true)? else {
        return Ok(None);
    };
    let (left, right) = (Box::new(left), Box::new(right));
    Ok(Some(match term {
        ScalarTerm::WrappingIntegerAdd { .. } | ScalarTerm::ExactIntegerAdd { .. } => {
            IntegerMathTerm::Add(left, right)
        }
        ScalarTerm::WrappingIntegerSubtract { .. } | ScalarTerm::ExactIntegerSubtract { .. } => {
            IntegerMathTerm::Subtract(left, right)
        }
        ScalarTerm::WrappingIntegerMultiply { .. } | ScalarTerm::ExactIntegerMultiply { .. } => {
            IntegerMathTerm::Multiply(left, right)
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => unreachable!("projected wrapping ring operation"),
    }))
}

#[cfg(test)]
mod tests;
