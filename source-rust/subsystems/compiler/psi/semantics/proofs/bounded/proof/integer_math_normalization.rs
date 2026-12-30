// Exact lifting and lowering between fixed-carrier integer relations and mathematical-integer (`IntegerMathTerm`) relations.

use semantic_vocabulary::{
    IntegerCarrier, IntegerMathTerm, IntegerType, Proposition, ScalarTerm, ScalarType,
};

fn fixed_relation_parts(proposition: &Proposition) -> Option<(u8, &ScalarTerm, &ScalarTerm)> {
    if let Proposition::Equal(left, right) = proposition {
        Some((0, left, right))
    } else if let Proposition::LessThan(left, right) = proposition {
        Some((1, left, right))
    } else if let Proposition::LessOrEqual(left, right) = proposition {
        Some((2, left, right))
    } else {
        None
    }
}

fn math_relation_parts(
    proposition: &Proposition,
) -> Option<(u8, &IntegerMathTerm, &IntegerMathTerm)> {
    if let Proposition::IntegerMathEqual(left, right) = proposition {
        Some((0, left, right))
    } else if let Proposition::IntegerMathLessThan(left, right) = proposition {
        Some((1, left, right))
    } else if let Proposition::IntegerMathLessOrEqual(left, right) = proposition {
        Some((2, left, right))
    } else {
        None
    }
}

pub fn lift_fixed_integer_relation(proposition: &Proposition) -> Option<Proposition> {
    let (kind, left, right) = fixed_relation_parts(proposition)?;
    crate::check_predicate_evaluation_size([proposition]).ok()?;
    let mut left = lift_fixed_integer_term(left)?;
    let mut right = lift_fixed_integer_term(right)?;
    Some(match kind {
        0 => {
            if left > right {
                std::mem::swap(&mut left, &mut right);
            }
            Proposition::IntegerMathEqual(left, right)
        }
        1 => Proposition::IntegerMathLessThan(left, right),
        _ => Proposition::IntegerMathLessOrEqual(left, right),
    })
}

/// Spell a mathematical literal in an integer carrier, checking that it fits.
/// Wide literals are embedded scalar terms, while compact ones have a math atom.
pub fn lower_integer_math_literal(
    term: &IntegerMathTerm,
    integer: IntegerType,
) -> Option<ScalarTerm> {
    let value = if let IntegerMathTerm::IntegerLiteral(literal) = term {
        if let Some(compact) = literal.as_integer_value(integer) {
            return ScalarTerm::integer(integer, compact).ok();
        }
        crate::big_integer_literal(*literal)
    } else if let IntegerMathTerm::Embed(inner) = term
        && matches!(
            inner.as_ref(),
            semantic_vocabulary::scalar_integer_literal!()
        )
    {
        inner.integer_big()?.1
    } else {
        return None;
    };
    ScalarTerm::integer_literal(integer, value).ok()
}

pub fn lower_integer_math_relation(proposition: &Proposition) -> Option<Proposition> {
    lower_integer_math_relation_with_carrier(proposition, None)
}

pub(super) fn lower_integer_math_relation_with_carrier(
    proposition: &Proposition,
    premise_carrier: Option<IntegerType>,
) -> Option<Proposition> {
    let (kind, left, right) = math_relation_parts(proposition)?;
    crate::check_predicate_evaluation_size([proposition]).ok()?;
    let source_type = [left, right]
        .into_iter()
        .find_map(|term| {
            if let IntegerMathTerm::MathValue { source_type, .. } = term {
                Some(*source_type)
            } else if let IntegerMathTerm::Embed(inner) = term
                && let ScalarType::Integer(integer) = inner.scalar_type()
                && exact_ring_carrier(&integer)
            {
                Some(integer)
            } else {
                None
            }
        })
        .or(premise_carrier)?;
    let lower = |term: &IntegerMathTerm| {
        if let IntegerMathTerm::MathValue {
            source_type: actual,
            value,
        } = term
            && *actual == source_type
        {
            Some(ScalarTerm::value(*value, ScalarType::Integer(source_type)))
        } else if let IntegerMathTerm::IntegerLiteral(literal) = term {
            ScalarTerm::integer(source_type, literal.as_integer_value(source_type)?).ok()
        } else if let IntegerMathTerm::Embed(inner) = term
            && exact_ring_carrier(&source_type)
            && inner.scalar_type() == ScalarType::Integer(source_type)
        {
            Some(inner.as_ref().clone())
        } else {
            None
        }
    };
    let left = lower(left)?;
    let right = lower(right)?;
    Some(match kind {
        0 => Proposition::Equal(left, right),
        1 => Proposition::LessThan(left, right),
        _ => Proposition::LessOrEqual(left, right),
    })
}

/// Whether a cited premise and the relation a proof step claims from it are
/// the same integer relation, spelled once over fixed carriers and once over
/// mathematical integers. Lifting a fixed relation is exact, so it decides
/// both directions. Lowering the cited math relation is not enough on its own:
/// a relation between two bare literals, such as `160 <= 0` derived under the
/// impossible case `224 == 0`, names no carrier to lower into, and only the
/// claimed `u8` relation does.
pub(crate) fn propositions_match_under_integer_math_normalization(
    retained: &Proposition,
    requested: &Proposition,
) -> bool {
    if retained == requested {
        return true;
    }
    if let (Some((retained_kind, ..)), Some((requested_kind, ..))) = (
        fixed_relation_parts(retained),
        math_relation_parts(requested),
    ) {
        return retained_kind == requested_kind
            && lift_fixed_integer_relation(retained).as_ref() == Some(requested);
    }
    if let (Some((retained_kind, ..)), Some((requested_kind, ..))) = (
        math_relation_parts(retained),
        fixed_relation_parts(requested),
    ) {
        return retained_kind == requested_kind
            && (lift_fixed_integer_relation(requested).as_ref() == Some(retained)
                || lower_integer_math_relation(retained).as_ref() == Some(requested));
    }
    false
}

fn lift_fixed_integer_term(term: &ScalarTerm) -> Option<IntegerMathTerm> {
    let integer = term.scalar_type().as_integer()?;
    if !exact_ring_carrier(&integer) {
        return None;
    }
    Some(
        if let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(source_type),
        } = term
        {
            IntegerMathTerm::MathValue {
                source_type: *source_type,
                value: *id,
            }
        } else if let ScalarTerm::Integer { value, .. } = term {
            IntegerMathTerm::literal(*value)
        } else {
            IntegerMathTerm::Embed(Box::new(term.clone()))
        },
    )
}

fn exact_ring_carrier(scalar_type: &IntegerType) -> bool {
    scalar_type.is_computational()
}

/// The carriers an exact cast converts between: a computational integer, or
/// an address. `can_exact_cast_to` then decides which pairs convert.
fn exact_cast_carrier(scalar_type: &IntegerType) -> bool {
    scalar_type.is_computational() || scalar_type.is_address()
}

pub(crate) fn lift_exact_integer_relation(
    proposition: &Proposition,
) -> Option<(IntegerMathTerm, IntegerMathTerm)> {
    let semantic_vocabulary::ordered_comparison_operands!(left, right) = proposition else {
        return None;
    };
    crate::check_predicate_evaluation_size([proposition]).ok()?;
    Some((
        lift_exact_integer_term(left)?,
        lift_exact_integer_term(right)?,
    ))
}

pub(crate) fn lift_exact_integer_term(term: &ScalarTerm) -> Option<IntegerMathTerm> {
    lift_exact_integer_term_inner(term, false)
}

pub(crate) fn lift_exact_integer_term_with_applications(
    term: &ScalarTerm,
) -> Option<IntegerMathTerm> {
    lift_exact_integer_term_inner(term, true)
}

fn lift_exact_integer_term_inner(
    term: &ScalarTerm,
    allow_applications: bool,
) -> Option<IntegerMathTerm> {
    // Total widening changes the carrier, but preserves the integer.
    if let ScalarTerm::IntegerWiden {
        source_type,
        target_type,
        operand,
    } = term
        && exact_ring_carrier(source_type)
        && exact_ring_carrier(target_type)
        && source_type != target_type
        && source_type.can_widen_to(*target_type)
        && operand.scalar_type() == ScalarType::Integer(*source_type)
    {
        return lift_exact_integer_term_inner(operand, allow_applications);
    }
    // An exact cast completes only when its operand is representable in
    // `target_type` (Terminal semantics owes that range check at the
    // operation or clause formation site), so when it completes it
    // preserves the mathematical integer, just as exact arithmetic does.
    // That holds between a count and an address too: the conversion
    // changes the carrier and never the integer.
    if let ScalarTerm::IntegerExactCast {
        source_type,
        target_type,
        operand,
    } = term
        && exact_cast_carrier(source_type)
        && exact_cast_carrier(target_type)
        && source_type != target_type
        && source_type.can_exact_cast_to(*target_type)
        && operand.scalar_type() == ScalarType::Integer(*source_type)
    {
        return lift_exact_integer_term_inner(operand, allow_applications);
    }
    if let ScalarTerm::ExactIntegerAdd {
        scalar_type,
        left,
        right,
    } = term
        && left
            .scalar_type()
            .as_integer()
            .zip(right.scalar_type().as_integer())
            .is_some_and(|(left, right)| scalar_type.admits_exact_add_operands(left, right))
    {
        return Some(IntegerMathTerm::Add(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    if let ScalarTerm::ExactIntegerSubtract {
        scalar_type,
        left,
        right,
    } = term
        && left
            .scalar_type()
            .as_integer()
            .zip(right.scalar_type().as_integer())
            .is_some_and(|(left, right)| scalar_type.admits_exact_subtract_operands(left, right))
    {
        return Some(IntegerMathTerm::Subtract(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    if let ScalarTerm::ExactIntegerMultiply {
        scalar_type,
        left,
        right,
    } = term
        && exact_ring_carrier(scalar_type)
    {
        return Some(IntegerMathTerm::Multiply(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    // An exact left shift completes only when `value * 2^count` is
    // representable and the count lies below the width (Terminal
    // semantics owes exactly that, over this same mathematical
    // term), so the value it produces is that term, as an exact
    // product's is its mathematical product.
    if let ScalarTerm::ExactIntegerShiftLeft {
        value_type,
        count_type,
        value,
        count,
    } = term
        && value_type.carrier() == IntegerCarrier::Fixed
        && count_type.carrier() == IntegerCarrier::Fixed
        && !value_type.is_address()
        && !count_type.is_address()
    {
        return Some(IntegerMathTerm::ShiftLeft {
            value: Box::new(lift_exact_integer_term_inner(value, allow_applications)?),
            count: Box::new(lift_exact_integer_term_inner(count, allow_applications)?),
        });
    }
    // Unsigned wrapping/saturating division matches exact mathematical quotient whenever
    // the divisor is non-zero; signed division is excluded because `MIN / -1` overflows.
    if let ScalarTerm::ExactIntegerDivide {
        scalar_type,
        left,
        right,
    } = term
        && exact_ring_carrier(scalar_type)
    {
        return Some(IntegerMathTerm::Quotient(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    if let ScalarTerm::WrappingIntegerDivide {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::SaturatingIntegerDivide {
        scalar_type,
        left,
        right,
    } = term
        && exact_ring_carrier(scalar_type)
        && scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
    {
        return Some(IntegerMathTerm::Quotient(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    if let ScalarTerm::ExactIntegerRemainder {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::WrappingIntegerRemainder {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::SaturatingIntegerRemainder {
        scalar_type,
        left,
        right,
    } = term
        && exact_ring_carrier(scalar_type)
    {
        return Some(IntegerMathTerm::Remainder(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        ));
    }
    if matches!(
        term,
        ScalarTerm::Value { .. } | ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. }
    ) || (allow_applications
        && matches!(
            term,
            ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }
        ))
    {
        let integer = term.scalar_type().as_integer()?;
        return (exact_ring_carrier(&integer) || integer.is_address())
            .then(|| IntegerMathTerm::embed(term.clone()))
            .flatten();
    }
    None
}

pub fn lift_exact_integer_order(proposition: &Proposition) -> Option<Proposition> {
    let (left, right) = lift_exact_integer_relation(proposition)?;
    proposition.validate().ok()?;
    if matches!(proposition, Proposition::LessThan(..)) {
        Some(Proposition::IntegerMathLessThan(left, right))
    } else if matches!(proposition, Proposition::LessOrEqual(..)) {
        Some(Proposition::IntegerMathLessOrEqual(left, right))
    } else {
        None
    }
}

#[cfg(test)]
mod tests;
