// Exact lifting and lowering between fixed-carrier integer relations and mathematical-integer (`IntegerMathTerm`) relations.

use semantic_vocabulary::{
    IntegerCarrier, IntegerMathTerm, IntegerType, Proposition, ScalarTerm, ScalarType,
};

pub fn lift_fixed_integer_relation(proposition: &Proposition) -> Option<Proposition> {
    let (kind, left, right) = match proposition {
        Proposition::Equal(left, right) => (0, left, right),
        Proposition::LessThan(left, right) => (1, left, right),
        Proposition::LessOrEqual(left, right) => (2, left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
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
    let value = match term {
        IntegerMathTerm::IntegerLiteral(literal) => {
            if let Some(compact) = literal.as_integer_value(integer) {
                return ScalarTerm::integer(integer, compact).ok();
            }
            crate::big_integer_literal(*literal)
        }
        IntegerMathTerm::Embed(term)
            if matches!(
                term.as_ref(),
                semantic_vocabulary::scalar_integer_literal!()
            ) =>
        {
            term.integer_big()?.1
        }
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => return None,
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
    let (kind, left, right) = match proposition {
        Proposition::IntegerMathEqual(left, right) => (0, left, right),
        Proposition::IntegerMathLessThan(left, right) => (1, left, right),
        Proposition::IntegerMathLessOrEqual(left, right) => (2, left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return None,
    };
    crate::check_predicate_evaluation_size([proposition]).ok()?;
    let source_type = [left, right]
        .into_iter()
        .find_map(|term| match term {
            IntegerMathTerm::MathValue { source_type, .. } => Some(*source_type),
            IntegerMathTerm::Embed(term) => match term.scalar_type() {
                ScalarType::Integer(integer) if exact_ring_carrier(&integer) => Some(integer),
                ScalarType::BooleanBits(_)
                | ScalarType::Integer(_)
                | ScalarType::IeeeFloat(_)
                | ScalarType::Callable(_) => None,
            },
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        })
        .or(premise_carrier)?;
    let lower = |term: &IntegerMathTerm| match term {
        IntegerMathTerm::MathValue {
            source_type: actual,
            value,
        } if *actual == source_type => {
            Some(ScalarTerm::value(*value, ScalarType::Integer(source_type)))
        }
        IntegerMathTerm::IntegerLiteral(literal) => {
            ScalarTerm::integer(source_type, literal.as_integer_value(source_type)?).ok()
        }
        IntegerMathTerm::Embed(term)
            if exact_ring_carrier(&source_type)
                && term.scalar_type() == ScalarType::Integer(source_type) =>
        {
            Some(term.as_ref().clone())
        }
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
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
fn fixed_relation_tag(proposition: &Proposition) -> Option<u8> {
    match proposition {
        Proposition::Equal(..) => Some(0),
        Proposition::LessThan(..) => Some(1),
        Proposition::LessOrEqual(..) => Some(2),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn math_relation_tag(proposition: &Proposition) -> Option<u8> {
    match proposition {
        Proposition::IntegerMathEqual(..) => Some(0),
        Proposition::IntegerMathLessThan(..) => Some(1),
        Proposition::IntegerMathLessOrEqual(..) => Some(2),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

pub(crate) fn propositions_match_under_integer_math_normalization(
    retained: &Proposition,
    requested: &Proposition,
) -> bool {
    if retained == requested {
        return true;
    }
    if let (Some(rk), Some(qk)) = (fixed_relation_tag(retained), math_relation_tag(requested)) {
        return rk == qk && lift_fixed_integer_relation(retained).as_ref() == Some(requested);
    }
    if let (Some(rk), Some(qk)) = (math_relation_tag(retained), fixed_relation_tag(requested)) {
        return rk == qk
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
    Some(match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(source_type),
        } => IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *id,
        },
        ScalarTerm::Integer { value, .. } => IntegerMathTerm::literal(*value),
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
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => IntegerMathTerm::Embed(Box::new(term.clone())),
    })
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
    let (left, right) = match proposition {
        semantic_vocabulary::ordered_comparison_operands!(left, right) => (left, right),
        semantic_vocabulary::Proposition::Truth
        | semantic_vocabulary::Proposition::Falsehood
        | semantic_vocabulary::Proposition::Atom(_)
        | semantic_vocabulary::Proposition::CpuSupports(_)
        | semantic_vocabulary::Proposition::IntegerMathEqual(..)
        | semantic_vocabulary::Proposition::IntegerMathLessThan(..)
        | semantic_vocabulary::Proposition::IntegerMathLessOrEqual(..)
        | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
        | semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
        | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
        | semantic_vocabulary::Proposition::Conjunction(_)
        | semantic_vocabulary::Proposition::Disjunction(_)
        | semantic_vocabulary::Proposition::Implication { .. }
        | semantic_vocabulary::Proposition::ContentConservation(_)
        | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
        | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
        | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
        | semantic_vocabulary::Proposition::DeclarationIdentity(_)
        | semantic_vocabulary::Proposition::IsMere(_)
        | semantic_vocabulary::Proposition::Squash(_)
        | semantic_vocabulary::Proposition::Boxed(_)
        | semantic_vocabulary::Proposition::Universal { .. }
        | semantic_vocabulary::Proposition::PortWritten { .. }
        | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => return None,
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
    match term {
        // Total widening changes the carrier, but preserves the integer.
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand,
        } if exact_ring_carrier(source_type)
            && exact_ring_carrier(target_type)
            && source_type != target_type
            && source_type.can_widen_to(*target_type)
            && operand.scalar_type() == ScalarType::Integer(*source_type) =>
        {
            lift_exact_integer_term_inner(operand, allow_applications)
        }
        // An exact cast completes only when its operand is representable in
        // `target_type` (Terminal semantics owes that range check at the
        // operation or clause formation site), so when it completes it
        // preserves the mathematical integer, just as exact arithmetic does.
        // That holds between a count and an address too: the conversion
        // changes the carrier and never the integer.
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } if exact_cast_carrier(source_type)
            && exact_cast_carrier(target_type)
            && source_type != target_type
            && source_type.can_exact_cast_to(*target_type)
            && operand.scalar_type() == ScalarType::Integer(*source_type) =>
        {
            lift_exact_integer_term_inner(operand, allow_applications)
        }
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } if left
            .scalar_type()
            .as_integer()
            .zip(right.scalar_type().as_integer())
            .is_some_and(|(left, right)| scalar_type.admits_exact_add_operands(left, right)) =>
        {
            Some(IntegerMathTerm::Add(
                Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
                Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
            ))
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } if left
            .scalar_type()
            .as_integer()
            .zip(right.scalar_type().as_integer())
            .is_some_and(|(left, right)| {
                scalar_type.admits_exact_subtract_operands(left, right)
            }) =>
        {
            Some(IntegerMathTerm::Subtract(
                Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
                Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
            ))
        }
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } if exact_ring_carrier(scalar_type) => Some(IntegerMathTerm::Multiply(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        )),
        // An exact left shift completes only when `value * 2^count` is
        // representable and the count lies below the width (Terminal
        // semantics owes exactly that, over this same mathematical
        // term), so the value it produces is that term, as an exact
        // product's is its mathematical product.
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } if value_type.carrier() == IntegerCarrier::Fixed
            && count_type.carrier() == IntegerCarrier::Fixed
            && !value_type.is_address()
            && !count_type.is_address() =>
        {
            Some(IntegerMathTerm::ShiftLeft {
                value: Box::new(lift_exact_integer_term_inner(value, allow_applications)?),
                count: Box::new(lift_exact_integer_term_inner(count, allow_applications)?),
            })
        }
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } if exact_ring_carrier(scalar_type) => Some(IntegerMathTerm::Quotient(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        )),
        ScalarTerm::ExactIntegerRemainder {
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
        } if exact_ring_carrier(scalar_type) => Some(IntegerMathTerm::Remainder(
            Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
            Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
        )),
        // Unsigned wrapping/saturating division matches exact mathematical quotient whenever
        // the divisor is non-zero; signed division is excluded because `MIN / -1` overflows.
        ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } if exact_ring_carrier(scalar_type)
            && scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned =>
        {
            Some(IntegerMathTerm::Quotient(
                Box::new(lift_exact_integer_term_inner(left, allow_applications)?),
                Box::new(lift_exact_integer_term_inner(right, allow_applications)?),
            ))
        }
        ScalarTerm::Value { .. } | ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. } => {
            let integer = term.scalar_type().as_integer()?;
            (exact_ring_carrier(&integer) || integer.is_address())
                .then(|| IntegerMathTerm::embed(term.clone()))
                .flatten()
        }
        ScalarTerm::Application { .. } if allow_applications => {
            let integer = term.scalar_type().as_integer()?;
            (exact_ring_carrier(&integer) || integer.is_address())
                .then(|| IntegerMathTerm::embed(term.clone()))
                .flatten()
        }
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
        | ScalarTerm::IntegerBitwiseNot { .. }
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
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

pub fn lift_exact_integer_order(proposition: &Proposition) -> Option<Proposition> {
    let (left, right) = lift_exact_integer_relation(proposition)?;
    proposition.validate().ok()?;
    match proposition {
        Proposition::LessThan(..) => Some(Proposition::IntegerMathLessThan(left, right)),
        Proposition::LessOrEqual(..) => Some(Proposition::IntegerMathLessOrEqual(left, right)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

#[cfg(test)]
mod tests;
