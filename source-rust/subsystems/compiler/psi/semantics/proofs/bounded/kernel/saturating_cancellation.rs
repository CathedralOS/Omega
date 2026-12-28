// Guarded non-clamping cancellation for unsigned fixed-width saturating arithmetic in the primitive kernel.

use semantic_vocabulary::{
    IntegerCarrier, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition,
    ScalarTerm, ScalarType,
};

pub(crate) fn establishes(premise: &Proposition, conclusion: &Proposition) -> bool {
    // When either cancellation identity proves `left == right`, it equally proves
    // `left <= right` (and `right <= left` by the symmetric checks below).
    let (left, right) = match conclusion {
        Proposition::Equal(left, right) | Proposition::LessOrEqual(left, right) => (left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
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
        | Proposition::ModelSpecificWritten { .. } => return false,
    };
    let mut conjuncts = Vec::new();
    collect_conjuncts(premise, &mut conjuncts);

    matches_subtract_then_add(left, right, &conjuncts)
        || matches_subtract_then_add(right, left, &conjuncts)
        || matches_add_then_subtract(left, right, &conjuncts)
        || matches_add_then_subtract(right, left, &conjuncts)
}

fn collect_conjuncts<'a>(proposition: &'a Proposition, out: &mut Vec<&'a Proposition>) {
    match proposition {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_conjuncts(part, out);
            }
        }
        other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Disjunction(_)
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => out.push(other),
    }
}

fn is_unsigned_fixed_carrier(carrier: IntegerType) -> bool {
    carrier.sign() == IntegerSign::Unsigned
        && carrier.carrier() == IntegerCarrier::Fixed
        && carrier.bits().is_some()
}

fn term_in_unsigned_carrier_range(term: &ScalarTerm, carrier: IntegerType) -> bool {
    match term {
        ScalarTerm::Value { scalar_type, .. } | ScalarTerm::StructuralRead { scalar_type, .. } => {
            *scalar_type == ScalarType::Integer(carrier)
        }
        ScalarTerm::Integer { scalar_type, value } => {
            *scalar_type == carrier && carrier.admits(*value)
        }
        // `SaturatingIntegerSubtract` is intentionally omitted here: unsigned saturating
        // subtraction clamps at 0 but not at `max`, so an unguarded upper operand (e.g.
        // `ExactIntegerAdd(x, 10) -| 0`) can exceed `max` and must prove its bounds in
        // `has_unsigned_range`.
        ScalarTerm::SaturatingIntegerAdd { scalar_type, .. }
        | ScalarTerm::SaturatingIntegerMultiply { scalar_type, .. }
        | ScalarTerm::WrappingIntegerAdd { scalar_type, .. }
        | ScalarTerm::WrappingIntegerSubtract { scalar_type, .. }
        | ScalarTerm::WrappingIntegerMultiply { scalar_type, .. } => *scalar_type == carrier,
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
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
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

fn has_unsigned_range(term: &ScalarTerm, carrier: IntegerType, conjuncts: &[&Proposition]) -> bool {
    if term_in_unsigned_carrier_range(term, carrier) {
        return true;
    }
    let Some(math_term) = IntegerMathTerm::embed(term.clone()) else {
        return false;
    };
    let zero_math = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
    let Ok(zero_scalar) = ScalarTerm::integer(carrier, IntegerValue::Unsigned(0)) else {
        return false;
    };
    let Some(max_value) = carrier.maximum_value() else {
        return false;
    };
    let max_math = IntegerMathTerm::literal(max_value);
    let Ok(max_scalar) = ScalarTerm::integer(carrier, max_value) else {
        return false;
    };
    let has_lower = conjuncts.iter().any(|conjunct| match conjunct {
        Proposition::LessOrEqual(left, right) => left == &zero_scalar && right == term,
        Proposition::IntegerMathLessOrEqual(left, right) => {
            left == &zero_math && right == &math_term
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    });
    let has_upper = conjuncts.iter().any(|conjunct| match conjunct {
        Proposition::LessOrEqual(left, right) => left == term && right == &max_scalar,
        Proposition::IntegerMathLessOrEqual(left, right) => {
            left == &math_term && right == &max_math
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    });
    has_lower && has_upper
}

fn has_less_or_equal(
    left_term: &ScalarTerm,
    right_term: &ScalarTerm,
    conjuncts: &[&Proposition],
) -> bool {
    let math_pair =
        IntegerMathTerm::embed(left_term.clone()).zip(IntegerMathTerm::embed(right_term.clone()));
    conjuncts.iter().any(|conjunct| match conjunct {
        Proposition::LessOrEqual(left, right) => left == left_term && right == right_term,
        Proposition::IntegerMathLessOrEqual(left, right) => math_pair
            .as_ref()
            .is_some_and(|(math_left, math_right)| left == math_left && right == math_right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    })
}

fn has_sum_at_most_carrier_max(
    first: &ScalarTerm,
    second: &ScalarTerm,
    carrier: IntegerType,
    conjuncts: &[&Proposition],
) -> bool {
    let Some(math_first) = IntegerMathTerm::embed(first.clone()) else {
        return false;
    };
    let Some(math_second) = IntegerMathTerm::embed(second.clone()) else {
        return false;
    };
    let Some(max_value) = carrier.maximum_value() else {
        return false;
    };
    let max_literal = IntegerMathTerm::literal(max_value);
    let max_carrier = IntegerMathTerm::carrier_maximum(carrier);

    conjuncts.iter().any(|conjunct| {
        let Proposition::IntegerMathLessOrEqual(sum, limit) = conjunct else {
            return false;
        };
        if limit != &max_literal
            && !max_carrier
                .as_ref()
                .is_some_and(|carrier_max| limit == carrier_max)
        {
            return false;
        }
        let IntegerMathTerm::Add(sum_left, sum_right) = sum else {
            return false;
        };
        (sum_left.as_ref() == &math_first && sum_right.as_ref() == &math_second)
            || (sum_left.as_ref() == &math_second && sum_right.as_ref() == &math_first)
    })
}

// Matches `(a -| b) +| b == a` (or commuted `b +| (a -| b) == a`), which holds without
// clamping over `[0, max]` whenever `b <= a` and both operands lie in `[0, max]`.
fn matches_subtract_then_add(
    expression: &ScalarTerm,
    target: &ScalarTerm,
    conjuncts: &[&Proposition],
) -> bool {
    let ScalarTerm::SaturatingIntegerAdd {
        scalar_type: carrier,
        left,
        right,
    } = expression
    else {
        return false;
    };
    if !is_unsigned_fixed_carrier(*carrier) {
        return false;
    }

    let extract = |sub: &ScalarTerm, sibling: &ScalarTerm| -> bool {
        let ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: inner_carrier,
            left: inner_left,
            right: inner_right,
        } = sub
        else {
            return false;
        };
        inner_carrier == carrier && inner_left.as_ref() == target && inner_right.as_ref() == sibling
    };

    let subtrahend = if extract(left, right) {
        right.as_ref()
    } else if extract(right, left) {
        left.as_ref()
    } else {
        return false;
    };

    has_unsigned_range(target, *carrier, conjuncts)
        && has_unsigned_range(subtrahend, *carrier, conjuncts)
        && has_less_or_equal(subtrahend, target, conjuncts)
}

// Matches `(a +| b) -| b == a` (or commuted `(b +| a) -| b == a`), which holds without
// clamping over `[0, max]` whenever `a + b <= max` and both operands lie in `[0, max]`.
fn matches_add_then_subtract(
    expression: &ScalarTerm,
    target: &ScalarTerm,
    conjuncts: &[&Proposition],
) -> bool {
    let ScalarTerm::SaturatingIntegerSubtract {
        scalar_type: carrier,
        left,
        right,
    } = expression
    else {
        return false;
    };
    if !is_unsigned_fixed_carrier(*carrier) {
        return false;
    }
    let ScalarTerm::SaturatingIntegerAdd {
        scalar_type: inner_carrier,
        left: inner_left,
        right: inner_right,
    } = left.as_ref()
    else {
        return false;
    };
    if inner_carrier != carrier {
        return false;
    }
    let addend = right.as_ref();
    let matches_operands = (inner_left.as_ref() == target && inner_right.as_ref() == addend)
        || (inner_right.as_ref() == target && inner_left.as_ref() == addend);
    if !matches_operands {
        return false;
    }

    has_unsigned_range(target, *carrier, conjuncts)
        && has_unsigned_range(addend, *carrier, conjuncts)
        && has_sum_at_most_carrier_max(target, addend, *carrier, conjuncts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PrimitiveJudgment, decide_primitive};
    use semantic_vocabulary::{PropositionContext, ValueId};

    fn unsigned_var(raw: u64, bits: u16) -> ScalarTerm {
        let carrier = IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
        ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Integer(carrier))
    }

    #[test]
    fn accepts_guarded_unsigned_saturating_cancellations_and_refuses_unguarded() {
        let carrier = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let value = unsigned_var(1, 8);
        let amount = unsigned_var(2, 8);
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(carrier)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(carrier)),
        ])
        .unwrap();

        let sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: carrier,
            left: Box::new(value.clone()),
            right: Box::new(amount.clone()),
        };
        let sub_then_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: carrier,
            left: Box::new(sub),
            right: Box::new(amount.clone()),
        };
        let guarded_sub_add = Proposition::Implication {
            premise: Box::new(Proposition::LessOrEqual(amount.clone(), value.clone())),
            conclusion: Box::new(Proposition::Equal(sub_then_add.clone(), value.clone())),
        };
        assert!(
            decide_primitive(
                &context,
                &guarded_sub_add,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_ok()
        );
        let guarded_sub_add_le = Proposition::Implication {
            premise: Box::new(Proposition::LessOrEqual(amount.clone(), value.clone())),
            conclusion: Box::new(Proposition::LessOrEqual(
                sub_then_add.clone(),
                value.clone(),
            )),
        };
        assert!(
            decide_primitive(
                &context,
                &guarded_sub_add_le,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_ok()
        );
        let unguarded_sub_add = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Equal(sub_then_add, value.clone())),
        };
        assert!(
            decide_primitive(
                &context,
                &unguarded_sub_add,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_err()
        );

        let add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: carrier,
            left: Box::new(value.clone()),
            right: Box::new(amount.clone()),
        };
        let add_then_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: carrier,
            left: Box::new(add),
            right: Box::new(amount.clone()),
        };
        let sum_bound = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::embed(value.clone()).unwrap()),
                Box::new(IntegerMathTerm::embed(amount.clone()).unwrap()),
            ),
            IntegerMathTerm::literal(IntegerValue::Unsigned(255)),
        );
        let guarded_add_sub = Proposition::Implication {
            premise: Box::new(sum_bound),
            conclusion: Box::new(Proposition::Equal(add_then_sub.clone(), value.clone())),
        };
        assert!(
            decide_primitive(
                &context,
                &guarded_add_sub,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_ok()
        );
        let unguarded_add_sub = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Equal(add_then_sub, value)),
        };
        assert!(
            decide_primitive(
                &context,
                &unguarded_add_sub,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_err()
        );
    }

    #[test]
    fn refuses_saturating_subtract_operand_without_upper_bound() {
        let carrier = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let value = unsigned_var(1, 8);
        let context = PropositionContext::from_value_types([(
            ValueId::new(1).unwrap(),
            ScalarType::Integer(carrier),
        )])
        .unwrap();
        let ten = ScalarTerm::integer(carrier, IntegerValue::Unsigned(10)).unwrap();
        let zero = ScalarTerm::integer(carrier, IntegerValue::Unsigned(0)).unwrap();
        let five = ScalarTerm::integer(carrier, IntegerValue::Unsigned(5)).unwrap();

        let exact_plus_ten = ScalarTerm::ExactIntegerAdd {
            scalar_type: carrier,
            left: Box::new(value),
            right: Box::new(ten),
        };
        // Unsigned SaturatingIntegerSubtract clamps only at 0, not at MAX (at x = 250, [[operand]] = 260).
        let unguarded_upper_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: carrier,
            left: Box::new(exact_plus_ten),
            right: Box::new(zero),
        };
        let outer_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: carrier,
            left: Box::new(unguarded_upper_sub.clone()),
            right: Box::new(five.clone()),
        };
        let outer_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: carrier,
            left: Box::new(outer_sub),
            right: Box::new(five.clone()),
        };
        let unsound = Proposition::Implication {
            premise: Box::new(Proposition::LessOrEqual(five, unguarded_upper_sub.clone())),
            conclusion: Box::new(Proposition::Equal(outer_add, unguarded_upper_sub)),
        };
        assert!(
            decide_primitive(&context, &unsound, PrimitiveJudgment::ClosedIntegerRelation).is_err()
        );
    }
}
