// Closed primitive judgment decider for bounded proofs: validates proposition
// size and context, then dispatches `PrimitiveJudgment` variants (`Truth`,
// `IntegerCarrierBound`, `ReflexiveEquality`, `ClosedIntegerRelation`,
// `ClosedIeeeFloatRelation`, `ClosedFloatIntegerRelation`) without proof
// search.
//
// `ClosedIntegerRelation` layers closed constant evaluation, lifted exact
// integer math (`compare_integer_math_terms`), modular wrapping-word equality
// (`wrapping_equality`), pointwise bitwise relations (`bitwise_relation`),
// guarded bit-serial additive comparisons (`additive_comparison`), saturating
// cancellation (`saturating_cancellation`), and closed-divisor quotient/
// remainder rules (`quotient_remainder`). Negation implications (`P => False`)
// accept only when the underlying closed decider explicitly returns
// `Some(false)`, never on unavailable evaluation.

// Scope boundary: this kernel decides single primitive judgments directly from
// the goal proposition; multi-step proof trees, axiom chains, and witness
// replay live in `proof` and `integer_rules`.

// Provenance: unit tests live in `tests.rs` and `carrier_bounds.rs`, plus
// per-decider test suites under `additive_comparison/` and `bitwise_relation/`.

use crate::integer_rules::closed_integer::{
    ClosedIntegerEvaluationError, check_integer_math_term_size, compare_integer_math_terms,
};
use crate::proof::integer_math_normalization::lift_exact_integer_relation;
use semantic_vocabulary::IntegerMathLiteral;
use semantic_vocabulary::{IntegerMathTerm, Proposition, PropositionContext, ScalarTerm};
use std::cmp::Ordering;
pub use terminal_psi::PrimitiveJudgment;

#[path = "additive_comparison/additive_comparison.rs"]
mod additive_comparison;
mod quotient_remainder;
pub(crate) use quotient_remainder::{Reconstruction, reconstruction_parts};
mod saturating_cancellation;
pub use additive_comparison::{MAX_GUARDED_WORD_GUARDS, MAX_GUARDED_WORD_INPUTS};
#[path = "bitwise_relation/bitwise_relation.rs"]
mod bitwise_relation;

pub fn decide_primitive(
    context: &PropositionContext,
    proposition: &Proposition,
    judgment: PrimitiveJudgment,
) -> Result<(), KernelError> {
    check_proposition_integer_math_size(proposition)?;
    context
        .validate(proposition)
        .map_err(KernelError::MalformedProposition)?;
    decide_validated_primitive_after_size_check(proposition, judgment)
}

/// Decides a primitive judgment on a proposition already validated against its
/// `PropositionContext`, avoiding redundant AST validation passes.
pub(crate) fn decide_validated_primitive(
    proposition: &Proposition,
    judgment: PrimitiveJudgment,
) -> Result<(), KernelError> {
    check_proposition_integer_math_size(proposition)?;
    decide_validated_primitive_after_size_check(proposition, judgment)
}

pub(crate) fn check_proposition_integer_math_size(
    proposition: &Proposition,
) -> Result<(), KernelError> {
    let relation = match proposition {
        Proposition::Implication {
            premise,
            conclusion,
        } if **conclusion == Proposition::Falsehood => premise.as_ref(),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => proposition,
    };
    if let semantic_vocabulary::integer_math_comparison_operands!(left, right) = relation {
        check_integer_math_term_size(left, right).map_err(KernelError::ClosedIntegerEvaluation)?;
    }
    Ok(())
}

pub(crate) fn decide_validated_primitive_after_size_check(
    proposition: &Proposition,
    judgment: PrimitiveJudgment,
) -> Result<(), KernelError> {
    let accepted = match (judgment, proposition) {
        (PrimitiveJudgment::Truth, Proposition::Truth) => true,
        (PrimitiveJudgment::IntegerCarrierBound, Proposition::LessOrEqual(left, right)) => {
            integer_carrier_bound(left, right)
        }
        (
            PrimitiveJudgment::IntegerCarrierBound,
            Proposition::IntegerMathLessOrEqual(left, right),
        ) => mathematical_integer_carrier_bound(left, right),
        (PrimitiveJudgment::IntegerCarrierBound, Proposition::IntegerMathLessThan(left, right)) => {
            mathematical_integer_carrier_bound_exclusive(left, right)?
        }
        (PrimitiveJudgment::ReflexiveEquality, Proposition::Equal(left, right)) => left == right,
        (PrimitiveJudgment::ReflexiveEquality, Proposition::IntegerMathEqual(left, right)) => {
            left == right
        }
        (PrimitiveJudgment::ReflexiveEquality, Proposition::ContentConservation(conservation)) => {
            conservation.left() == conservation.right()
        }
        (PrimitiveJudgment::ClosedIntegerRelation, Proposition::Equal(..))
        | (PrimitiveJudgment::ClosedIntegerRelation, Proposition::LessThan(..))
        | (PrimitiveJudgment::ClosedIntegerRelation, Proposition::LessOrEqual(..)) => {
            let exact = compare_fixed_integer_relation(proposition)?.is_some_and(|ordering| {
                match proposition {
                    Proposition::Equal(..) => ordering.is_eq(),
                    Proposition::LessThan(..) => ordering.is_lt(),
                    Proposition::LessOrEqual(..) => !ordering.is_gt(),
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
                    | Proposition::ModelSpecificWritten { .. } => false,
                }
            });
            exact
                || match proposition.as_equal() {
                    Some((left, right)) => {
                        crate::integer_rules::wrapping_equality::equal(left, right)
                            .map_err(KernelError::ClosedIntegerEvaluation)?
                    }
                    None => false,
                }
                || bitwise_relation::establishes(proposition)
                    .map_err(KernelError::ClosedIntegerEvaluation)?
        }
        (
            PrimitiveJudgment::ClosedIntegerRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if **conclusion == Proposition::Falsehood => {
            // An unavailable evaluation is not evidence of falsity. Only a
            // closed comparison decided false proves its logical negation.
            closed_mathematical_relation(premise)? == Some(false)
        }
        (
            PrimitiveJudgment::ClosedIntegerRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if premise.as_equal().is_some() && conclusion.as_equal().is_some() => {
            crate::integer_rules::wrapping_equality::implies(premise, conclusion)
                .map_err(KernelError::ClosedIntegerEvaluation)?
        }
        (
            PrimitiveJudgment::ClosedIntegerRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if matches!(
            **conclusion,
            Proposition::Equal(..) | Proposition::LessThan(..) | Proposition::LessOrEqual(..)
        ) =>
        {
            (matches!(
                **conclusion,
                Proposition::LessThan(..) | Proposition::LessOrEqual(..)
            ) && additive_comparison::establishes(proposition) == Some(true))
                || saturating_cancellation::establishes(premise, conclusion)
        }
        (
            PrimitiveJudgment::ClosedIntegerRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if matches!(
            **conclusion,
            Proposition::IntegerMathLessThan(..) | Proposition::IntegerMathLessOrEqual(..)
        ) =>
        {
            quotient_remainder::quotient_or_remainder_implication(premise, conclusion)?
        }
        (PrimitiveJudgment::ClosedIntegerRelation, relation) => {
            closed_mathematical_relation(relation)? == Some(true)
                || quotient_remainder::unconditional_remainder_bound(relation)?
                || quotient_remainder::reconstruction(relation)?
        }
        (
            PrimitiveJudgment::ClosedIeeeFloatRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if **conclusion == Proposition::Falsehood => {
            closed_predicates::closed_ieee_relation(premise) == Some(false)
        }
        (PrimitiveJudgment::ClosedIeeeFloatRelation, relation) => {
            closed_predicates::closed_ieee_relation(relation) == Some(true)
        }
        (
            PrimitiveJudgment::ClosedFloatIntegerRelation,
            Proposition::Implication {
                premise,
                conclusion,
            },
        ) if **conclusion == Proposition::Falsehood => {
            crate::closed_float_integer_relation(premise)
                .map_err(|error| KernelError::FloatInteger(std::sync::Arc::new(error)))?
                == Some(false)
        }
        (PrimitiveJudgment::ClosedFloatIntegerRelation, relation) => {
            crate::closed_float_integer_relation(relation)
                .map_err(|error| KernelError::FloatInteger(std::sync::Arc::new(error)))?
                == Some(true)
        }
        _ => false,
    };
    accepted
        .then_some(())
        .ok_or(KernelError::JudgmentDoesNotEstablishGoal { judgment })
}

fn closed_mathematical_relation(proposition: &Proposition) -> Result<Option<bool>, KernelError> {
    let semantic_vocabulary::integer_math_comparison_operands!(left, right) = proposition else {
        return Ok(None);
    };
    Ok(compare_integer_math_terms(left, right)
        .map_err(KernelError::ClosedIntegerEvaluation)?
        .map(|ordering| match proposition {
            Proposition::IntegerMathEqual(..) => ordering.is_eq(),
            Proposition::IntegerMathLessThan(..) => ordering.is_lt(),
            Proposition::IntegerMathLessOrEqual(..) => !ordering.is_gt(),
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
            | Proposition::ModelSpecificWritten { .. } => false,
        }))
}

fn integer_carrier_bound(left: &ScalarTerm, right: &ScalarTerm) -> bool {
    use semantic_vocabulary::{IntegerCarrier, ScalarType};
    // A value, or a read of a field such as a sum input's payload, holds a
    // value of its carrier.
    let carried = |term: &ScalarTerm| match term {
        ScalarTerm::Value {
            scalar_type: ScalarType::Integer(integer_type),
            ..
        }
        | ScalarTerm::StructuralRead {
            scalar_type: ScalarType::Integer(integer_type),
            ..
        } => Some(*integer_type),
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
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    };
    let (literal, value, lower) = match (left, right) {
        (literal @ (ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. }), value) => {
            (literal, value, true)
        }
        (value, literal @ (ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. })) => {
            (literal, value, false)
        }
        _ => return false,
    };
    let Some(integer_type) = carried(value) else {
        return false;
    };
    let Some((literal_type, literal_value)) = literal.integer_big() else {
        return false;
    };
    if literal_type != integer_type {
        return false;
    }
    // A parameter width has no literal endpoint, so no literal is one. Every
    // numeric address is zero or positive on every target, so an address
    // has the lower endpoint zero; its upper endpoint is the selected
    // target's and is never assumed here (integer_proof_evidence.md,
    // "Elementary proof evidence rules").
    match integer_type.carrier() {
        IntegerCarrier::Fixed => {
            Some(literal_value)
                == if lower {
                    integer_type.minimum_big()
                } else {
                    integer_type.maximum_big()
                }
        }
        IntegerCarrier::Address => lower && literal_value.is_zero(),
        IntegerCarrier::Unbounded => {
            lower
                && integer_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && literal_value.is_zero()
        }
    }
}

fn mathematical_integer_carrier_bound(left: &IntegerMathTerm, right: &IntegerMathTerm) -> bool {
    // A fixed width's endpoints are `0 <= v <= 2^N - 1` or
    // `-2^(N-1) <= v <= 2^(N-1) - 1`, either as compact literals or as
    // `carrier_minimum`/`carrier_maximum` width-power terms.
    match (left, right) {
        (IntegerMathTerm::MathValue { source_type, .. }, endpoint)
            if source_type.is_computational()
                && Some(endpoint) == IntegerMathTerm::carrier_maximum(*source_type).as_ref() =>
        {
            return true;
        }
        (endpoint, IntegerMathTerm::MathValue { source_type, .. })
            if source_type.is_computational()
                && Some(endpoint) == IntegerMathTerm::carrier_minimum(*source_type).as_ref() =>
        {
            return true;
        }
        _ => {}
    }
    let (literal, source_type, lower) = match (left, right) {
        (
            IntegerMathTerm::IntegerLiteral(literal),
            IntegerMathTerm::MathValue { source_type, .. },
        ) => (literal, source_type, true),
        (
            IntegerMathTerm::MathValue { source_type, .. },
            IntegerMathTerm::IntegerLiteral(literal),
        ) => (literal, source_type, false),
        _ => return false,
    };
    // Both sides are `None` at a parameter width; that is no bound.
    let bound = if lower {
        source_type.minimum_value()
    } else {
        source_type.maximum_value()
    };
    bound.is_some() && literal.as_integer_value(*source_type) == bound
}

fn mathematical_integer_carrier_bound_exclusive(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<bool, KernelError> {
    let IntegerMathTerm::MathValue { source_type, .. } = left else {
        return Ok(false);
    };
    if !source_type.is_address() {
        return Ok(false);
    }
    let Some(maximum) = source_type.maximum_value() else {
        return Ok(false);
    };
    let bound = IntegerMathTerm::Add(
        Box::new(IntegerMathTerm::IntegerLiteral(
            IntegerMathLiteral::from_integer_value(maximum),
        )),
        Box::new(IntegerMathTerm::IntegerLiteral(
            IntegerMathLiteral::from_integer_value(semantic_vocabulary::IntegerValue::Unsigned(1)),
        )),
    );
    compare_integer_math_terms(right, &bound)
        .map(|comparison| comparison.is_some_and(|ordering| ordering.is_eq()))
        .map_err(KernelError::ClosedIntegerEvaluation)
}

pub(crate) fn compare_integer_literals(left: &ScalarTerm, right: &ScalarTerm) -> Option<Ordering> {
    if matches!(left, ScalarTerm::WideInteger { .. }) {
        left.validate_after_operands().ok()?;
    }
    if matches!(right, ScalarTerm::WideInteger { .. }) {
        right.validate_after_operands().ok()?;
    }
    let (carrier, left) = left.integer_big()?;
    let (right_carrier, right) = right.integer_big()?;
    carrier.compare_big_with(&left, right_carrier, &right)
}

fn compare_fixed_integer_relation(
    proposition: &Proposition,
) -> Result<Option<Ordering>, KernelError> {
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
        | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => return Ok(None),
    };
    if let Some(ordering) = compare_integer_literals(left, right) {
        return Ok(Some(ordering));
    }
    let Some((left, right)) = lift_exact_integer_relation(proposition) else {
        return Ok(None);
    };
    compare_integer_math_terms(&left, &right).map_err(KernelError::ClosedIntegerEvaluation)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelError {
    MalformedProposition(semantic_vocabulary::PropositionError),
    ClosedIntegerEvaluation(ClosedIntegerEvaluationError),
    FloatInteger(std::sync::Arc<crate::FloatIntegerError>),
    JudgmentDoesNotEstablishGoal { judgment: PrimitiveJudgment },
}

crate::debug_display!(KernelError);

impl std::error::Error for KernelError {}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod carrier_bounds;
