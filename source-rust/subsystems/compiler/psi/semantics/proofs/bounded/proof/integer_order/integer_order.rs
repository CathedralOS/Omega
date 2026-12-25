// Local rule checkers for integer order relations across both fixed-width scalar carriers
// and mathematical integers (`IntegerMathTerm`).
//
// We dispatch arithmetic-order, discreteness, and strict-transitivity rules to sibling
// modules (`add.rs`, `subtract.rs`, `subtract_antitone.rs`, `discreteness.rs`,
// `strict_transitivity.rs`) and directly check weakening (`==`/`<` -> `<=`), `<=`
// transitivity, endpoint and product-factor substitution, mathematical order translation
// (`a <= b |- a + c <= b + c`), non-negative multiplication monotonicity, and
// antisymmetry (`a <= b` and `b <= a` -> `a == b`). Where a conclusion crosses between a
// fixed carrier and `IntegerMathTerm`, we delegate exact lifting/lowering to
// `integer_math_normalization`.

// Scope boundary: this module checks single-step local rule shape and endpoint agreement
// only. Context validation, scoped proof traversal, trust-closure recording, and
// mathematical-core re-decision live in `proof.rs` and `traversal.rs`.

// Sibling checkers live under `integer_order/`; unit tests live in `substitution_tests.rs`
// and `integer_order/tests/`.

use super::dispatched_rule;
use super::integer_math_normalization::{
    lift_exact_integer_order, lift_fixed_integer_relation,
    lower_integer_math_relation_with_carrier, propositions_match_under_integer_math_normalization,
};
use super::{AcceptanceBuilder, AcceptedProofRule, ProofError, mathematical_order, scalar_order};
use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarType};
use terminal_psi::{ProofNode, ProofRule};

pub(super) fn check_integer_subtract_order(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerSubtractOrder { difference, positive } => IntegerSubtractOrder);
    super::subtract_order::check(
        &difference.conclusion,
        &positive.conclusion,
        &proof.conclusion,
    )
}

pub(super) fn check_integer_add_order(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerAddOrder { sum, positive } => IntegerAddOrder);
    super::add_order::check(&sum.conclusion, &positive.conclusion, &proof.conclusion)
}

pub(super) fn check_integer_subtract_antitone(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerSubtractAntitone { smaller, larger, order } => IntegerSubtractAntitone);
    super::subtract_antitone::check(
        &smaller.conclusion,
        &larger.conclusion,
        &order.conclusion,
        &proof.conclusion,
    )
}

pub(super) fn check_integer_order_discreteness(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerOrderDiscreteness { relation } => IntegerOrderDiscreteness);
    super::order_discreteness::check(&relation.conclusion, &proof.conclusion)
}

pub(crate) fn order_weakening(
    relation: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    let expected = match relation {
        Proposition::Equal(left, right) | Proposition::LessThan(left, right)
            if matches!(left.scalar_type(), ScalarType::Integer(_))
                && left.scalar_type() == right.scalar_type() =>
        {
            if matches!(conclusion, Proposition::LessOrEqual(a, b) if a == left && b == right) {
                return Ok(());
            }
            Proposition::LessOrEqual(left.clone(), right.clone())
        }
        Proposition::IntegerMathLessThan(left, right) => {
            if matches!(conclusion, Proposition::IntegerMathLessOrEqual(a, b) if a == left && b == right)
            {
                return Ok(());
            }
            Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => {
            return Err(ProofError::RulePremiseMismatch("integer order weakening"));
        }
    };
    propositions_match_under_integer_math_normalization(&expected, conclusion)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

pub(super) fn check_integer_order_weakening(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerOrderWeakening { relation } => IntegerOrderWeakening);
    order_weakening(&relation.conclusion, &proof.conclusion)
}

pub(crate) fn less_or_equal_transitivity(
    left_less_or_equal_middle: &Proposition,
    middle_less_or_equal_right: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    match (left_less_or_equal_middle, middle_less_or_equal_right) {
        (
            Proposition::LessOrEqual(left, first_middle),
            Proposition::LessOrEqual(second_middle, right),
        ) => {
            if first_middle != second_middle {
                return Err(ProofError::IntegerOrderMiddleMismatch);
            }
            if matches!(conclusion, Proposition::LessOrEqual(a, b) if a == left && b == right) {
                return Ok(());
            }
            let composed = Proposition::LessOrEqual(left.clone(), right.clone());
            if !propositions_match_under_integer_math_normalization(&composed, conclusion) {
                return Err(ProofError::IntegerOrderConclusionMismatch);
            }
            Ok(())
        }
        (
            Proposition::IntegerMathLessOrEqual(left, first_middle),
            Proposition::IntegerMathLessOrEqual(second_middle, right),
        ) => {
            if first_middle != second_middle {
                return Err(ProofError::IntegerOrderMiddleMismatch);
            }
            matches!(conclusion, Proposition::IntegerMathLessOrEqual(a, b) if a == left && b == right)
                .then_some(())
                .ok_or(ProofError::IntegerOrderConclusionMismatch)
        }
        _ => Err(ProofError::RulePremiseMismatch("integer <= transitivity")),
    }
}

pub(super) fn check_integer_less_or_equal_transitivity(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerLessOrEqualTransitivity { left_less_or_equal_middle, middle_less_or_equal_right } => IntegerLessOrEqualTransitivity);
    less_or_equal_transitivity(
        &left_less_or_equal_middle.conclusion,
        &middle_less_or_equal_right.conclusion,
        &proof.conclusion,
    )
}

pub(super) fn check_integer_strict_order_transitivity(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerStrictOrderTransitivity { left_to_middle, middle_to_right } => IntegerStrictOrderTransitivity);
    super::strict_order_transitivity::check(
        &left_to_middle.conclusion,
        &middle_to_right.conclusion,
        &proof.conclusion,
    )
}

pub(super) fn check_integer_order_substitution(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerOrderSubstitution { relation, equality, endpoint } => IntegerOrderSubstitution);
    endpoint_substitution(
        &relation.conclusion,
        &equality.conclusion,
        *endpoint,
        &proof.conclusion,
    )
    .map(|_| ())
}

pub(crate) enum Substitution {
    Endpoint,      // Replaced the entire left (0) or right (1) order endpoint directly.
    ProductFactor, // Replaced one factor inside an `IntegerMathTerm::Multiply` endpoint.
}

pub(crate) fn endpoint_substitution(
    relation: &Proposition,
    equality: &Proposition,
    endpoint: usize,
    conclusion: &Proposition,
) -> Result<Substitution, ProofError> {
    fn check_endpoints<T: PartialEq>(
        relation: (bool, &T, &T),
        equality: (&T, &T),
        endpoint: usize,
        conclusion: (bool, &T, &T),
        substitutes: impl Fn(&T, &T, &T, &T) -> bool,
    ) -> Result<Substitution, ProofError> {
        let (relation_strict, relation_left, relation_right) = relation;
        let (conclusion_strict, conclusion_left, conclusion_right) = conclusion;
        if relation_strict != conclusion_strict {
            return Err(ProofError::IntegerOrderConclusionMismatch);
        }
        let (old_endpoint, new_endpoint) = match endpoint {
            0 => {
                if relation_right != conclusion_right {
                    return Err(ProofError::IntegerOrderUnchangedEndpointMismatch);
                }
                (relation_left, conclusion_left)
            }
            1 => {
                if relation_left != conclusion_left {
                    return Err(ProofError::IntegerOrderUnchangedEndpointMismatch);
                }
                (relation_right, conclusion_right)
            }
            endpoint => return Err(ProofError::UnknownIntegerOrderEndpoint(endpoint)),
        };
        if (old_endpoint == equality.0 && new_endpoint == equality.1)
            || (old_endpoint == equality.1 && new_endpoint == equality.0)
        {
            return Ok(Substitution::Endpoint);
        }
        (substitutes(old_endpoint, new_endpoint, equality.0, equality.1)
            || substitutes(old_endpoint, new_endpoint, equality.1, equality.0))
        .then_some(Substitution::ProductFactor)
        .ok_or(ProofError::IntegerOrderSubstitutionMismatch)
    }

    if let Some(relation) = mathematical_order(relation) {
        let Proposition::IntegerMathEqual(left, right) = equality else {
            return Err(ProofError::RulePremiseMismatch(
                "integer order substitution equality",
            ));
        };
        let lifted;
        let conclusion = match mathematical_order(conclusion) {
            Some(order) => order,
            None => {
                lifted = lift_exact_integer_order(conclusion)
                    .or_else(|| lift_fixed_integer_relation(conclusion));
                lifted.as_ref().and_then(mathematical_order).ok_or(
                    ProofError::RuleConclusionMismatch("integer order substitution"),
                )?
            }
        };
        // Substituting equal factors preserves a product for every integer,
        // including zero and negative factors. The other factor must agree.
        return check_endpoints(
            relation,
            (left, right),
            endpoint,
            conclusion,
            |old, new, from, to| match (old, new) {
                (
                    IntegerMathTerm::Multiply(old_left, old_right),
                    IntegerMathTerm::Multiply(new_left, new_right),
                ) => {
                    (old_left == new_left && old_right.as_ref() == from && new_right.as_ref() == to)
                        || (old_right == new_right
                            && old_left.as_ref() == from
                            && new_left.as_ref() == to)
                }
                _ => false,
            },
        );
    }
    let relation = scalar_order(relation).ok_or(ProofError::RulePremiseMismatch(
        "integer order substitution relation",
    ))?;
    let Proposition::Equal(left, right) = equality else {
        return Err(ProofError::RulePremiseMismatch(
            "integer order substitution equality",
        ));
    };
    // Two mathematical literals carry no width. The fixed-width premise
    // supplies it so that both endpoints must still fit and match exactly.
    let normalized;
    let conclusion =
        match scalar_order(conclusion) {
            Some(order) => order,
            None => {
                normalized = lower_integer_math_relation_with_carrier(
                    conclusion,
                    relation.1.scalar_type().as_integer(),
                );
                normalized.as_ref().and_then(scalar_order).ok_or(
                    ProofError::RuleConclusionMismatch("integer order substitution"),
                )?
            }
        };
    check_endpoints(
        relation,
        (left, right),
        endpoint,
        conclusion,
        |_, _, _, _| false,
    )
}

pub(crate) fn math_order_translation(
    relation: &Proposition,
    addend: &IntegerMathTerm,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    let Proposition::IntegerMathLessOrEqual(left, right) = relation else {
        return Err(ProofError::RulePremiseMismatch(
            "mathematical integer order translation",
        ));
    };
    let Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(conclusion_left, left_addend),
        IntegerMathTerm::Add(conclusion_right, right_addend),
    ) = conclusion
    else {
        return Err(ProofError::IntegerOrderConclusionMismatch);
    };
    (conclusion_left.as_ref() == left
        && conclusion_right.as_ref() == right
        && left_addend.as_ref() == addend
        && right_addend.as_ref() == addend)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

pub(super) fn check_integer_math_order_translation(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerMathOrderTranslation { relation, addend } => IntegerMathOrderTranslation);
    math_order_translation(&relation.conclusion, addend, &proof.conclusion)?;
    Ok(())
}

pub(crate) fn multiply_order(
    nonnegative: &Proposition,
    relation: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    let Proposition::IntegerMathLessOrEqual(zero, factor) = nonnegative else {
        return Err(ProofError::RulePremiseMismatch(
            "mathematical integer multiply order",
        ));
    };
    let IntegerMathTerm::IntegerLiteral(literal) = zero else {
        return Err(ProofError::RulePremiseMismatch(
            "mathematical integer multiply order",
        ));
    };
    if literal.negative() || literal.magnitude() != 0 {
        return Err(ProofError::RulePremiseMismatch(
            "mathematical integer multiply order",
        ));
    }
    let Proposition::IntegerMathLessOrEqual(left, right) = relation else {
        return Err(ProofError::RulePremiseMismatch(
            "mathematical integer multiply order",
        ));
    };
    let Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Multiply(cl_left, cl_right),
        IntegerMathTerm::Multiply(cr_left, cr_right),
    ) = conclusion
    else {
        return Err(ProofError::IntegerOrderConclusionMismatch);
    };
    let left_multiplied = cl_left.as_ref() == factor
        && cl_right.as_ref() == left
        && cr_left.as_ref() == factor
        && cr_right.as_ref() == right;
    let right_multiplied = cl_left.as_ref() == left
        && cl_right.as_ref() == factor
        && cr_left.as_ref() == right
        && cr_right.as_ref() == factor;
    (left_multiplied || right_multiplied)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

pub(super) fn check_integer_multiply_order(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerMultiplyOrder { nonnegative, relation } => IntegerMultiplyOrder);
    multiply_order(
        &nonnegative.conclusion,
        &relation.conclusion,
        &proof.conclusion,
    )?;
    Ok(())
}

pub(crate) fn order_antisymmetry(
    forward: &Proposition,
    backward: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    fn endpoints<T: PartialEq>(
        forward: (&T, &T),
        backward: (&T, &T),
        conclusion: Option<(&T, &T)>,
    ) -> Result<(), ProofError> {
        if backward != (forward.1, forward.0) {
            return Err(ProofError::IntegerOrderMiddleMismatch);
        }
        if conclusion != Some(forward) {
            return Err(ProofError::IntegerOrderConclusionMismatch);
        }
        Ok(())
    }

    match (forward, backward) {
        (
            Proposition::LessOrEqual(forward_left, forward_right),
            Proposition::LessOrEqual(backward_left, backward_right),
        ) => {
            let Some(carrier) = forward_left.scalar_type().as_integer() else {
                return Err(ProofError::RulePremiseMismatch(
                    "integer order antisymmetry carrier",
                ));
            };
            // Address carriers are excluded from computational integer antisymmetry.
            if carrier.is_address() || forward_right.scalar_type() != ScalarType::Integer(carrier) {
                return Err(ProofError::RulePremiseMismatch(
                    "integer order antisymmetry carrier",
                ));
            }
            let result = match conclusion {
                Proposition::Equal(goal_left, goal_right) => Some((goal_left, goal_right)),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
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
                | Proposition::ModelSpecificWritten { .. } => None,
            };
            endpoints(
                (forward_left, forward_right),
                (backward_left, backward_right),
                result,
            )
        }
        (
            Proposition::IntegerMathLessOrEqual(forward_left, forward_right),
            Proposition::IntegerMathLessOrEqual(backward_left, backward_right),
        ) => {
            let result = match conclusion {
                Proposition::IntegerMathEqual(goal_left, goal_right) => {
                    Some((goal_left, goal_right))
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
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
            };
            endpoints(
                (forward_left, forward_right),
                (backward_left, backward_right),
                result,
            )
        }
        _ => Err(ProofError::RulePremiseMismatch(
            "integer order antisymmetry",
        )),
    }
}

pub(super) fn check_integer_order_antisymmetry(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerOrderAntisymmetry { forward, backward } => IntegerOrderAntisymmetry);
    order_antisymmetry(&forward.conclusion, &backward.conclusion, &proof.conclusion)?;
    Ok(())
}
