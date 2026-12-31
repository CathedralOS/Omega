// Local checkers for equality symmetry, equality transitivity, predicate denotation, and value-equality transport rules.

use super::dispatched_rule;
use super::integer_math_normalization::propositions_match_under_integer_math_normalization;
use super::{AcceptanceBuilder, AcceptedProofRule, ProofError, RuleScope};
use semantic_vocabulary::{Proposition, PropositionContext};
use terminal_psi::{ProofNode, ProofRule};

pub(super) fn check_equality_symmetry(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::EqualitySymmetry { equality } => EqualitySymmetry);
    match (&equality.conclusion, &proof.conclusion) {
        (Proposition::Equal(left, right), Proposition::Equal(a, b)) => (a == right && b == left)
            .then_some(())
            .ok_or(ProofError::EqualityConclusionMismatch),
        (
            Proposition::DeclarationIdentity(premise),
            Proposition::DeclarationIdentity(conclusion),
        ) => {
            let Some((left, right)) = premise.byte_contents_pair() else {
                return Err(ProofError::RulePremiseMismatch("equality symmetry"));
            };
            let Some((a, b)) = conclusion.byte_contents_pair() else {
                return Err(ProofError::EqualityConclusionMismatch);
            };
            (a == right && b == left)
                .then_some(())
                .ok_or(ProofError::EqualityConclusionMismatch)
        }
        (Proposition::Equal(..), _) => Err(ProofError::EqualityConclusionMismatch),
        (Proposition::DeclarationIdentity(premise), _) if premise.is_byte_contents() => {
            Err(ProofError::EqualityConclusionMismatch)
        }
        _ => Err(ProofError::RulePremiseMismatch("equality symmetry")),
    }
}

/// A true builtin comparison gives identity at its original integer type.
/// The same evidence conversion runs in reverse. The caller has checked
/// both propositions against the receiving machine's value context.
fn same_integer_identity<'a>(
    comparison: &Proposition,
    identity: &'a Proposition,
    comparison_first: bool,
) -> Option<IntegerComparisonBridge<'a>> {
    let Proposition::DeclarationIdentity(identity) = identity else {
        return None;
    };
    let (scalar_type, left, right, truth_on_left) = true_integer_comparison(comparison)?;
    let (ty, subject_left, subject_right) = identity.integer_subjects()?;
    (ty == scalar_type && subject_left == left && subject_right == right).then_some(
        IntegerComparisonBridge {
            ty,
            left: subject_left,
            right: subject_right,
            comparison_first,
            truth_on_left,
        },
    )
}

pub(crate) fn true_integer_comparison(
    comparison: &Proposition,
) -> Option<(
    semantic_vocabulary::IntegerType,
    &semantic_vocabulary::ScalarTerm,
    &semantic_vocabulary::ScalarTerm,
    bool,
)> {
    use semantic_vocabulary::ScalarTerm;
    let Proposition::Equal(lhs, rhs) = comparison else {
        return None;
    };
    let (comparison, truth_on_left) = match (lhs, rhs) {
        (ScalarTerm::Boolean(true), comparison) => (comparison, true),
        (comparison, ScalarTerm::Boolean(true)) => (comparison, false),
        _ => return None,
    };
    let ScalarTerm::IntegerEqual {
        scalar_type,
        left,
        right,
    } = comparison
    else {
        return None;
    };
    Some((*scalar_type, left, right, truth_on_left))
}

pub(crate) struct IntegerComparisonBridge<'a> {
    pub ty: semantic_vocabulary::IntegerType,
    pub left: &'a semantic_vocabulary::ScalarTerm,
    pub right: &'a semantic_vocabulary::ScalarTerm,
    pub comparison_first: bool, // True when converting `IntegerEqual == true` -> `DeclarationIdentity`.
    pub truth_on_left: bool,    // True when the comparison proposition spelled `true == (x == y)`.
}

pub(crate) fn predicate_denotation_relation<'a>(
    context: &PropositionContext,
    premise: &'a Proposition,
    conclusion: &'a Proposition,
) -> Result<Option<IntegerComparisonBridge<'a>>, ProofError> {
    let original = crate::check_predicate_denotations(context, premise, &[], &[])
        .map_err(|error| ProofError::PredicateDenotation(std::sync::Arc::new(error)))?;
    let converted = crate::check_predicate_denotations(context, conclusion, &[], &[])
        .map_err(|error| ProofError::PredicateDenotation(std::sync::Arc::new(error)))?;
    if original.goal() == converted.goal() {
        return Ok(None);
    }
    same_integer_identity(premise, conclusion, true)
        .or_else(|| same_integer_identity(conclusion, premise, false))
        .map(Some)
        .ok_or(ProofError::RuleConclusionMismatch("predicate denotation"))
}

pub(super) fn check_predicate_denotation(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::PredicateDenotation { premise } => PredicateDenotation);
    let RuleScope { context, .. } = *scope;
    predicate_denotation_relation(context, &premise.conclusion, &proof.conclusion)?;
    Ok(())
}

/// The closed comparison justified by the cited projection identities. Retain
/// the operand order for elaboration, including when two literals compare equal.
pub fn closed_projection_comparison<'a>(
    conclusion: &Proposition,
    equalities: impl Iterator<Item = &'a Proposition>,
) -> Option<Proposition> {
    use semantic_vocabulary::ScalarTerm;
    let (relation, negated) = if let Proposition::Implication {
        premise,
        conclusion: target,
    } = conclusion
        && **target == Proposition::Falsehood
    {
        (premise.as_ref(), true)
    } else {
        (conclusion, false)
    };
    let Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    } = relation
    else {
        return None;
    };
    let mut operands = [left, right];
    for eq in equalities {
        let Proposition::DeclarationIdentity(clause) = eq else {
            return None;
        };
        let (left_operand, right_operand) = clause.float_projection_pair()?;
        let (subject, literal) = match (left_operand, right_operand) {
            (ScalarTerm::IeeeFloatLiteral(_), ScalarTerm::IeeeFloatLiteral(_)) => return None,
            (_, ScalarTerm::IeeeFloatLiteral(_)) => (left_operand, right_operand),
            (ScalarTerm::IeeeFloatLiteral(_), _) => (right_operand, left_operand),
            _ => return None,
        };
        let mut matched = false;
        for operand in &mut operands {
            if *operand == subject {
                *operand = literal;
                matched = true;
            }
        }
        if !matched {
            return None;
        }
    }
    let [left, right] = operands;
    let closed = Proposition::ScalarIeeeFloatComparison {
        kind: *kind,
        format: *format,
        left: left.clone(),
        right: right.clone(),
    };
    if closed_predicates::closed_ieee_relation(&closed)? == negated {
        return None;
    }
    Some(if negated {
        Proposition::Implication {
            premise: Box::new(closed),
            conclusion: Box::new(Proposition::Falsehood),
        }
    } else {
        closed
    })
}

pub(crate) fn value_equality_transport_relation<'a>(
    context: &'a PropositionContext,
    premise: &Proposition,
    equalities: impl Iterator<Item = &'a Proposition> + Clone,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    // Float projection identities are `DeclarationIdentity` clauses rather than scalar
    // `Equal` equations, so we discharge them by substituting literals into a closed IEEE
    // comparison instead of running general value-equality denotation.
    if equalities
        .clone()
        .any(|eq| matches!(eq, Proposition::DeclarationIdentity(_)))
    {
        return (premise == &Proposition::Truth
            && closed_projection_comparison(conclusion, equalities).is_some())
        .then_some(())
        .ok_or(ProofError::RuleConclusionMismatch(
            "IEEE comparison meaning transport",
        ));
    }
    let checked = crate::CheckedValueEquations::check(context, equalities)
        .map_err(|error| ProofError::PredicateDenotation(std::sync::Arc::new(error)))?;
    let original = if matches!(premise, Proposition::Truth) {
        Proposition::Truth
    } else {
        checked
            .denotation(premise)
            .map_err(|error| ProofError::PredicateDenotation(std::sync::Arc::new(error)))?
    };
    let transported = checked
        .denotation(conclusion)
        .map_err(|error| ProofError::PredicateDenotation(std::sync::Arc::new(error)))?;
    if original != transported {
        return Err(ProofError::RuleConclusionMismatch(
            "value equality transport",
        ));
    }
    Ok(())
}

pub(super) fn check_value_equality_transport(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::ValueEqualityTransport { premise, equalities } => ValueEqualityTransport);
    let RuleScope { context, .. } = *scope;
    let equations = || equalities.iter().map(|equality| &equality.conclusion);
    value_equality_transport_relation(
        context,
        &premise.conclusion,
        equations(),
        &proof.conclusion,
    )?;
    Ok(())
}

pub(crate) fn equality_transitivity_relation(
    left_equals_middle: &Proposition,
    middle_equals_right: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    match (left_equals_middle, middle_equals_right) {
        (Proposition::Equal(left, first_middle), Proposition::Equal(second_middle, right)) => {
            if first_middle != second_middle {
                return Err(ProofError::EqualityMiddleMismatch);
            }
            if matches!(conclusion, Proposition::Equal(a, b) if a == left && b == right) {
                return Ok(());
            }
            let composed = Proposition::Equal(left.clone(), right.clone());
            if !propositions_match_under_integer_math_normalization(&composed, conclusion) {
                return Err(ProofError::EqualityConclusionMismatch);
            }
            Ok(())
        }
        (
            Proposition::IntegerMathEqual(left, first_middle),
            Proposition::IntegerMathEqual(second_middle, right),
        ) => {
            if first_middle != second_middle {
                return Err(ProofError::EqualityMiddleMismatch);
            }
            let (ordered_left, ordered_right) = if left > right {
                (right, left)
            } else {
                (left, right)
            };
            matches!(conclusion, Proposition::IntegerMathEqual(a, b) if a == ordered_left && b == ordered_right)
                .then_some(())
                .ok_or(ProofError::EqualityConclusionMismatch)
        }
        (
            Proposition::ContentConservation(left_equation),
            Proposition::ContentConservation(right_equation),
        ) => {
            let Proposition::ContentConservation(expected) = conclusion else {
                return Err(ProofError::RuleConclusionMismatch("equality transitivity"));
            };
            if left_equation.algebra() != right_equation.algebra()
                || left_equation.algebra() != expected.algebra()
            {
                return Err(ProofError::EqualityAlgebraMismatch);
            }
            // Content equations are stored in canonical `left <= right` order, so the
            // shared middle term can sit on either side of either premise; check all 4 pairs.
            let left_terms = [left_equation.left(), left_equation.right()];
            let right_terms = [right_equation.left(), right_equation.right()];
            let mut shared_middle = false;
            for (left_index, left_term) in left_terms.iter().enumerate() {
                for (right_index, right_term) in right_terms.iter().enumerate() {
                    if left_term != right_term {
                        continue;
                    }
                    shared_middle = true;
                    let left_other = left_terms[1 - left_index];
                    let right_other = right_terms[1 - right_index];
                    let (ordered_left, ordered_right) = if left_other <= right_other {
                        (left_other, right_other)
                    } else {
                        (right_other, left_other)
                    };
                    if ordered_left == expected.left() && ordered_right == expected.right() {
                        return Ok(());
                    }
                }
            }
            Err(if shared_middle {
                ProofError::EqualityConclusionMismatch
            } else {
                ProofError::EqualityMiddleMismatch
            })
        }
        (
            Proposition::DeclarationIdentity(left_clause),
            Proposition::DeclarationIdentity(right_clause),
        ) => {
            let (Some((left_lhs, left_rhs)), Some((right_lhs, right_rhs))) = (
                left_clause.byte_contents_pair(),
                right_clause.byte_contents_pair(),
            ) else {
                return Err(ProofError::RulePremiseMismatch("equality transitivity"));
            };
            let Proposition::DeclarationIdentity(expected_clause) = conclusion else {
                return Err(ProofError::RuleConclusionMismatch("equality transitivity"));
            };
            let Some((expected_lhs, expected_rhs)) = expected_clause.byte_contents_pair() else {
                return Err(ProofError::RuleConclusionMismatch("equality transitivity"));
            };
            if left_rhs != right_lhs {
                return Err(ProofError::EqualityMiddleMismatch);
            }
            if expected_lhs == left_lhs && expected_rhs == right_rhs {
                Ok(())
            } else {
                Err(ProofError::EqualityConclusionMismatch)
            }
        }
        _ => Err(ProofError::RulePremiseMismatch("equality transitivity")),
    }
}

pub(super) fn check_equality_transitivity(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::EqualityTransitivity { left_equals_middle, middle_equals_right } => EqualityTransitivity);
    equality_transitivity_relation(
        &left_equals_middle.conclusion,
        &middle_equals_right.conclusion,
        &proof.conclusion,
    )
}
