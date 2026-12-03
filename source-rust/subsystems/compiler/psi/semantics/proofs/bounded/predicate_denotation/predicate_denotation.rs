/*
    Checked denotation of boolean scalar predicate trees and value equalities
    into propositions under explicit node and size budgets.

    We verify that claimed propositions match the exact denotation of scalar
    predicate trees and value-equality substitutions without unbudgeted
    traversal.
*/

use semantic_vocabulary::{
    Proposition, PropositionContext, PropositionError, ScalarTerm, ScalarType,
};

use crate::{ProofError, ProofNode, check_certificate};
use closed_predicates::PredicateBudget as Budget;

pub(crate) use semantic_vocabulary::{scalar_term_binary_operands, scalar_term_unary_operand};
use std::iter::once;

mod value_equalities;

pub fn check_predicate_evaluation_size<'input>(
    propositions: impl IntoIterator<Item = &'input Proposition>,
) -> Result<(), PredicateDenotationError> {
    closed_predicates::check_predicate_evaluation_size(propositions).map_err(Into::into)
}

fn checked_denotations<'input>(
    context: &PropositionContext,
    goal: &'input Proposition,
    requirements: &'input [Proposition],
    semantic_axioms: &'input [Proposition],
    mut convert: impl FnMut(&Proposition, &mut Budget) -> Result<Proposition, PredicateDenotationError>,
) -> Result<CheckedPredicateDenotations<'input>, PredicateDenotationError> {
    let mut budget = Budget::default();
    for proposition in once(goal).chain(requirements).chain(semantic_axioms) {
        budget.proposition(proposition, 0)?;
        context
            .validate(proposition)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    Ok(CheckedPredicateDenotations {
        original_goal: goal,
        original_requirements: requirements,
        original_semantic_axioms: semantic_axioms,
        goal: convert(goal, &mut budget)?,
        requirements: requirements
            .iter()
            .map(|proposition| convert(proposition, &mut budget))
            .collect::<Result<Vec<_>, _>>()?,
        semantic_axioms: semantic_axioms
            .iter()
            .map(|proposition| convert(proposition, &mut budget))
            .collect::<Result<Vec<_>, _>>()?,
    })
}

pub struct CheckedPredicateDenotations<'input> {
    original_goal: &'input Proposition,
    original_requirements: &'input [Proposition],
    original_semantic_axioms: &'input [Proposition],
    goal: Proposition,
    requirements: Vec<Proposition>,
    semantic_axioms: Vec<Proposition>,
}

impl CheckedPredicateDenotations<'_> {
    pub fn goal(&self) -> &Proposition {
        &self.goal
    }

    pub fn requirements(&self) -> &[Proposition] {
        &self.requirements
    }

    pub fn semantic_axioms(&self) -> &[Proposition] {
        &self.semantic_axioms
    }

    pub fn check_certificate(
        &self,
        context: &PropositionContext,
        proof: &ProofNode,
    ) -> Result<(), PredicateDenotationError> {
        for proposition in once(self.original_goal)
            .chain(self.original_requirements)
            .chain(self.original_semantic_axioms)
        {
            context
                .validate(proposition)
                .map_err(PredicateDenotationError::Malformed)?;
        }
        check_certificate(
            context,
            &self.goal,
            &self.requirements,
            &self.semantic_axioms,
            proof,
        )
        .map_err(PredicateDenotationError::Proof)
    }
}

pub fn check_predicate_denotations<'input>(
    context: &PropositionContext,
    goal: &'input Proposition,
    requirements: &'input [Proposition],
    semantic_axioms: &'input [Proposition],
) -> Result<CheckedPredicateDenotations<'input>, PredicateDenotationError> {
    checked_denotations(
        context,
        goal,
        requirements,
        semantic_axioms,
        |proposition, budget| normalize(proposition, budget, 0),
    )
}

pub fn check_predicate_denotations_with_value_equalities<'input>(
    context: &PropositionContext,
    goal: &'input Proposition,
    requirements: &'input [Proposition],
    semantic_axioms: &'input [Proposition],
) -> Result<CheckedPredicateDenotations<'input>, PredicateDenotationError> {
    let equalities = value_equalities::ValueEqualities::from_semantic_axioms(semantic_axioms);
    checked_denotations(
        context,
        goal,
        requirements,
        semantic_axioms,
        |proposition, budget| transport_denotation(context, proposition, &equalities, budget),
    )
}

/// A single ordered roster checked in its original value and place context.
/// It supplies candidate substitutions only; the caller still proves arrivals.
/// Each query charges the entire roster against its own traversal budget.
pub struct CheckedValueEquations<'input> {
    context: &'input PropositionContext,
    equalities: value_equalities::ValueEqualities<'input>,
    cost: Budget,
}

impl<'input> CheckedValueEquations<'input> {
    pub fn check(
        context: &'input PropositionContext,
        equations: impl IntoIterator<Item = &'input Proposition>,
    ) -> Result<Self, PredicateDenotationError> {
        let mut cost = Budget::default();
        let equalities = checked_value_equalities(context, equations, &mut cost)?;
        Ok(Self {
            context,
            equalities,
            cost,
        })
    }

    pub fn substitute(&self, goal: &Proposition) -> Result<Proposition, PredicateDenotationError> {
        substitute_value_equalities(
            self.context,
            goal,
            &self.equalities,
            &mut self.goal_budget(goal)?,
        )
    }

    pub fn denotation(&self, goal: &Proposition) -> Result<Proposition, PredicateDenotationError> {
        transport_denotation(
            self.context,
            goal,
            &self.equalities,
            &mut self.goal_budget(goal)?,
        )
    }

    fn goal_budget(&self, goal: &Proposition) -> Result<Budget, PredicateDenotationError> {
        let mut budget = checked_goal(self.context, goal)?;
        budget.include(&self.cost)?;
        Ok(budget)
    }
}

/// Owned counterpart of [`CheckedValueEquations`] for callers that cache a
/// fixed roster of checked value equations across many queries without
/// re-validating, re-budgeting, or re-indexing those equations on every query.
pub struct OwnedCheckedValueEquations {
    equalities: value_equalities::OwnedValueEqualities,
    cost: Budget,
}

impl OwnedCheckedValueEquations {
    pub fn check(
        context: &PropositionContext,
        equations: Vec<Proposition>,
    ) -> Result<Self, PredicateDenotationError> {
        if equations.is_empty() {
            return Err(PredicateDenotationError::InvalidValueEquality);
        }
        let mut cost = Budget::default();
        for equation in &equations {
            cost.proposition(equation, 0)?;
            context
                .validate(equation)
                .map_err(PredicateDenotationError::Malformed)?;
            if !matches!(equation, Proposition::Equal(subject, _) if value_equalities::is_definition_subject(subject))
            {
                return Err(PredicateDenotationError::InvalidValueEquality);
            }
        }
        let equalities = value_equalities::OwnedValueEqualities::from_checked_equations(equations);
        Ok(Self { equalities, cost })
    }

    pub fn denotation(
        &self,
        context: &PropositionContext,
        goal: &Proposition,
    ) -> Result<Proposition, PredicateDenotationError> {
        let mut budget = checked_goal(context, goal)?;
        budget.include(&self.cost)?;
        transport_denotation(context, goal, &self.equalities, &mut budget)
    }
}

/// Substitute exact scalar definitions without normalizing Boolean structure.
/// A join may retain that structure as a reusable predicate; its arrivals
/// still require proofs. This query supplies no evidence for its equations.
pub fn check_value_equality_substitution<'input>(
    context: &PropositionContext,
    goal: &Proposition,
    equations: impl IntoIterator<Item = &'input Proposition>,
) -> Result<Proposition, PredicateDenotationError> {
    let mut budget = checked_goal(context, goal)?;
    let equalities = checked_value_equalities(context, equations, &mut budget)?;
    substitute_value_equalities(context, goal, &equalities, &mut budget)
}

fn substitute_value_equalities(
    context: &PropositionContext,
    goal: &Proposition,
    equalities: &impl value_equalities::EqualityLookup,
    budget: &mut Budget,
) -> Result<Proposition, PredicateDenotationError> {
    let (substituted, changed) =
        value_equalities::proposition_with_changed(equalities, goal, budget, 0)?;
    if changed {
        context
            .validate(&substituted)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    budget.proposition(&substituted, 0)?;
    Ok(substituted)
}

pub fn check_value_equality_denotation<'input>(
    context: &PropositionContext,
    goal: &Proposition,
    equations: impl IntoIterator<Item = &'input Proposition>,
) -> Result<Proposition, PredicateDenotationError> {
    let mut budget = checked_goal(context, goal)?;
    let equalities = checked_value_equalities(context, equations, &mut budget)?;
    transport_denotation(context, goal, &equalities, &mut budget)
}

fn checked_goal(
    context: &PropositionContext,
    goal: &Proposition,
) -> Result<Budget, PredicateDenotationError> {
    let mut budget = Budget::default();
    budget.proposition(goal, 0)?;
    context
        .validate(goal)
        .map_err(PredicateDenotationError::Malformed)?;
    Ok(budget)
}

fn checked_value_equalities<'input>(
    context: &PropositionContext,
    equations: impl IntoIterator<Item = &'input Proposition>,
    budget: &mut Budget,
) -> Result<value_equalities::ValueEqualities<'input>, PredicateDenotationError> {
    let mut checked_equations = Vec::new();
    for equation in equations {
        budget.proposition(equation, 0)?;
        context
            .validate(equation)
            .map_err(PredicateDenotationError::Malformed)?;
        if !matches!(equation, Proposition::Equal(subject, _) if value_equalities::is_definition_subject(subject))
        {
            return Err(PredicateDenotationError::InvalidValueEquality);
        }
        checked_equations.push(equation);
    }
    if checked_equations.is_empty() {
        return Err(PredicateDenotationError::InvalidValueEquality);
    }
    Ok(value_equalities::ValueEqualities::from_semantic_axioms(
        checked_equations,
    ))
}

fn transport_denotation(
    context: &PropositionContext,
    proposition: &Proposition,
    equalities: &impl value_equalities::EqualityLookup,
    budget: &mut Budget,
) -> Result<Proposition, PredicateDenotationError> {
    let (transported, changed) =
        value_equalities::proposition_with_changed(equalities, proposition, budget, 0)?;
    if changed {
        context
            .validate(&transported)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    let normalized = normalize(&transported, budget, 0)?;
    budget.proposition(&normalized, 0)?;
    if normalized != transported {
        context
            .validate(&normalized)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    Ok(normalized)
}

fn normalize(
    proposition: &Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<Proposition, PredicateDenotationError> {
    budget.step(depth)?;
    if let Some(denotation) = closed_integer_relation(proposition) {
        return Ok(denotation);
    }
    match proposition {
        // Two float literals are identical exactly when their bits are.
        Proposition::DeclarationIdentity(clause)
            if clause.raw_float_literal_identity().is_some() =>
        {
            Ok(match clause.raw_float_literal_identity() {
                Some(true) => Proposition::Truth,
                _ => Proposition::Falsehood,
            })
        }
        // An input is identical to itself.
        Proposition::DeclarationIdentity(clause)
            if clause.is_portable()
                && clause.values.get(clause.left as usize)
                    == clause.values.get(clause.right as usize) =>
        {
            Ok(Proposition::Truth)
        }
        Proposition::Equal(left, right) if left.scalar_type() == ScalarType::Boolean => {
            boolean_equality(left, right, true, budget, depth + 1)
        }
        Proposition::Equal(left, right) => Ok(equality(left.clone(), right.clone())),
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            let conjunction = matches!(proposition, Proposition::Conjunction(_));
            let children = children
                .iter()
                .map(|child| normalize(child, budget, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(connective(children, conjunction))
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let mut premise = normalize(premise, budget, depth + 1)?;
            let conclusion = normalize(conclusion, budget, depth + 1)?;
            // IEEE comparison kinds include their exact logical complements.
            // Keep that predicate as the canonical leaf, including for NaN;
            // logical negation never reverses a positive order relation.
            if conclusion == Proposition::Falsehood
                && let Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left,
                    right,
                } = &mut premise
            {
                Ok(Proposition::ScalarIeeeFloatComparison {
                    kind: kind.negated(),
                    format: *format,
                    left: std::mem::replace(left, ScalarTerm::Boolean(false)),
                    right: std::mem::replace(right, ScalarTerm::Boolean(false)),
                })
            } else {
                Ok(Proposition::Implication {
                    premise: Box::new(premise),
                    conclusion: Box::new(conclusion),
                })
            }
        }
        other => Ok(other.clone()),
    }
}

/// The denotation of a comparison between two integer literals on one closed carrier.
pub fn closed_integer_relation(proposition: &Proposition) -> Option<Proposition> {
    let (left, right) = match proposition {
        semantic_vocabulary::ordered_comparison_operands!(left, right) => (left, right),
        _ => return None,
    };
    let literal =
        |term: &ScalarTerm| matches!(term, semantic_vocabulary::scalar_integer_literal!());
    if !literal(left) || !literal(right) {
        return None;
    }
    let ordering = crate::kernel::compare_integer_literals(left, right)?;
    let holds = match proposition {
        Proposition::Equal(..) => ordering.is_eq(),
        Proposition::LessThan(..) => ordering.is_lt(),
        Proposition::LessOrEqual(..) => !ordering.is_gt(),
        _ => return None,
    };
    Some(if holds {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    })
}

fn boolean_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    positive: bool,
    budget: &mut Budget,
    depth: usize,
) -> Result<Proposition, PredicateDenotationError> {
    budget.step(depth)?;
    if left == right {
        return Ok(if positive {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    if let ScalarTerm::Boolean(value) = left {
        return boolean(right, positive == *value, budget, depth + 1);
    }
    if let ScalarTerm::Boolean(value) = right {
        return boolean(left, positive == *value, budget, depth + 1);
    }
    if positive && boolean_atom(left) && boolean_atom(right) {
        return Ok(equality(left.clone(), right.clone()));
    }
    let same_true = connective(
        vec![
            boolean(left, true, budget, depth + 1)?,
            boolean(right, positive, budget, depth + 1)?,
        ],
        true,
    );
    let same_false = connective(
        vec![
            boolean(left, false, budget, depth + 1)?,
            boolean(right, !positive, budget, depth + 1)?,
        ],
        true,
    );
    Ok(connective(vec![same_true, same_false], false))
}

fn boolean_atom(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value {
            scalar_type: ScalarType::Boolean,
            ..
        } | ScalarTerm::BooleanField { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
    )
}

fn boolean(
    term: &ScalarTerm,
    positive: bool,
    budget: &mut Budget,
    depth: usize,
) -> Result<Proposition, PredicateDenotationError> {
    budget.step(depth)?;
    if let Some(comparison) = comparison_with_representable_literal(term) {
        return boolean(&comparison, positive, budget, depth + 1);
    }
    if let Some(proposition) = term.mathematical_comparison(positive) {
        return normalize(&proposition, budget, depth + 1);
    }
    match term {
        ScalarTerm::IntegerEqual { left, right, .. }
        | ScalarTerm::IntegerLessThan { left, right, .. }
        | ScalarTerm::IntegerLessOrEqual { left, right, .. }
            if left.scalar_type() != right.scalar_type() =>
        {
            Ok(equality(term.clone(), ScalarTerm::Boolean(positive)))
        }
        ScalarTerm::Boolean(value) => Ok(if *value == positive {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        }),
        ScalarTerm::BooleanNot { operand } => boolean(operand, !positive, budget, depth + 1),
        ScalarTerm::BooleanEqual { left, right } => {
            boolean_equality(left, right, positive, budget, depth + 1)
        }
        ScalarTerm::IntegerEqual { left, right, .. } => {
            if positive {
                normalize(&equality(*left.clone(), *right.clone()), budget, depth + 1)
            } else {
                Ok(connective(
                    vec![
                        normalize(
                            &Proposition::LessThan(*left.clone(), *right.clone()),
                            budget,
                            depth + 1,
                        )?,
                        normalize(
                            &Proposition::LessThan(*right.clone(), *left.clone()),
                            budget,
                            depth + 1,
                        )?,
                    ],
                    false,
                ))
            }
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => normalize(
            &if positive {
                Proposition::LessThan(*left.clone(), *right.clone())
            } else {
                Proposition::LessOrEqual(*right.clone(), *left.clone())
            },
            budget,
            depth + 1,
        ),
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => normalize(
            &if positive {
                Proposition::LessOrEqual(*left.clone(), *right.clone())
            } else {
                Proposition::LessThan(*right.clone(), *left.clone())
            },
            budget,
            depth + 1,
        ),
        _ => Ok(equality(term.clone(), ScalarTerm::Boolean(positive))),
    }
}

fn equality(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    if left <= right {
        Proposition::Equal(left, right)
    } else {
        Proposition::Equal(right, left)
    }
}

fn connective(children: Vec<Proposition>, conjunction: bool) -> Proposition {
    let mut flattened = Vec::new();
    for mut child in children {
        match &mut child {
            Proposition::Falsehood if conjunction => return Proposition::Falsehood,
            Proposition::Truth if !conjunction => return Proposition::Truth,
            Proposition::Truth | Proposition::Falsehood => {}
            Proposition::Conjunction(children) if conjunction => {
                flattened.extend(std::mem::take(children));
            }
            Proposition::Disjunction(children) if !conjunction => {
                flattened.extend(std::mem::take(children));
            }
            _ => flattened.push(child),
        }
    }
    flattened.sort_unstable();
    flattened.dedup();
    match flattened.len() {
        0 => {
            if conjunction {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            }
        }
        1 => flattened.pop().expect("one normalized connective child"),
        _ => {
            if conjunction {
                Proposition::Conjunction(flattened)
            } else {
                Proposition::Disjunction(flattened)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PredicateDenotationError {
    ResourceLimitExceeded,
    CyclicValueEquality,
    InvalidValueEquality,
    Malformed(PropositionError),
    Proof(ProofError),
}

impl From<closed_predicates::PredicateSizeLimit> for PredicateDenotationError {
    fn from(_: closed_predicates::PredicateSizeLimit) -> Self {
        Self::ResourceLimitExceeded
    }
}

impl From<&'static str> for PredicateDenotationError {
    fn from(reason: &'static str) -> Self {
        Self::Malformed(PropositionError::InvalidFloatMeaningClause(reason))
    }
}

crate::debug_display!(PredicateDenotationError);

impl std::error::Error for PredicateDenotationError {}

fn comparison_with_representable_literal(term: &ScalarTerm) -> Option<ScalarTerm> {
    let (kind, left, right) = match term {
        ScalarTerm::IntegerEqual { left, right, .. } => (0, left.as_ref(), right.as_ref()),
        ScalarTerm::IntegerLessThan { left, right, .. } => (1, left.as_ref(), right.as_ref()),
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => (2, left.as_ref(), right.as_ref()),
        _ => return None,
    };
    let (ScalarType::Integer(left_type), ScalarType::Integer(right_type)) =
        (left.scalar_type(), right.scalar_type())
    else {
        return None;
    };
    if left_type == right_type {
        return None;
    }
    let (carrier, left, right) = if let ScalarTerm::Integer { value, .. } = right {
        (
            left_type,
            left.clone(),
            ScalarTerm::integer(
                left_type,
                right_type.exact_cast_value_to(left_type, *value)?,
            )
            .ok()?,
        )
    } else if let ScalarTerm::Integer { value, .. } = left {
        (
            right_type,
            ScalarTerm::integer(
                right_type,
                left_type.exact_cast_value_to(right_type, *value)?,
            )
            .ok()?,
            right.clone(),
        )
    } else {
        return None;
    };
    match kind {
        0 => ScalarTerm::integer_equal(carrier, left, right),
        1 => ScalarTerm::integer_less_than(carrier, left, right),
        _ => ScalarTerm::integer_less_or_equal(carrier, left, right),
    }
    .ok()
}

#[cfg(test)]
mod value_equality_tests;

#[cfg(test)]
mod ieee_tests;
