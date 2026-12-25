// Checked denotation of boolean scalar predicate trees and value-equality chains into
// canonical `Proposition`s under explicit node and depth budgets.
//
// Every entry point validates its inputs against `PropositionContext` and charges them
// against a `Budget` before rewriting. `transport_denotation` runs in two copy-on-write
// passes: first `value_equalities::proposition_cow` substitutes cited `subject == rhs`
// definitions while guarding against cycles, then `normalize_cow` folds closed integer
// literal comparisons, flattens/sorts/dedups `Conjunction` and `Disjunction`, expands
// boolean equalities, and rewrites negated `ScalarIeeeFloatComparison` into its exact
// logical complement kind. Callers that query many goals against one fixed equation
// roster use `CheckedValueEquations` (borrowed) or `OwnedCheckedValueEquations` (owned)
// so we validate and index the roster once and add its precomputed `cost` to each goal's
// budget instead of re-walking the equations on every query.

// Scope boundary: we normalize predicate structure, but we never decide IEEE float
// relations (even on literals like `+0 == -0` or `NaN == NaN`, where a boolean decision
// would erase signed-zero or NaN semantics) and we never supply proof evidence for the
// substituted equations. Callers still prove arrivals and cite equations explicitly.

// Value-equality indexing and substitution live in `value_equalities.rs`; unit tests
// live in `value_equality_tests.rs` and `ieee_tests.rs`.

use semantic_vocabulary::{
    Proposition, PropositionContext, PropositionError, ScalarTerm, ScalarType,
};

use crate::{ProofError, ProofNode, check_proof_evidence};
use closed_predicates::PredicateBudget as Budget;

pub(crate) use semantic_vocabulary::{scalar_term_binary_operands, scalar_term_unary_operand};
use std::borrow::Cow;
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
    // Original slices retained so `check_proof_evidence` can re-validate them against the
    // caller's context before checking proof evidence on the denoted forms.
    original_goal: &'input Proposition,
    original_requirements: &'input [Proposition],
    original_semantic_axioms: &'input [Proposition],

    // Denoted forms passed to `check_proof_evidence`.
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

    pub fn check_proof_evidence(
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
        check_proof_evidence(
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
    cost: Budget, // Precomputed budget charge of the entire roster, added to each query.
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
    cost: Budget, // Precomputed budget charge of the owned roster, added to each query.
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
    let substituted = value_equalities::proposition_cow(equalities, goal, budget, 0)?;
    if matches!(substituted, Cow::Owned(_)) {
        context
            .validate(&substituted)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    budget.proposition(&substituted, 0)?;
    Ok(substituted.into_owned())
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
    let mut equalities = value_equalities::ValueEqualities::new();
    let mut any = false;
    for equation in equations {
        budget.proposition(equation, 0)?;
        context
            .validate(equation)
            .map_err(PredicateDenotationError::Malformed)?;
        if !matches!(equation, Proposition::Equal(subject, _) if value_equalities::is_definition_subject(subject))
        {
            return Err(PredicateDenotationError::InvalidValueEquality);
        }
        equalities.push_axiom(equation);
        any = true;
    }
    if !any {
        return Err(PredicateDenotationError::InvalidValueEquality);
    }
    equalities.finish();
    Ok(equalities)
}

fn transport_denotation(
    context: &PropositionContext,
    proposition: &Proposition,
    equalities: &impl value_equalities::EqualityLookup,
    budget: &mut Budget,
) -> Result<Proposition, PredicateDenotationError> {
    let transported = value_equalities::proposition_cow(equalities, proposition, budget, 0)?;
    if matches!(transported, Cow::Owned(_)) {
        context
            .validate(&transported)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    let (normalized, norm_changed) = normalize_cow(&transported, budget, 0)?;
    budget.proposition(&normalized, 0)?;
    if norm_changed {
        context
            .validate(&normalized)
            .map_err(PredicateDenotationError::Malformed)?;
    }
    match normalized {
        Cow::Owned(owned_prop) => Ok(owned_prop),
        Cow::Borrowed(_) => Ok(transported.into_owned()),
    }
}

fn normalize_cow<'a>(
    proposition: &'a Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<(Cow<'a, Proposition>, bool), PredicateDenotationError> {
    budget.step(depth)?;
    if let Some(denotation) = closed_integer_relation(proposition) {
        return Ok((Cow::Owned(denotation), true));
    }
    match proposition {
        Proposition::DeclarationIdentity(clause) => {
            // Two float literals are identical exactly when their bits are.
            if let Some(equal) = clause.raw_float_literal_identity() {
                return Ok((
                    Cow::Owned(if equal {
                        Proposition::Truth
                    } else {
                        Proposition::Falsehood
                    }),
                    true,
                ));
            }
            // An input is identical to itself.
            if clause.is_portable()
                && clause.values.get(clause.left as usize)
                    == clause.values.get(clause.right as usize)
            {
                return Ok((Cow::Owned(Proposition::Truth), true));
            }
            Ok((Cow::Borrowed(proposition), false))
        }
        Proposition::Equal(left, right) if left.scalar_type() == ScalarType::Boolean => {
            // Fast path: two distinct, already-ordered non-literal boolean atoms are already
            // canonical, so we skip constructing `boolean_equality`'s owned result.
            if boolean_atom(left)
                && boolean_atom(right)
                && !matches!(left, ScalarTerm::Boolean(_))
                && !matches!(right, ScalarTerm::Boolean(_))
                && left < right
            {
                budget.step(depth + 1)?;
                return Ok((Cow::Borrowed(proposition), false));
            }
            let normalized = boolean_equality(left, right, true, budget, depth + 1)?;
            let changed = &normalized != proposition;
            Ok((Cow::Owned(normalized), changed))
        }
        Proposition::Equal(left, right) => {
            if left <= right {
                Ok((Cow::Borrowed(proposition), false))
            } else {
                Ok((
                    Cow::Owned(Proposition::Equal(right.clone(), left.clone())),
                    true,
                ))
            }
        }
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            let conjunction = matches!(proposition, Proposition::Conjunction(_));
            let mut any_changed = false;
            let mut owned: Option<Vec<Proposition>> = None;
            // Track whether children are already flat, strictly sorted, and free of
            // Truth/Falsehood so canonical connectives return `Cow::Borrowed` without cloning.
            let mut already_canonical = children.len() >= 2;
            for (i, child) in children.iter().enumerate() {
                let (child_result, child_changed) = normalize_cow(child, budget, depth + 1)?;
                any_changed |= child_changed;
                if already_canonical {
                    let is_special = matches!(
                        child_result.as_ref(),
                        Proposition::Truth | Proposition::Falsehood
                    ) || (conjunction
                        && matches!(child_result.as_ref(), Proposition::Conjunction(_)))
                        || (!conjunction
                            && matches!(child_result.as_ref(), Proposition::Disjunction(_)));
                    if is_special || (i > 0 && &children[i - 1] >= child_result.as_ref()) {
                        already_canonical = false;
                    }
                }
                match (child_result, &mut owned) {
                    (Cow::Borrowed(_), None) => {}
                    (Cow::Borrowed(borrowed), Some(vec)) => vec.push(borrowed.clone()),
                    (Cow::Owned(owned_child), Some(vec)) => vec.push(owned_child),
                    (Cow::Owned(owned_child), None) => {
                        let mut vec = Vec::with_capacity(children.len());
                        vec.extend(children[..i].iter().cloned());
                        vec.push(owned_child);
                        owned = Some(vec);
                    }
                }
            }
            if !any_changed && already_canonical && owned.is_none() {
                Ok((Cow::Borrowed(proposition), false))
            } else {
                let vec = owned.unwrap_or_else(|| children.clone());
                let normalized = connective(vec, conjunction);
                let changed = any_changed || &normalized != proposition;
                Ok((Cow::Owned(normalized), changed))
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let (premise_result, premise_changed) = normalize_cow(premise, budget, depth + 1)?;
            let (child_result, conclusion_changed) = normalize_cow(conclusion, budget, depth + 1)?;
            let negate_ieee = matches!(child_result.as_ref(), Proposition::Falsehood)
                && matches!(
                    premise_result.as_ref(),
                    Proposition::ScalarIeeeFloatComparison { .. }
                );
            if !premise_changed && !conclusion_changed && !negate_ieee {
                return Ok((Cow::Borrowed(proposition), false));
            }
            let mut premise = premise_result.into_owned();
            let conclusion = child_result.into_owned();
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
                Ok((
                    Cow::Owned(Proposition::ScalarIeeeFloatComparison {
                        kind: kind.negated(),
                        format: *format,
                        left: std::mem::replace(left, ScalarTerm::Boolean(false)),
                        right: std::mem::replace(right, ScalarTerm::Boolean(false)),
                    }),
                    true,
                ))
            } else {
                Ok((
                    Cow::Owned(Proposition::Implication {
                        premise: Box::new(premise),
                        conclusion: Box::new(conclusion),
                    }),
                    true,
                ))
            }
        }
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => Ok((Cow::Borrowed(other), false)),
    }
}

fn normalize(
    proposition: &Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<Proposition, PredicateDenotationError> {
    normalize_cow(proposition, budget, depth)
        .map(|(normalized_prop, _)| normalized_prop.into_owned())
}

fn normalize_owned(
    proposition: Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<Proposition, PredicateDenotationError> {
    match normalize_cow(&proposition, budget, depth)? {
        (Cow::Owned(normalized_prop), _) => Ok(normalized_prop),
        (Cow::Borrowed(_), _) => Ok(proposition),
    }
}

#[derive(Clone, Copy)]
enum OrderedComparisonKind {
    Equal,
    LessThan,
    LessOrEqual,
}

#[inline]
fn closed_integer_relation_parts(
    kind: OrderedComparisonKind,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Option<Proposition> {
    let literal =
        |term: &ScalarTerm| matches!(term, semantic_vocabulary::scalar_integer_literal!());
    if !literal(left) || !literal(right) {
        return None;
    }
    let ordering = crate::kernel::compare_integer_literals(left, right)?;
    let holds = match kind {
        OrderedComparisonKind::Equal => ordering.is_eq(),
        OrderedComparisonKind::LessThan => ordering.is_lt(),
        OrderedComparisonKind::LessOrEqual => !ordering.is_gt(),
    };
    Some(if holds {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    })
}

/// The denotation of a comparison between two integer literals on one closed carrier.
pub fn closed_integer_relation(proposition: &Proposition) -> Option<Proposition> {
    let (kind, left, right) = match proposition {
        Proposition::Equal(left, right) => (OrderedComparisonKind::Equal, left, right),
        Proposition::LessThan(left, right) => (OrderedComparisonKind::LessThan, left, right),
        Proposition::LessOrEqual(left, right) => (OrderedComparisonKind::LessOrEqual, left, right),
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
    closed_integer_relation_parts(kind, left, right)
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
        return normalize_owned(proposition, budget, depth + 1);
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
                budget.step(depth + 1)?;
                if let Some(denotation) =
                    closed_integer_relation_parts(OrderedComparisonKind::Equal, left, right)
                {
                    Ok(denotation)
                } else {
                    Ok(equality(left.as_ref().clone(), right.as_ref().clone()))
                }
            } else {
                budget.step(depth + 1)?;
                let lt = if let Some(denotation) =
                    closed_integer_relation_parts(OrderedComparisonKind::LessThan, left, right)
                {
                    denotation
                } else {
                    Proposition::LessThan(left.as_ref().clone(), right.as_ref().clone())
                };
                budget.step(depth + 1)?;
                let gt = if let Some(denotation) =
                    closed_integer_relation_parts(OrderedComparisonKind::LessThan, right, left)
                {
                    denotation
                } else {
                    Proposition::LessThan(right.as_ref().clone(), left.as_ref().clone())
                };
                Ok(connective(vec![lt, gt], false))
            }
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => {
            budget.step(depth + 1)?;
            if positive {
                if let Some(denotation) =
                    closed_integer_relation_parts(OrderedComparisonKind::LessThan, left, right)
                {
                    Ok(denotation)
                } else {
                    Ok(Proposition::LessThan(
                        left.as_ref().clone(),
                        right.as_ref().clone(),
                    ))
                }
            } else if let Some(denotation) =
                closed_integer_relation_parts(OrderedComparisonKind::LessOrEqual, right, left)
            {
                Ok(denotation)
            } else {
                Ok(Proposition::LessOrEqual(
                    right.as_ref().clone(),
                    left.as_ref().clone(),
                ))
            }
        }
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
            budget.step(depth + 1)?;
            if positive {
                if let Some(denotation) =
                    closed_integer_relation_parts(OrderedComparisonKind::LessOrEqual, left, right)
                {
                    Ok(denotation)
                } else {
                    Ok(Proposition::LessOrEqual(
                        left.as_ref().clone(),
                        right.as_ref().clone(),
                    ))
                }
            } else if let Some(denotation) =
                closed_integer_relation_parts(OrderedComparisonKind::LessThan, right, left)
            {
                Ok(denotation)
            } else {
                Ok(Proposition::LessThan(
                    right.as_ref().clone(),
                    left.as_ref().clone(),
                ))
            }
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
        | ScalarTerm::IeeeFloatBits { .. } => {
            Ok(equality(term.clone(), ScalarTerm::Boolean(positive)))
        }
    }
}

fn equality(left: ScalarTerm, right: ScalarTerm) -> Proposition {
    if left <= right {
        Proposition::Equal(left, right)
    } else {
        Proposition::Equal(right, left)
    }
}

fn connective(mut children: Vec<Proposition>, conjunction: bool) -> Proposition {
    let needs_flatten = children.iter().any(|child| {
        matches!(child, Proposition::Truth | Proposition::Falsehood)
            || (conjunction && matches!(child, Proposition::Conjunction(_)))
            || (!conjunction && matches!(child, Proposition::Disjunction(_)))
    });
    let mut flattened = if !needs_flatten {
        children
    } else {
        let mut out = Vec::with_capacity(children.len());
        for mut child in children.drain(..) {
            match &mut child {
                Proposition::Falsehood if conjunction => return Proposition::Falsehood,
                Proposition::Truth if !conjunction => return Proposition::Truth,
                Proposition::Truth | Proposition::Falsehood => {}
                Proposition::Conjunction(nested) if conjunction => {
                    out.extend(std::mem::take(nested));
                }
                Proposition::Disjunction(nested) if !conjunction => {
                    out.extend(std::mem::take(nested));
                }
                Proposition::Atom(_)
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
                | Proposition::ModelSpecificWritten { .. } => out.push(child),
            }
        }
        out
    };
    if flattened.len() > 1 && !flattened.is_sorted() {
        flattened.sort_unstable();
    }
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
        | ScalarTerm::IeeeFloatBits { .. } => return None,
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
