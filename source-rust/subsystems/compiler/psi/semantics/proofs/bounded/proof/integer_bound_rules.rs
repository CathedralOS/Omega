// Local checkers for integer affine, exact-definition, cast-chain, and correlated forbidden-root bound rules.

use super::dispatched_rule;
use super::integer_math_normalization::{lower_integer_math_literal, lower_integer_math_relation};
use super::{AcceptanceBuilder, AcceptedProofRule, ProofError, RuleScope};
use crate::{
    CheckedIntegerCastChain, CheckedIntegerCorrelatedForbiddenRoots,
    IntegerAffineBoundConversionError, IntegerAffineWitness, IntegerCastBoundConversionError,
    IntegerCorrelatedForbiddenRootWitness, check_integer_affine_bound_conversion,
    check_integer_affine_witness, check_integer_affine_witness_with_premise,
    check_integer_cast_bound_conversion, check_integer_cast_chain_witness,
    check_integer_correlated_forbidden_root_conversion,
    check_integer_correlated_forbidden_root_witness, integer_affine_truth_bounds,
    integer_cast_truth_bounds, map_integer_affine_bound,
};
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::{IntegerMathTerm, Proposition, PropositionContext, ScalarTerm, ValueId};
use terminal_psi::{ProofNode, ProofRule};

pub(crate) fn affine_bound_relation(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    root_bound: &Proposition,
    witness: &IntegerAffineWitness,
    conclusion: &Proposition,
) -> Result<(AcceptedProofRule, Vec<usize>), ProofError> {
    let form = check_integer_affine_witness_with_premise(
        context,
        semantic_axioms,
        witness,
        Some(root_bound),
    )
    .map_err(ProofError::IntegerAffineWitness)?;
    let rule = if form.is_remainder_within_dividend() {
        AcceptedProofRule::IntegerRemainderWithinDividend
    } else if form.is_quotient_at_most_dividend() {
        AcceptedProofRule::IntegerQuotientAtMostDividend
    } else if form.is_bitwise_within_prefix(root_bound) {
        AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix
    } else if form.is_multiple_remainder() {
        AcceptedProofRule::IntegerMultipleRemainder
    } else {
        AcceptedProofRule::IntegerAffineBound
    };
    let lowered_conclusion = lower_integer_math_relation(conclusion);
    let normalized_conclusion = lowered_conclusion.as_ref().unwrap_or(conclusion);
    if *root_bound == Proposition::Truth {
        let bounds =
            integer_affine_truth_bounds(&form).map_err(ProofError::IntegerAffineBoundConversion)?;
        if !bounds.contains(normalized_conclusion) {
            return Err(ProofError::IntegerAffineBoundConversion(
                IntegerAffineBoundConversionError::ConclusionMismatch,
            ));
        }
    } else {
        check_integer_affine_bound_conversion(&form, root_bound, normalized_conclusion)
            .map_err(ProofError::IntegerAffineBoundConversion)?;
    }
    if witness.definition_axioms.is_empty() {
        return Ok((rule, Vec::new()));
    }
    let cited_capacity =
        witness.definition_axioms.len() + witness.literal_axioms.iter().flatten().count();
    let mut cited = Vec::with_capacity(cited_capacity);
    for (&definition_index, &literal_index) in witness
        .definition_axioms
        .iter()
        .zip(&witness.literal_axioms)
    {
        if let Some(index) = literal_index {
            if index >= semantic_axioms.len() {
                return Err(ProofError::UnknownSemanticAxiom(index));
            }
            cited.push(index);
        }
        if definition_index >= semantic_axioms.len() {
            return Err(ProofError::UnknownSemanticAxiom(definition_index));
        }
        cited.push(definition_index);
    }
    Ok((rule, cited))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExactDefinitionOperation {
    Add,
    Subtract,
}

impl ExactDefinitionOperation {
    fn definition_label(self) -> &'static str {
        match self {
            Self::Add => "integer exact-add definition",
            Self::Subtract => "integer exact-subtract definition",
        }
    }

    fn type_label(self) -> &'static str {
        match self {
            Self::Add => "integer exact-add definition type",
            Self::Subtract => "integer exact-subtract definition type",
        }
    }

    fn mapped_label(self) -> &'static str {
        match self {
            Self::Add => "integer exact-add mapped bound",
            Self::Subtract => "integer exact-subtract mapped bound",
        }
    }

    fn literal_label(self) -> &'static str {
        match self {
            Self::Add => "integer exact-add mapped literal",
            Self::Subtract => "integer exact-subtract mapped literal",
        }
    }

    fn operands(self, expression: &ScalarTerm) -> Option<(IntegerType, &ScalarTerm)> {
        match (self, expression) {
            (
                Self::Add,
                ScalarTerm::ExactIntegerAdd {
                    scalar_type, left, ..
                },
            )
            | (
                Self::Subtract,
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type, left, ..
                },
            ) => Some((*scalar_type, left.as_ref())),
            _ => None,
        }
    }

    fn is_mapped_term(self, term: &IntegerMathTerm) -> bool {
        matches!(
            (self, term),
            (Self::Add, IntegerMathTerm::Add(_, _))
                | (Self::Subtract, IntegerMathTerm::Subtract(_, _))
        )
    }
}

pub(crate) fn exact_definition_bound_relation(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    left_bound: &Proposition,
    right_bound: &Proposition,
    definition_axiom: usize,
    conclusion: &Proposition,
    operation: ExactDefinitionOperation,
) -> Result<(), ProofError> {
    let definition = semantic_axioms
        .get(definition_axiom)
        .ok_or(ProofError::UnknownSemanticAxiom(definition_axiom))?;
    context
        .validate(definition)
        .map_err(ProofError::MalformedProposition)?;
    let Proposition::Equal(first, second) = definition else {
        return Err(ProofError::RulePremiseMismatch(
            operation.definition_label(),
        ));
    };
    let (output, expression, scalar_type, left) = if matches!(first, ScalarTerm::Value { .. })
        && let Some((scalar_type, left)) = operation.operands(second)
    {
        (first, second, scalar_type, left)
    } else if matches!(second, ScalarTerm::Value { .. })
        && let Some((scalar_type, left)) = operation.operands(first)
    {
        (second, first, scalar_type, left)
    } else {
        return Err(ProofError::RulePremiseMismatch(
            operation.definition_label(),
        ));
    };
    if !scalar_type.is_computational()
        || output.scalar_type() != semantic_vocabulary::ScalarType::Integer(scalar_type)
    {
        return Err(ProofError::RulePremiseMismatch(operation.type_label()));
    }
    let witness = IntegerAffineWitness {
        root: left.clone(),
        target: expression.clone(),
        definition_axioms: Vec::new(),
        literal_axioms: Vec::new(),
    };
    let form = check_integer_affine_witness(context, semantic_axioms, &witness)
        .map_err(ProofError::IntegerAffineWitness)?;
    let evidence = Proposition::Conjunction(vec![left_bound.clone(), right_bound.clone()]);
    let mapped = map_integer_affine_bound(&form, &evidence)
        .map_err(ProofError::IntegerAffineBoundConversion)?;
    let Proposition::IntegerMathLessOrEqual(mapped_left, mapped_right) = &mapped else {
        return Err(ProofError::RulePremiseMismatch(operation.mapped_label()));
    };
    let (literal, lower) = match (mapped_left, mapped_right) {
        (literal, term) if operation.is_mapped_term(term) => (literal, true),
        (term, literal) if operation.is_mapped_term(term) => (literal, false),
        _ => {
            return Err(ProofError::RulePremiseMismatch(operation.mapped_label()));
        }
    };
    let literal = lower_integer_math_literal(literal, scalar_type)
        .ok_or(ProofError::RulePremiseMismatch(operation.literal_label()))?;
    let matches_conclusion = match conclusion {
        Proposition::LessOrEqual(left, right) if lower => *left == literal && right == output,
        Proposition::LessOrEqual(left, right) => left == output && *right == literal,
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    };
    if !matches_conclusion {
        return Err(ProofError::IntegerAffineBoundConversion(
            IntegerAffineBoundConversionError::ConclusionMismatch,
        ));
    }
    Ok(())
}

pub(super) fn check_integer_exact_definition_bound(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    let (left_bound, right_bound, definition_axiom, operation, rule) = match &proof.rule {
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => (
            left_bound,
            right_bound,
            definition_axiom,
            ExactDefinitionOperation::Add,
            AcceptedProofRule::IntegerExactAddDefinitionBound,
        ),
        ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => (
            left_bound,
            right_bound,
            definition_axiom,
            ExactDefinitionOperation::Subtract,
            AcceptedProofRule::IntegerExactSubtractDefinitionBound,
        ),
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::FloatIntegerConversion { .. }
        | ProofRule::ValueEqualityTransport { .. }
        | ProofRule::PredicateDenotation { .. }
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::ConjunctionIntroduction(_)
        | ProofRule::ConjunctionElimination { .. }
        | ProofRule::DisjunctionIntroduction { .. }
        | ProofRule::DisjunctionElimination { .. }
        | ProofRule::ImplicationIntroduction { .. }
        | ProofRule::ImplicationElimination { .. }
        | ProofRule::EqualityTransitivity { .. }
        | ProofRule::EqualitySymmetry { .. }
        | ProofRule::IntegerOrderWeakening { .. }
        | ProofRule::IntegerOrderDiscreteness { .. }
        | ProofRule::IntegerMathOrderTranslation { .. }
        | ProofRule::IntegerMultiplyOrder { .. }
        | ProofRule::IntegerOrderAntisymmetry { .. }
        | ProofRule::IntegerSubtractOrder { .. }
        | ProofRule::IntegerAddOrder { .. }
        | ProofRule::IntegerSubtractAntitone { .. }
        | ProofRule::IntegerLessOrEqualTransitivity { .. }
        | ProofRule::IntegerStrictOrderTransitivity { .. }
        | ProofRule::IntegerOrderSubstitution { .. }
        | ProofRule::IntegerAffineBound { .. }
        | ProofRule::IntegerCastBound { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | ProofRule::IntegerPowerOfTwoOrder { .. }
        | ProofRule::IeeeFloatOrderChain(_)
        | ProofRule::FloatMeaningNormalization(_)
        | ProofRule::IntegerMathRemainderZero(_) => {
            unreachable!("dispatched check_integer_exact_definition_bound")
        }
    };
    let RuleScope {
        context,
        semantic_axioms,
        ..
    } = *scope;
    acceptance.rules.insert(rule);
    exact_definition_bound_relation(
        context,
        semantic_axioms,
        &left_bound.conclusion,
        &right_bound.conclusion,
        *definition_axiom,
        &proof.conclusion,
        operation,
    )?;
    record_cited_axioms(acceptance, semantic_axioms, [*definition_axiom]);
    Ok(())
}

pub(crate) fn cast_bound_relation(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    root_bound: &Proposition,
    witness: &crate::IntegerCastChainWitness,
    conclusion: &Proposition,
) -> Result<(Vec<usize>, CheckedIntegerCastChain), ProofError> {
    let chain = check_integer_cast_chain_witness(context, semantic_axioms, witness)
        .map_err(ProofError::IntegerCastChainWitness)?;
    let lowered_conclusion = lower_integer_math_relation(conclusion);
    let normalized_conclusion = lowered_conclusion.as_ref().unwrap_or(conclusion);
    if *root_bound == Proposition::Truth {
        let bounds =
            integer_cast_truth_bounds(&chain).map_err(ProofError::IntegerCastBoundConversion)?;
        if !bounds.contains(normalized_conclusion) {
            return Err(ProofError::IntegerCastBoundConversion(
                IntegerCastBoundConversionError::ConclusionLiteralMismatch,
            ));
        }
    } else {
        check_integer_cast_bound_conversion(&chain, root_bound, normalized_conclusion)
            .map_err(ProofError::IntegerCastBoundConversion)?;
    }
    if let Some(&bad) = witness
        .definition_axioms
        .iter()
        .find(|&&index| index >= semantic_axioms.len())
    {
        return Err(ProofError::UnknownSemanticAxiom(bad));
    }
    Ok((witness.definition_axioms.clone(), chain))
}

pub(super) fn check_integer_cited_bound(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    let RuleScope {
        context,
        semantic_axioms,
        ..
    } = *scope;
    let conclusion = &proof.conclusion;
    let cited = match &proof.rule {
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            let (rule, cited) = affine_bound_relation(
                context,
                semantic_axioms,
                &root_bound.conclusion,
                witness,
                conclusion,
            )?;
            acceptance.rules.insert(rule);
            cited
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            acceptance.rules.insert(AcceptedProofRule::IntegerCastBound);
            let (cited, _chain) = cast_bound_relation(
                context,
                semantic_axioms,
                &root_bound.conclusion,
                witness,
                conclusion,
            )?;
            cited
        }
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::FloatIntegerConversion { .. }
        | ProofRule::ValueEqualityTransport { .. }
        | ProofRule::PredicateDenotation { .. }
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::ConjunctionIntroduction(_)
        | ProofRule::ConjunctionElimination { .. }
        | ProofRule::DisjunctionIntroduction { .. }
        | ProofRule::DisjunctionElimination { .. }
        | ProofRule::ImplicationIntroduction { .. }
        | ProofRule::ImplicationElimination { .. }
        | ProofRule::EqualityTransitivity { .. }
        | ProofRule::EqualitySymmetry { .. }
        | ProofRule::IntegerOrderWeakening { .. }
        | ProofRule::IntegerOrderDiscreteness { .. }
        | ProofRule::IntegerMathOrderTranslation { .. }
        | ProofRule::IntegerMultiplyOrder { .. }
        | ProofRule::IntegerOrderAntisymmetry { .. }
        | ProofRule::IntegerSubtractOrder { .. }
        | ProofRule::IntegerAddOrder { .. }
        | ProofRule::IntegerSubtractAntitone { .. }
        | ProofRule::IntegerLessOrEqualTransitivity { .. }
        | ProofRule::IntegerStrictOrderTransitivity { .. }
        | ProofRule::IntegerOrderSubstitution { .. }
        | ProofRule::IntegerExactAddDefinitionBound { .. }
        | ProofRule::IntegerExactSubtractDefinitionBound { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | ProofRule::IntegerPowerOfTwoOrder { .. }
        | ProofRule::IeeeFloatOrderChain(_)
        | ProofRule::FloatMeaningNormalization(_)
        | ProofRule::IntegerMathRemainderZero(_) => {
            unreachable!("dispatched check_integer_cited_bound")
        }
    };
    record_cited_axioms(acceptance, semantic_axioms, cited);
    Ok(())
}

fn record_cited_axioms(
    acceptance: &mut AcceptanceBuilder,
    semantic_axioms: &[Proposition],
    cited: impl IntoIterator<Item = usize>,
) {
    for index in cited {
        let proposition = semantic_axioms
            .get(index)
            .expect("the relation bounds-checked every cited index");
        acceptance.record_semantic_axiom(index, proposition);
    }
}

#[derive(Debug, Default)]
pub(crate) struct CorrelatedCitations {
    pub semantic_axioms: Vec<usize>, // Definition and literal axiom indices cited by dividend/divisor branches.
    pub assumptions: Vec<usize>, // Lower/upper bound assumption indices (offset-adjusted past `semantic_axioms`).
}

pub(crate) fn correlated_forbidden_roots_relation(
    context: &PropositionContext,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    witness: &IntegerCorrelatedForbiddenRootWitness,
    conclusion: &Proposition,
) -> Result<(CorrelatedCitations, CheckedIntegerCorrelatedForbiddenRoots), ProofError> {
    // The witness indexes into a single concatenated ledger `[semantic_axioms.., assumptions..]`.
    // Requiring `definition_axiom_count == semantic_axioms.len()` pins the split boundary so
    // definition steps cannot read assumptions and bound citations cannot read semantic axioms.
    if witness.definition_axiom_count != semantic_axioms.len() {
        return Err(ProofError::IntegerCorrelatedForbiddenRootDefinitionBoundary);
    }
    let mut ledger = Vec::with_capacity(semantic_axioms.len() + assumptions.len());
    ledger.extend_from_slice(semantic_axioms);
    ledger.extend_from_slice(assumptions);
    let checked = check_integer_correlated_forbidden_root_witness(
        context,
        &ledger,
        machine_parameter_values,
        witness,
    )
    .map_err(ProofError::IntegerCorrelatedForbiddenRootWitness)?;
    check_integer_correlated_forbidden_root_conversion(&checked, conclusion)
        .map_err(ProofError::IntegerCorrelatedForbiddenRootConversion)?;

    let semantic_capacity = [&witness.dividend, &witness.divisor]
        .into_iter()
        .map(|branch| {
            branch.steps.len()
                + branch
                    .steps
                    .iter()
                    .filter(|step| step.literal_axiom.is_some())
                    .count()
        })
        .sum();
    let mut citations = CorrelatedCitations {
        semantic_axioms: Vec::with_capacity(semantic_capacity),
        assumptions: Vec::with_capacity(2),
    };
    for branch in [&witness.dividend, &witness.divisor] {
        for step in &branch.steps {
            if let Some(index) = step.literal_axiom {
                if index >= semantic_axioms.len() {
                    return Err(ProofError::UnknownSemanticAxiom(index));
                }
                citations.semantic_axioms.push(index);
            }
            let index = step.definition_axiom;
            if index >= semantic_axioms.len() {
                return Err(ProofError::UnknownSemanticAxiom(index));
            }
            citations.semantic_axioms.push(index);
        }
    }
    let (lower_bound, upper_bound) = checked.bound_axioms();
    for ledger_index in [lower_bound, upper_bound] {
        let index = ledger_index
            .checked_sub(semantic_axioms.len())
            .ok_or(ProofError::IntegerCorrelatedForbiddenRootRequirementBoundary)?;
        if index >= assumptions.len() {
            return Err(ProofError::UnknownAssumption(index));
        }
        citations.assumptions.push(index);
    }
    Ok((citations, checked))
}

pub(super) fn check_integer_correlated_forbidden_roots(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::IntegerCorrelatedForbiddenRoots { witness } => IntegerCorrelatedForbiddenRoots);
    let RuleScope {
        context,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        ..
    } = *scope;
    let combined_assumptions: Vec<Proposition>;
    let assumption_slice = if assumptions.local.is_empty() {
        assumptions.ambient
    } else {
        let mut combined = Vec::with_capacity(assumptions.ambient.len() + assumptions.local.len());
        combined.extend_from_slice(assumptions.ambient);
        combined.extend(assumptions.local.iter().copied().cloned());
        combined_assumptions = combined;
        &combined_assumptions
    };
    let (citations, _) = correlated_forbidden_roots_relation(
        context,
        assumption_slice,
        semantic_axioms,
        machine_parameter_values,
        witness,
        &proof.conclusion,
    )?;
    record_cited_axioms(acceptance, semantic_axioms, citations.semantic_axioms);
    for index in citations.assumptions {
        let proposition = assumptions
            .get(index)
            .expect("the relation bounds-checked every cited index");
        acceptance.record_assumption(index, proposition);
    }
    Ok(())
}
