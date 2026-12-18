// Local checkers for primitive judgments, premise citations (`Assumption`/`SemanticAxiom`), and propositional connectives.

use super::dispatched_rule;
use super::integer_math_normalization::propositions_match_under_integer_math_normalization;
use super::{AcceptanceBuilder, AcceptedProofRule, ProofError, RuleScope};
use semantic_vocabulary::Proposition;
use terminal_psi::{ProofNode, ProofRule};

pub(super) fn check_primitive(
    _scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::Primitive(judgment) => Primitive);
    // `traversal::check_node` already validated `proof.conclusion` on entry
    // (`cites_validated_premise` is always false for `ProofRule::Primitive`).
    crate::kernel::decide_validated_primitive(&proof.conclusion, *judgment)
        .map_err(ProofError::PrimitiveJudgment)
}

pub(super) fn check_semantic_axiom(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::SemanticAxiom { index } => SemanticAxiom);
    let RuleScope {
        semantic_axioms, ..
    } = *scope;
    let axiom = semantic_axioms
        .get(*index)
        .ok_or(ProofError::UnknownSemanticAxiom(*index))?;
    if !propositions_match_under_integer_math_normalization(axiom, &proof.conclusion) {
        return Err(ProofError::SemanticAxiomConclusionMismatch(
            *index,
            crate::StatementMismatch::between(&proof.conclusion, axiom),
        ));
    }
    acceptance.record_semantic_axiom(*index, axiom);
    Ok(())
}

pub(super) fn check_assumption(
    scope: &RuleScope<'_>,
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::Assumption { index } => Assumption);
    let RuleScope { assumptions, .. } = *scope;
    let assumption = assumptions
        .get(*index)
        .ok_or(ProofError::UnknownAssumption(*index))?;
    if !propositions_match_under_integer_math_normalization(assumption, &proof.conclusion) {
        return Err(ProofError::AssumptionConclusionMismatch(
            *index,
            crate::StatementMismatch::between(&proof.conclusion, assumption),
        ));
    }
    acceptance.record_assumption(*index, assumption);
    Ok(())
}

pub(super) fn check_conjunction_introduction(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::ConjunctionIntroduction(conjuncts) => ConjunctionIntroduction);
    let Proposition::Conjunction(expected) = &proof.conclusion else {
        return Err(ProofError::RuleConclusionMismatch(
            "conjunction introduction",
        ));
    };
    if expected.len() != conjuncts.len() {
        return Err(ProofError::ConjunctionArityMismatch);
    }
    for (expected, conjunct) in expected.iter().zip(conjuncts) {
        if &conjunct.conclusion != expected {
            return Err(ProofError::ConjunctConclusionMismatch);
        }
    }
    Ok(())
}

pub(super) fn check_conjunction_elimination(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::ConjunctionElimination { conjunction, conjunct } => ConjunctionElimination);
    let Proposition::Conjunction(conjuncts) = &conjunction.conclusion else {
        return Err(ProofError::RulePremiseMismatch("conjunction elimination"));
    };
    let selected = conjuncts
        .get(*conjunct)
        .ok_or(ProofError::UnknownConjunct(*conjunct))?;
    (selected == &proof.conclusion)
        .then_some(())
        .ok_or(ProofError::ConjunctConclusionMismatch)
}

pub(super) fn check_disjunction_introduction(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::DisjunctionIntroduction { disjunct, index } => DisjunctionIntroduction);
    let Proposition::Disjunction(disjuncts) = &proof.conclusion else {
        return Err(ProofError::RuleConclusionMismatch(
            "disjunction introduction",
        ));
    };
    let selected = disjuncts
        .get(*index)
        .ok_or(ProofError::UnknownDisjunct(*index))?;
    (selected == &disjunct.conclusion)
        .then_some(())
        .ok_or(ProofError::DisjunctConclusionMismatch)
}

pub(super) fn check_disjunction_elimination(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::DisjunctionElimination { disjunction, branches } => DisjunctionElimination);
    let Proposition::Disjunction(disjuncts) = &disjunction.conclusion else {
        return Err(ProofError::RulePremiseMismatch("disjunction elimination"));
    };
    if branches.len() != disjuncts.len() {
        return Err(ProofError::DisjunctionArityMismatch);
    }
    for branch in branches {
        if branch.conclusion != proof.conclusion {
            return Err(ProofError::DisjunctionBranchConclusionMismatch);
        }
    }
    Ok(())
}

pub(super) fn check_implication_introduction(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::ImplicationIntroduction { body } => ImplicationIntroduction);
    let Proposition::Implication { conclusion, .. } = &proof.conclusion else {
        return Err(ProofError::RuleConclusionMismatch(
            "implication introduction",
        ));
    };
    (&body.conclusion == conclusion.as_ref())
        .then_some(())
        .ok_or(ProofError::ImplicationConclusionMismatch)
}

pub(super) fn check_implication_elimination(
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    dispatched_rule!(proof, acceptance, ProofRule::ImplicationElimination { implication, premise } => ImplicationElimination);
    let Proposition::Implication {
        premise: required,
        conclusion,
    } = &implication.conclusion
    else {
        return Err(ProofError::RulePremiseMismatch("implication elimination"));
    };
    if premise.conclusion != **required {
        return Err(ProofError::ImplicationPremiseMismatch);
    }
    (&proof.conclusion == conclusion.as_ref())
        .then_some(())
        .ok_or(ProofError::ImplicationConclusionMismatch)
}
