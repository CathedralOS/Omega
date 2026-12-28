// Crate entry point for checking bounded Psi proof obligations against their
// supplied evidence.
//
// We wire together four layers and re-export their public surface: `admission`
// checks that an obligation's evidence route is authorized, `kernel` decides
// primitive judgments directly, `proof` validates `ProofNode` trees and
// integer/float domain rules, and `bounded_denotation` elaborates covered proof
// evidence into `mathematical_kernel` terms so the mathematical core independently
// re-checks the judgment.
//
// Scope boundary: this crate verifies supplied evidence and translates covered
// rule families into the mathematical core. It does not search for proofs,
// synthesize witnesses, or execute programs.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "admission/admission.rs"]
pub(crate) mod admission;
#[path = "bounded_denotation/bounded_denotation.rs"]
mod bounded_denotation;
#[cfg(test)]
mod bounded_observations;
#[path = "proof/classicality.rs"]
mod classicality;
#[path = "floating_point/integer_conversion/integer_conversion.rs"]
mod float_integer;
#[path = "integer_rules/affine/affine.rs"]
mod integer_affine;
pub use float_integer::{
    FloatIntegerError, check_float_integer_conversion, check_integer_float_exact,
    closed_float_integer_relation, float_integer_conversion_substitution,
    float_integer_equality_subject,
};
#[path = "floating_point/meaning/meaning.rs"]
mod float_meaning;
#[path = "floating_point/comparison/comparison.rs"]
mod ieee_float_rules;
#[path = "integer_rules/integer_rules.rs"]
mod integer_rules;
#[path = "kernel/kernel.rs"]
mod kernel;
mod mismatch;
#[path = "predicate_denotation/predicate_denotation.rs"]
mod predicate_denotation;
pub use mismatch::StatementMismatch;
#[path = "proof/proof.rs"]
mod proof;
pub(crate) mod term_matchers;
#[cfg(test)]
pub(crate) mod test_dsl;

pub use admission::{
    AcceptedFact, AcceptedFactRoute, AdmissionEvidence, AdmissionKind, AuthorizedAdmission,
    EvidenceError, EvidenceRoute, Obligation, ObligationClass, ProofEvidenceEnvelope,
    ProofSystemMarker, verify_obligation, verify_obligation_with_machine_parameters,
    verify_proof_evidence_borrowed,
};
pub use bounded_denotation::online_stream::{
    OnlineProofRule, OnlineProofStream, verify_online_proof_stream,
};
pub use bounded_denotation::{
    BoundedDenotation, BoundedDenotationError, BoundedImplicationType, BoundedTheorem,
    BoundedTheoremError, DataFieldShape, DataSubject, DataSubjectShape, SourceContentTheory,
    SourceIntegerPositions, SourceIntegerTheory, SourceIntegerVocabulary,
    denote_bounded_implication_type, denote_bounded_proof_evidence, verify_bounded_proof_evidence,
    verify_bounded_theorem,
};
pub use classicality::ProofRuleFoundation;
pub use closed_predicates::{PredicateBudget, closed_guard, closed_guard_with};
pub use float_meaning::{
    FloatMeaningNormalizationError, check_float_meaning_normalization,
    float_comparison_representatives,
};
pub use integer_rules::closed_integer::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
    compare_integer_math_terms,
};
pub use integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitness,
    IntegerAffineWitnessError, check_integer_affine_bound_conversion, check_integer_affine_witness,
    check_integer_affine_witness_with_premise, integer_affine_truth_bounds,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
pub use integer_rules::integer_cast::{
    CheckedIntegerCastChain, IntegerCastBoundConversionError, IntegerCastChainWitness,
    IntegerCastChainWitnessError, check_integer_cast_bound_conversion,
    check_integer_cast_chain_witness, integer_cast_truth_bounds,
};
pub use integer_rules::integer_forbidden_root::{
    CheckedIntegerCorrelatedForbiddenRoots, CorrelatedAffineBranch, CorrelatedAffineBranchWitness,
    CorrelatedAffineStepWitness, IntegerCorrelatedForbiddenRootConversionError,
    IntegerCorrelatedForbiddenRootWitness, IntegerCorrelatedForbiddenRootWitnessError,
    check_integer_correlated_forbidden_root_conversion,
    check_integer_correlated_forbidden_root_witness,
};
pub use integer_rules::integer_shift::{
    CheckedIntegerShiftChain, CheckedIntegerShiftStep, IntegerShiftChainWitness,
    IntegerShiftChainWitnessError, IntegerShiftDirection, IntegerShiftStepWitness,
    check_integer_shift_chain_witness,
};
pub use integer_rules::open_terms::{
    IntegerMathNormalForm, integer_math_normal_form, integer_subject_offset,
};
pub use kernel::{
    KernelError, MAX_GUARDED_WORD_GUARDS, MAX_GUARDED_WORD_INPUTS, PrimitiveJudgment,
    decide_primitive,
};
pub use mathematical_kernel::{
    Budget, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration, DeclarationKind,
    EquivalenceProofs, GenericPlainData, GenericPlainField, Level, MathematicalProofEvidence,
    MathematicalProofEvidenceBatchError, PlainData, PlainField, QUOTIENT, QUOTIENT_BETA,
    QUOTIENT_BOX_PROP, QUOTIENT_COVERAGE, QUOTIENT_EFFECTIVE, QUOTIENT_ELIM, QUOTIENT_ID_CANCEL,
    QUOTIENT_ID_SYM, QUOTIENT_ID_TRANS, QUOTIENT_IND_PROP, QUOTIENT_IS_SET, QUOTIENT_LIFT,
    QUOTIENT_LIFT_BETA, QUOTIENT_PROJECT, QUOTIENT_PROP_IS_SET, QUOTIENT_SET, QUOTIENT_SOUND,
    QUOTIENT_TRANSPORT, QUOTIENT_TRANSPORT_CONST, QUOTIENT_UNIQUE, QuotientFamily, Signature,
    SignatureCheckError, Sort, Term, TermArena, TermHandle, argument_error_pair_pattern,
    assumption_closure, check_signature, check_signature_with_attribution, check_type, convertible,
    convertible_retaining, declare_inductive_family, declare_mutual_inductive_family,
    extend_signature, infer_sort, infer_type, instantiate, instantiate_levels,
    judgment_assumption_closure, proof_evidence_assumption_closure, quotient_scheme, shift,
    substitute, universe_parameter_arity, verify_mathematical_proof_evidence,
    verify_mathematical_proof_evidence_batch, weak_head_normalize, weak_head_normalize_retaining,
};
pub use predicate_denotation::{
    CheckedPredicateDenotations, CheckedValueEquations, OwnedCheckedValueEquations,
    PredicateDenotationError, check_predicate_denotations,
    check_predicate_denotations_with_value_equalities, check_predicate_evaluation_size,
    check_value_equality_denotation, check_value_equality_substitution, closed_integer_relation,
};
pub use proof::subtract_antitone::{UnsignedDifference, unsigned_difference};
pub use proof::{
    AcceptedPremise, AcceptedProofRule, MathematicalCoreDecision, MathematicalJudgmentReceipt,
    ProofError, ProofEvidenceAcceptance, ProofNode, ProofRule, accept_proof_evidence,
    accept_proof_evidence_over_data, accept_proof_evidence_with_machine_parameters,
    case_exhaustion_cases, check_proof_evidence, lift_exact_integer_order,
    lift_fixed_integer_relation, lower_integer_math_literal, lower_integer_math_relation,
};

/// Build a proof evidence record candidate for the other spelling of a fixed integer relation.
/// A directly cited assumption or axiom can carry the requested conclusion. A
/// derived relation first enters the premise context with its existing proof.
/// Proof evidence admission checks the equivalence in either case.
pub fn restate_integer_relation(
    goal: semantic_vocabulary::Proposition,
    proof: ProofNode,
    assumptions: usize,
) -> ProofNode {
    use semantic_vocabulary::Proposition;

    if matches!(
        proof.rule,
        ProofRule::Assumption { .. } | ProofRule::SemanticAxiom { .. }
    ) {
        return ProofNode {
            conclusion: goal,
            rule: proof.rule,
        };
    }
    ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ImplicationElimination {
            implication: std::sync::Arc::new(ProofNode {
                conclusion: Proposition::Implication {
                    premise: Box::new(proof.conclusion.clone()),
                    conclusion: Box::new(goal.clone()),
                },
                rule: ProofRule::ImplicationIntroduction {
                    body: std::sync::Arc::new(ProofNode {
                        conclusion: goal,
                        rule: ProofRule::Assumption { index: assumptions },
                    }),
                },
            }),
            premise: std::sync::Arc::new(proof),
        },
    }
}

#[cfg(test)]
pub(crate) fn forge_term_and_assert_rejected(denoted: &mut BoundedDenotation) -> TermHandle {
    let evidence = denoted.proof_evidence.term;
    denoted.proof_evidence.term = denoted.arena.insert(Term::TwoZero);
    assert!(
        verify_mathematical_proof_evidence(
            &mut denoted.arena,
            &denoted.proof_evidence,
            &mut Budget::default()
        )
        .is_err()
    );
    evidence
}

#[cfg(test)]
pub(crate) fn correlated_step(
    definition_axiom: usize,
    literal_axiom: Option<usize>,
) -> CorrelatedAffineStepWitness {
    CorrelatedAffineStepWitness {
        definition_axiom,
        literal_axiom,
    }
}

#[cfg(test)]
pub(crate) fn value_context(
    scalar: semantic_vocabulary::ScalarType,
    values: u64,
) -> semantic_vocabulary::PropositionContext {
    semantic_vocabulary::PropositionContext::from_value_types(
        (1..=values).map(|id| (semantic_vocabulary::ValueId::new(id).unwrap(), scalar)),
    )
    .unwrap()
}

#[cfg(test)]
pub(crate) fn affine_witness(
    root: semantic_vocabulary::ScalarTerm,
    target: semantic_vocabulary::ScalarTerm,
    definition_axioms: Vec<usize>,
    literal_axioms: Vec<Option<usize>>,
) -> IntegerAffineWitness {
    IntegerAffineWitness {
        root,
        target,
        definition_axioms,
        literal_axioms,
    }
}

#[cfg(test)]
macro_rules! proof_node {
    ($conclusion:expr => $rule:expr) => {
        ProofNode {
            conclusion: $conclusion,
            rule: $rule,
        }
    };
}
#[cfg(test)]
pub(crate) use proof_node;

macro_rules! debug_display {
    ($type:ty) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                std::fmt::Debug::fmt(self, formatter)
            }
        }
    };
}
pub(crate) use debug_display;

macro_rules! checked_axiom {
    ($error:path) => {
        fn checked_axiom<'a>(
            context: &semantic_vocabulary::PropositionContext,
            semantic_axioms: &'a [semantic_vocabulary::Proposition],
            index: usize,
        ) -> Result<&'a semantic_vocabulary::Proposition, $error> {
            let proposition = semantic_axioms
                .get(index)
                .ok_or(<$error>::UnknownSemanticAxiom(index))?;
            context
                .validate(proposition)
                .map_err(<$error>::MalformedProposition)?;
            Ok(proposition)
        }
    };
}
pub(crate) use checked_axiom;

pub use proof::equality_rules::closed_projection_comparison;
pub use proof::math_remainder_zero::check as check_math_remainder_zero;

/// Release thread-local proof verification and traversal scratch retained on this thread.
pub fn purge_thread_local_scratch() {
    bounded_denotation::purge_thread_local_scratch();
    proof::purge_thread_local_scratch();
    mathematical_kernel::purge_thread_local_scratch();
}
