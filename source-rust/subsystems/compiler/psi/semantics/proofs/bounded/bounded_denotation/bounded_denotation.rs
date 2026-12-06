/*
    Denotation and elaboration of bounded `ProofNode` certificates into the
    common mathematical core: propositional connectives, Boolean case analysis,
    value-equality transport, signed binary numerals, and table-driven integer
    arithmetic and order laws.

    Every covered certificate elaborates into a `Term` judgment and is
    re-decided through `verify_mathematical_certificate`.
*/

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use arena::HandleKeyMap;
use bignum::BigInt;
use mathematical_kernel::{
    Budget, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration, Level,
    MathematicalCertificate, Signature, Sort, Term, TermArena, TermHandle,
    certificate_assumption_closure_count, infer_sort, shift, substitute,
    verify_mathematical_certificate, weak_head_normalize_retaining,
};
use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentTerm, IntegerCarrier, IntegerMathLiteral,
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext,
    ScalarTerm, ScalarType, ValueId,
};

use crate::kernel::{KernelError, decide_primitive};
use crate::proof::integer_math_normalization::{
    lift_fixed_integer_relation, propositions_match_under_integer_math_normalization,
};
use crate::proof::{
    AcceptedPremise, AcceptedProofRule, MathematicalJudgmentReceipt, PremiseRoster, ProofError,
    ProofNode, ProofRule, add_order, equality_rules, integer_bound_rules, integer_order_rules,
    order_discreteness, strict_order_transitivity, subtract_antitone, subtract_order,
};
use crate::term_matchers::{
    TermMatcher, exact_integer_add, exact_integer_subtract, is_math_add, is_math_multiply,
    is_math_subtract,
};
use crate::{
    CheckedIntegerCastChain, CheckedIntegerCorrelatedForbiddenRoots, ClosedIntegerEvaluator,
    CorrelatedAffineBranchWitness, IntegerAffineWitness, IntegerCorrelatedForbiddenRootWitness,
};

const MAX_ELABORATION_NODES: u64 = 1 << 16;

mod data_subjects;
#[cfg(test)]
#[path = "tests/law_arithmetic.rs"]
mod law_arithmetic;
mod theorems;
pub use data_subjects::{DataFieldShape, DataSubject, DataSubjectShape};
pub use theorems::{
    BoundedImplicationType, BoundedTheorem, BoundedTheoremError, denote_bounded_implication_type,
    verify_bounded_theorem,
};

pub struct BoundedDenotation {
    pub arena: TermArena,
    pub certificate: MathematicalCertificate,
    pub rules: Vec<AcceptedProofRule>,
    pub assumptions: Vec<AcceptedPremise>,
    pub semantic_axioms: Vec<AcceptedPremise>,
}

impl BoundedDenotation {
    pub fn receipt(&self) -> MathematicalJudgmentReceipt {
        MathematicalJudgmentReceipt::for_certificate(&self.arena, &self.certificate)
    }
}

impl MathematicalJudgmentReceipt {
    /// Emit a receipt only after the kernel checks the complete certificate.
    pub fn verify(
        arena: &mut TermArena,
        certificate: &MathematicalCertificate,
        budget: &mut Budget,
    ) -> Result<Self, CoreError> {
        verify_mathematical_certificate(arena, certificate, budget)?;
        Ok(Self::for_certificate(arena, certificate))
    }

    fn for_certificate(arena: &TermArena, certificate: &MathematicalCertificate) -> Self {
        let sat = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
        MathematicalJudgmentReceipt {
            declarations: sat(certificate.signature.len()),
            assumption_closure: sat(certificate_assumption_closure_count(arena, certificate)),
            context_depth: sat(certificate.context.len()),
            arena_slots: sat(arena.len()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundedDenotationError {
    Certificate(ProofError),
    Unsupported(&'static str),
    Kernel(CoreError),
    DepthLimitExceeded,
}

crate::debug_display!(BoundedDenotationError);
impl std::error::Error for BoundedDenotationError {}

pub fn denote_bounded_certificate(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    denote_bounded_certificate_with_machine_parameters(
        Denotation::new(),
        context,
        goal,
        assumptions,
        semantic_axioms,
        &BTreeSet::new(),
        proof,
        false,
    )
}

/// Check a closed derivation over a theorem's subjects with each sum input
/// bound to its declaration, so that its case tests compute and a case
/// exhaustion is derived by the sum's recursor.
pub(crate) fn verify_bounded_certificate_over_data(
    context: &PropositionContext,
    goal: &Proposition,
    data_subjects: &[DataSubject],
    proof: &ProofNode,
    budget: &mut Budget,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    let mut denotation = Denotation::new();
    for subject in data_subjects {
        denotation.declare_data_subject(subject)?;
    }
    let mut denoted = denote_bounded_certificate_with_machine_parameters(
        denotation,
        context,
        goal,
        &[],
        &[],
        &BTreeSet::new(),
        proof,
        false,
    )?;
    verify_mathematical_certificate(&mut denoted.arena, &denoted.certificate, budget)
        .map_err(BoundedDenotationError::Kernel)?;
    Ok(denoted)
}

#[allow(clippy::too_many_arguments)]
fn denote_bounded_certificate_with_machine_parameters(
    denotation: Denotation,
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &BTreeSet<ValueId>,
    proof: &ProofNode,
    prevalidated: bool,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    #[cfg(test)]
    crate::bounded_observations::record_denotation();
    let mut elab = Elaboration::new(
        denotation,
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        prevalidated,
    )?;
    let term = elab.node(proof)?;
    if proof.conclusion != *goal {
        return Err(BoundedDenotationError::Certificate(
            ProofError::CertificateConclusionMismatch(crate::StatementMismatch::between(
                goal,
                &proof.conclusion,
            )),
        ));
    }
    Ok(elab.finish(term))
}

pub fn verify_bounded_certificate(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
    budget: &mut Budget,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    verify_bounded_certificate_with_machine_parameters(
        context,
        goal,
        assumptions,
        semantic_axioms,
        &BTreeSet::new(),
        proof,
        budget,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_bounded_certificate_with_machine_parameters(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &BTreeSet<ValueId>,
    proof: &ProofNode,
    budget: &mut Budget,
    prevalidated: bool,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    let mut denoted = denote_bounded_certificate_with_machine_parameters(
        Denotation::new(),
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
        prevalidated,
    )?;
    verify_mathematical_certificate(&mut denoted.arena, &denoted.certificate, budget)
        .map_err(BoundedDenotationError::Kernel)?;
    Ok(denoted)
}

#[path = "arithmetic/bounds.rs"]
mod arithmetic_bounds;
#[path = "arithmetic/bitwise_prefix.rs"]
mod bitwise_prefix;
#[path = "propositions/booleans.rs"]
mod booleans;
mod denotation;
mod elaboration;
#[path = "propositions/equality.rs"]
mod equality;
#[path = "arithmetic/forbidden_root_chains.rs"]
mod forbidden_root_chains;
#[path = "propositions/logical.rs"]
mod logical;
#[path = "arithmetic/multiple_remainder.rs"]
mod multiple_remainder;
#[path = "arithmetic/numerals.rs"]
mod numerals;
mod source_theories;
mod vocabulary;

use arithmetic_bounds::BINARY_BOUND_SPECS;
use denotation::Denotation;
use elaboration::Elaboration;
use numerals::NumeralPositions;
pub use source_theories::{
    SourceContentTheory, SourceIntegerPositions, SourceIntegerTheory, SourceIntegerVocabulary,
};
#[cfg(test)]
use vocabulary::DIV_BOUND_FORMULAS;
use vocabulary::{
    ArithKind, ArithPolicy, BinaryOp, CORE_LAW_FORMULAS, CoreLaw, IntegerOperation,
    IntegerRelation, MathTermKey, NumeralCtor, QUOT_BOUND_FORMULAS, RelOp, ShiftOp, UnaryOp,
    affine_carrier_endpoint_equality, affine_root_premise, affine_witness_root_expression,
    eval_closed_math, integer_parts, integer_value_of, magnitude_bits, math_less_or_equal_sides,
    math_literal_value, propositions_match, round_trip_endpoints, signed_literal,
    unbounded_integer,
};

#[cfg(test)]
#[path = "tests/utilities.rs"]
pub(crate) mod test_utilities;

#[cfg(test)]
impl BoundedDenotation {
    fn denotation_forged_falsehood(&mut self) -> TermHandle {
        let two = self.arena.insert(Term::Two);
        let z = self.arena.insert(Term::TwoZero);
        let o = self.arena.insert(Term::TwoOne);
        self.arena.insert(Term::Id {
            ty: two,
            left: z,
            right: o,
        })
    }
}

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;
