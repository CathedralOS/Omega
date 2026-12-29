// Denotation and elaboration of bounded `ProofNode` evidence into the
// `mathematical_kernel`: propositional connectives, Boolean case analysis,
// value-equality transport, sum-input data subjects, IEEE float semantics,
// signed binary numerals, and table-driven integer arithmetic/order laws.
//
// Every covered proof elaborates into a `Term` judgment and is independently
// re-checked through `verify_mathematical_proof_evidence`. We expose two
// verification paths: `verify_bounded_proof_evidence_with_receipt` builds a
// fresh `Denotation` seeded from the smallest `CheckedIntegerPrefix` tier
// covering the proof and returns the full `BoundedDenotation`;
// `verify_bounded_proof_evidence_receipt_only` reuses a thread-local
// `PooledBoundedVerifier` (`BOUNDED_VERIFIER_POOL`) and verifies only the
// declaration delta past the checked prefix, avoiding prefix cloning and
// re-checking on every obligation. `required_integer_theory_tier` scans the
// goal, premises, and proof DAG to choose that prefix tier as a pure hint — if
// elaboration demands a higher layer later, `Denotation` appends it after the
// prefix and the delta verifier checks it.
//
// Scope boundary: any proof rule or operand shape without a checked kernel
// translation returns `BoundedDenotationError::Unsupported` rather than
// silently introducing an unchecked assumption.

use std::cmp::Ordering;
use std::collections::HashMap;

use bignum::BigInt;
use mathematical_kernel::{
    Budget, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration, Level,
    MathematicalProofEvidence, Signature, Sort, Term, TermArena, TermHandle, infer_sort,
    proof_evidence_assumption_closure_count, shift, substitute, verify_mathematical_proof_evidence,
    weak_head_normalize_retaining,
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
pub(crate) mod online_stream;
mod theorems;
pub use data_subjects::{DataFieldShape, DataSubject, DataSubjectShape};
pub use theorems::{
    BoundedImplicationType, BoundedTheorem, BoundedTheoremError, denote_bounded_implication_type,
    verify_bounded_theorem,
};

pub struct BoundedDenotation {
    pub arena: TermArena,
    pub proof_evidence: MathematicalProofEvidence,
    pub rules: Vec<AcceptedProofRule>,
    pub assumptions: Vec<AcceptedPremise>,
    pub semantic_axioms: Vec<AcceptedPremise>,
}

impl BoundedDenotation {
    pub fn receipt(&self) -> MathematicalJudgmentReceipt {
        MathematicalJudgmentReceipt::for_proof_evidence(&self.arena, &self.proof_evidence)
    }
}

impl MathematicalJudgmentReceipt {
    /// Emit a receipt only after the kernel checks the complete proof evidence.
    pub fn verify(
        arena: &mut TermArena,
        proof_evidence: &MathematicalProofEvidence,
        budget: &mut Budget,
    ) -> Result<Self, CoreError> {
        verify_mathematical_proof_evidence(arena, proof_evidence, budget)?;
        Ok(Self::for_proof_evidence(arena, proof_evidence))
    }

    fn for_proof_evidence(arena: &TermArena, proof_evidence: &MathematicalProofEvidence) -> Self {
        Self::with_assumption_closure(
            arena,
            proof_evidence,
            proof_evidence_assumption_closure_count(arena, proof_evidence),
        )
    }

    fn with_assumption_closure(
        arena: &TermArena,
        proof_evidence: &MathematicalProofEvidence,
        assumption_closure: usize,
    ) -> Self {
        Self::from_counts(
            proof_evidence.signature.len(),
            assumption_closure,
            proof_evidence.context.len(),
            arena.len(),
        )
    }

    fn from_counts(
        declarations: usize,
        assumption_closure: usize,
        context_depth: usize,
        arena_slots: usize,
    ) -> Self {
        let sat = |count: usize| u32::try_from(count).unwrap_or(u32::MAX);
        MathematicalJudgmentReceipt {
            declarations: sat(declarations),
            assumption_closure: sat(assumption_closure),
            context_depth: sat(context_depth),
            arena_slots: sat(arena_slots),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundedDenotationError {
    ProofEvidence(ProofError),
    Unsupported(&'static str),
    Kernel(CoreError),
    DepthLimitExceeded,
}

crate::debug_display!(BoundedDenotationError);
impl std::error::Error for BoundedDenotationError {}

pub fn denote_bounded_proof_evidence(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    denote_bounded_proof_evidence_with_machine_parameters(
        Denotation::new(),
        context,
        goal,
        assumptions,
        semantic_axioms,
        &[],
        proof,
        false,
    )
}

/// Check a closed derivation over a theorem's subjects with each sum input
/// bound to its declaration, so that its case tests compute and a case
/// exhaustion is derived by the sum's recursor.
pub(crate) fn verify_bounded_proof_evidence_over_data(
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
    let mut denoted = denote_bounded_proof_evidence_with_machine_parameters(
        denotation,
        context,
        goal,
        &[],
        &[],
        &[],
        proof,
        false,
    )?;
    verify_mathematical_proof_evidence(&mut denoted.arena, &denoted.proof_evidence, budget)
        .map_err(BoundedDenotationError::Kernel)?;
    Ok(denoted)
}

fn denote_bounded_proof_evidence_with_machine_parameters(
    denotation: Denotation,
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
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
        return Err(BoundedDenotationError::ProofEvidence(
            ProofError::ProofEvidenceConclusionMismatch(crate::StatementMismatch::between(
                goal,
                &proof.conclusion,
            )),
        ));
    }
    Ok(elab.finish(term))
}

pub fn verify_bounded_proof_evidence(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
    budget: &mut Budget,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    verify_bounded_proof_evidence_with_machine_parameters(
        context,
        goal,
        assumptions,
        semantic_axioms,
        &[],
        proof,
        budget,
        false,
    )
}

pub(crate) fn verify_bounded_proof_evidence_with_machine_parameters(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
    budget: &mut Budget,
    prevalidated: bool,
) -> Result<BoundedDenotation, BoundedDenotationError> {
    verify_bounded_proof_evidence_with_receipt(
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
        budget,
        prevalidated,
    )
    .map(|(denoted, _)| denoted)
}

pub(crate) fn verify_bounded_proof_evidence_with_receipt(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
    budget: &mut Budget,
    prevalidated: bool,
) -> Result<(BoundedDenotation, MathematicalJudgmentReceipt), BoundedDenotationError> {
    let prefix = required_integer_theory_tier(goal, assumptions, semantic_axioms, proof)
        .map(mathematical_kernel::arithmetic::CheckedIntegerPrefix::get);
    let denotation = match prefix {
        Some(prefix) => Denotation::from_checked_integer_prefix(prefix),
        None => Denotation::new(),
    };
    let mut denoted = denote_bounded_proof_evidence_with_machine_parameters(
        denotation,
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
        prevalidated,
    )?;
    let assumption_closure = match prefix {
        Some(prefix) => prefix
            .verify_proof_evidence_with_assumption_count(
                &mut denoted.arena,
                &denoted.proof_evidence,
                budget,
            )
            .map_err(BoundedDenotationError::Kernel)?,
        None => {
            verify_mathematical_proof_evidence(&mut denoted.arena, &denoted.proof_evidence, budget)
                .map_err(BoundedDenotationError::Kernel)?;
            proof_evidence_assumption_closure_count(&denoted.arena, &denoted.proof_evidence)
        }
    };
    let receipt = MathematicalJudgmentReceipt::with_assumption_closure(
        &denoted.arena,
        &denoted.proof_evidence,
        assumption_closure,
    );
    Ok((denoted, receipt))
}

// The online consumer still moves an owned signature into kernel evidence.
// Keep that interface at the pool boundary. The DAG verifier checks the
// borrowed delta before returning the workspace and never needs this copy.
struct PooledDenotation {
    state: Denotation,
    declarations: Vec<Declaration>,
    arena: TermArena,
}
impl PooledDenotation {
    fn new(state: Denotation) -> Self {
        Self {
            state,
            declarations: Vec::new(),
            arena: TermArena::new(),
        }
    }
    fn online(mut state: Denotation) -> Self {
        let declarations = std::mem::take(&mut state.declarations).into_vec();
        let arena = std::mem::take(&mut state.arena);
        Self {
            state,
            declarations,
            arena,
        }
    }
    fn restore(&mut self) {
        if !self.arena.is_empty() {
            self.state.arena = std::mem::take(&mut self.arena);
            *self.state.declarations.materialize_mut() = std::mem::take(&mut self.declarations);
        }
    }
    fn reset_for_checked_integer_prefix(
        &mut self,
        same_tier: bool,
        prefix: &'static mathematical_kernel::arithmetic::CheckedIntegerPrefix,
    ) {
        // A previous streaming result owns a contiguous prefix already.
        // Only the online consumer asks to retain that representation.
        let retain_owned = same_tier && !self.arena.is_empty();
        self.restore();
        self.state
            .reset_for_checked_integer_prefix(retain_owned, prefix);
    }
    fn reset_empty(&mut self) {
        self.restore();
        self.state.reset_empty();
    }
}
impl From<PooledDenotation> for Denotation {
    fn from(workspace: PooledDenotation) -> Self {
        workspace.state
    }
}

struct PooledBoundedVerifier {
    tier: Option<mathematical_kernel::arithmetic::IntegerTheoryTier>, // Prefix tier currently loaded in `denotation`.
    denotation: Option<PooledDenotation>, // Taken during elaboration and restored before drop.
    scratch: elaboration::ElaborationScratch, // Reusable buffers for context bindings and memo tables.
}

impl PooledBoundedVerifier {
    fn new() -> Self {
        Self {
            tier: None,
            denotation: Some(PooledDenotation::new(Denotation::new())),
            scratch: elaboration::ElaborationScratch::default(),
        }
    }
}

// One reusable verifier workspace per worker thread keeps peak TLS residency
// bounded during Stage 06 checking; switching integer-theory tiers resets
// `TermArena` in O(1) via its shared immutable frozen prefix.
std::thread_local! {
    static BOUNDED_VERIFIER_POOL: std::cell::RefCell<Option<PooledBoundedVerifier>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = BOUNDED_VERIFIER_POOL.try_with(|slot| {
        if let Ok(mut cell) = slot.try_borrow_mut() {
            cell.take();
        }
    });
}

struct BoundedVerifierGuard {
    verifier: Option<PooledBoundedVerifier>,
}

impl BoundedVerifierGuard {
    fn acquire() -> Self {
        let verifier = BOUNDED_VERIFIER_POOL
            .with(|slot| slot.borrow_mut().take())
            .unwrap_or_else(PooledBoundedVerifier::new);
        Self {
            verifier: Some(verifier),
        }
    }

    fn get_mut(&mut self) -> &mut PooledBoundedVerifier {
        self.verifier
            .as_mut()
            .expect("pooled bounded verifier stays live until drop")
    }
}

impl Drop for BoundedVerifierGuard {
    fn drop(&mut self) {
        // Return the verifier to this thread's single slot; `verify_bounded_proof_evidence_receipt_only`
        // resets `denotation` and `scratch` once on acquire so we avoid resetting twice per receipt.
        if let Some(mut verifier) = self.verifier.take()
            && verifier.denotation.is_some()
        {
            verifier.scratch.clear();
            let _ = BOUNDED_VERIFIER_POOL.try_with(|slot| {
                if let Ok(mut cell) = slot.try_borrow_mut()
                    && cell.is_none()
                {
                    *cell = Some(verifier);
                }
            });
        }
    }
}

/// Verifies `proof` through the mathematical core and returns only its
/// [`MathematicalJudgmentReceipt`], reusing the calling thread's denotation
/// workspace and verifying `CheckedIntegerPrefix` deltas directly without
/// copying or comparing the verified prefix declarations on every obligation.
pub(crate) fn verify_bounded_proof_evidence_receipt_only(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
    budget: &mut Budget,
    prevalidated: bool,
) -> Result<MathematicalJudgmentReceipt, BoundedDenotationError> {
    #[cfg(test)]
    crate::bounded_observations::record_denotation();
    let tier = required_integer_theory_tier(goal, assumptions, semantic_axioms, proof);
    let prefix = tier.map(mathematical_kernel::arithmetic::CheckedIntegerPrefix::get);
    let mut guard = BoundedVerifierGuard::acquire();
    let verifier = guard.get_mut();
    let mut workspace = verifier
        .denotation
        .take()
        .expect("pooled verifier holds a denotation");
    workspace.restore();
    let mut denotation = workspace.state;
    match prefix {
        Some(prefix) => denotation.reset_for_checked_integer_prefix(false, prefix),
        None => denotation.reset_empty(),
    }
    verifier.tier = tier;

    let scratch = std::mem::take(&mut verifier.scratch);
    let mut elab = Elaboration::uninitialized(
        denotation,
        scratch,
        context,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        prevalidated,
    );
    let elaborated = (|| {
        elab.initialize(goal)?;
        if proof.conclusion != *goal {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::ProofEvidenceConclusionMismatch(crate::StatementMismatch::between(
                    goal,
                    &proof.conclusion,
                )),
            ));
        }
        elab.root_goal_proof_addr = proof as *const ProofNode as usize;
        let term = elab.node(proof);
        elab.root_goal_proof_addr = 0;
        term
    })();
    let (denotation, scratch, expected) = elab.into_delta_parts();
    verifier.denotation = Some(PooledDenotation::new(denotation));
    verifier.scratch = scratch;
    let term = elaborated?;
    let denotation = &mut verifier
        .denotation
        .as_mut()
        .expect("pooled verifier holds a denotation")
        .state;

    match prefix {
        Some(prefix) => {
            let prefix_len = prefix.signature_len();
            debug_assert!(denotation.declarations.len() >= prefix_len);

            let assumption_closure = prefix
                .verify_delta_proof_evidence_with_assumption_count(
                    &mut denotation.arena,
                    denotation.declarations.delta_slice(prefix_len),
                    0,
                    &verifier.scratch.context_bindings,
                    term,
                    expected,
                    budget,
                )
                .map_err(BoundedDenotationError::Kernel)?;
            Ok(MathematicalJudgmentReceipt::from_counts(
                denotation.declarations.len(),
                assumption_closure,
                verifier.scratch.context_bindings.len(),
                denotation.arena.len(),
            ))
        }
        None => {
            let evidence = MathematicalProofEvidence {
                signature: std::mem::take(denotation.declarations.materialize_mut()),
                level_arity: 0,
                context: std::mem::take(&mut verifier.scratch.context_bindings),
                term,
                expected,
            };
            let verified =
                verify_mathematical_proof_evidence(&mut denotation.arena, &evidence, budget)
                    .map_err(BoundedDenotationError::Kernel);
            let receipt = verified.map(|()| {
                let assumption_closure =
                    proof_evidence_assumption_closure_count(&denotation.arena, &evidence);
                MathematicalJudgmentReceipt::with_assumption_closure(
                    &denotation.arena,
                    &evidence,
                    assumption_closure,
                )
            });
            *denotation.declarations.materialize_mut() = evidence.signature;
            verifier.scratch.context_bindings = evidence.context;
            receipt
        }
    }
}

/// Chooses the smallest kernel-checked [`IntegerTheoryTier`] prefix that covers
/// the integer operations and rules appearing in this proof evidence.
///
/// This is purely a performance hint: if elaboration requests an additional
/// integer layer not included in the chosen prefix, `Denotation` appends it
/// after the prefix and `CheckedIntegerPrefix::verify_proof_evidence` checks it.
/// Proof evidence records that do not touch integers return `None` and start with an
/// empty signature.
pub(super) fn required_integer_theory_tier_for_premises(
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
) -> Option<mathematical_kernel::arithmetic::IntegerTheoryTier> {
    required_integer_theory_tier_optional(goal, assumptions, semantic_axioms, None)
}

fn required_integer_theory_tier(
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
) -> Option<mathematical_kernel::arithmetic::IntegerTheoryTier> {
    required_integer_theory_tier_optional(goal, assumptions, semantic_axioms, Some(proof))
}

fn required_integer_theory_tier_optional(
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: Option<&ProofNode>,
) -> Option<mathematical_kernel::arithmetic::IntegerTheoryTier> {
    use crate::PrimitiveJudgment;
    use mathematical_kernel::arithmetic::IntegerTheoryTier;

    #[derive(Default)]
    struct TierNeeds {
        base: Option<IntegerTheoryTier>,
        div: bool,
        bitwise: bool,
        ieee_arith: bool,
        ieee_div_sqrt: bool,
    }

    impl TierNeeds {
        fn bump_base(&mut self, next: IntegerTheoryTier) {
            self.base = Some(match self.base {
                None => next,
                Some(prev) => prev.max(next),
            });
        }

        fn need(&mut self, next: IntegerTheoryTier) {
            match next {
                IntegerTheoryTier::Core
                | IntegerTheoryTier::Order
                | IntegerTheoryTier::Standard => self.bump_base(next),
                IntegerTheoryTier::Div => self.div = true,
                IntegerTheoryTier::Bitwise => self.bitwise = true,
                IntegerTheoryTier::DivBitwise => {
                    self.div = true;
                    self.bitwise = true;
                }
                IntegerTheoryTier::IeeeArith => self.ieee_arith = true,
                IntegerTheoryTier::IeeeDivSqrt => self.ieee_div_sqrt = true,
            }
        }

        fn resolve(self) -> Option<IntegerTheoryTier> {
            if self.ieee_div_sqrt || (self.ieee_arith && (self.div || self.bitwise)) {
                Some(IntegerTheoryTier::IeeeDivSqrt)
            } else if self.ieee_arith {
                Some(IntegerTheoryTier::IeeeArith)
            } else if self.div && self.bitwise {
                Some(IntegerTheoryTier::DivBitwise)
            } else if self.bitwise {
                Some(IntegerTheoryTier::Bitwise)
            } else if self.div {
                Some(IntegerTheoryTier::Div)
            } else {
                self.base
            }
        }
    }

    let mut needs = TierNeeds::default();

    fn scan_scalars(work: &mut Vec<&ScalarTerm>, needs: &mut TierNeeds) {
        use mathematical_kernel::arithmetic::IntegerTheoryTier;
        while let Some(term) = work.pop() {
            match term {
                ScalarTerm::IntegerBitwiseAnd { left, right, .. }
                | ScalarTerm::IntegerBitwiseOr { left, right, .. }
                | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
                    needs.need(IntegerTheoryTier::Bitwise);
                    work.push(left);
                    work.push(right);
                }
                ScalarTerm::IntegerBitwiseNot { operand, .. } => {
                    needs.need(IntegerTheoryTier::Bitwise);
                    work.push(operand);
                }
                ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
                | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
                | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
                | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                    needs.need(IntegerTheoryTier::Div);
                    work.push(value);
                    work.push(count);
                }
                ScalarTerm::ExactIntegerDivide { left, right, .. }
                | ScalarTerm::ExactIntegerRemainder { left, right, .. }
                | ScalarTerm::WrappingIntegerDivide { left, right, .. }
                | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
                | ScalarTerm::SaturatingIntegerRemainder { left, right, .. }
                | ScalarTerm::WrappingIntegerAdd { left, right, .. }
                | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                | ScalarTerm::WrappingIntegerMultiply { left, right, .. } => {
                    needs.need(IntegerTheoryTier::Div);
                    work.push(left);
                    work.push(right);
                }
                ScalarTerm::SaturatingIntegerAdd { left, right, .. }
                | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
                | ScalarTerm::SaturatingIntegerMultiply { left, right, .. }
                | ScalarTerm::ExactIntegerMultiply { left, right, .. }
                | ScalarTerm::IntegerEqual { left, right, .. }
                | ScalarTerm::IntegerLessThan { left, right, .. }
                | ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
                    needs.need(IntegerTheoryTier::Standard);
                    work.push(left);
                    work.push(right);
                }
                ScalarTerm::ExactIntegerAdd { left, right, .. }
                | ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                    needs.need(IntegerTheoryTier::Order);
                    work.push(left);
                    work.push(right);
                }
                ScalarTerm::IntegerWiden { operand, .. }
                | ScalarTerm::IntegerExactCast { operand, .. } => {
                    needs.need(IntegerTheoryTier::Core);
                    work.push(operand);
                }
                ScalarTerm::Integer { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::ViewExtent { .. } => {
                    needs.need(IntegerTheoryTier::Core);
                }
                ScalarTerm::Value { scalar_type, .. }
                | ScalarTerm::Application { scalar_type, .. } => match scalar_type {
                    ScalarType::Integer(_) => needs.need(IntegerTheoryTier::Core),
                    ScalarType::IeeeFloat(_) => needs.need(IntegerTheoryTier::IeeeArith),
                    ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                },
                ScalarTerm::StructuralRead {
                    path, scalar_type, ..
                } => {
                    match scalar_type {
                        ScalarType::Integer(_) => needs.need(IntegerTheoryTier::Core),
                        ScalarType::IeeeFloat(_) => needs.need(IntegerTheoryTier::IeeeArith),
                        ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                    }
                    for step in path {
                        if let semantic_vocabulary::ScalarReadProjection::Index(index) = step {
                            work.push(index);
                        }
                    }
                }
                ScalarTerm::DeclarationApplication {
                    arguments,
                    scalar_type,
                    ..
                } => {
                    match scalar_type {
                        ScalarType::Integer(_) => needs.need(IntegerTheoryTier::Core),
                        ScalarType::IeeeFloat(_) => needs.need(IntegerTheoryTier::IeeeArith),
                        ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                    }
                    work.extend(arguments.iter());
                }
                ScalarTerm::BooleanNot { operand } => {
                    work.push(operand);
                }
                ScalarTerm::IeeeFloatBits { operand, .. } => {
                    needs.need(IntegerTheoryTier::IeeeArith);
                    work.push(operand);
                }
                ScalarTerm::BooleanEqual { left, right } => {
                    work.push(left);
                    work.push(right);
                }
                ScalarTerm::IeeeFloatLiteral(_) | ScalarTerm::IeeeFloatField { .. } => {
                    needs.need(IntegerTheoryTier::IeeeArith);
                }
                ScalarTerm::BooleanField { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::ByteSequencePredicate { .. } => {}
            }
        }
    }

    fn scan_math<'a>(
        math_work: &mut Vec<&'a IntegerMathTerm>,
        scalar_work: &mut Vec<&'a ScalarTerm>,
        needs: &mut TierNeeds,
    ) {
        use mathematical_kernel::arithmetic::IntegerTheoryTier;
        while let Some(term) = math_work.pop() {
            match term {
                IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => {
                    needs.need(IntegerTheoryTier::Core);
                }
                IntegerMathTerm::Embed(scalar) => {
                    needs.need(IntegerTheoryTier::Core);
                    scalar_work.push(scalar);
                }
                IntegerMathTerm::Add(left, right) | IntegerMathTerm::Subtract(left, right) => {
                    needs.need(IntegerTheoryTier::Order);
                    math_work.push(left);
                    math_work.push(right);
                }
                IntegerMathTerm::Multiply(left, right)
                | IntegerMathTerm::ShiftLeft {
                    value: left,
                    count: right,
                } => {
                    needs.need(IntegerTheoryTier::Standard);
                    math_work.push(left);
                    math_work.push(right);
                }
                IntegerMathTerm::Quotient(left, right)
                | IntegerMathTerm::Remainder(left, right) => {
                    needs.need(IntegerTheoryTier::Div);
                    math_work.push(left);
                    math_work.push(right);
                }
            }
        }
        scan_scalars(scalar_work, needs);
    }

    fn scan_props<'a>(
        prop_work: &mut Vec<&'a Proposition>,
        scalar_work: &mut Vec<&'a ScalarTerm>,
        math_work: &mut Vec<&'a IntegerMathTerm>,
        needs: &mut TierNeeds,
    ) {
        use mathematical_kernel::arithmetic::IntegerTheoryTier;
        while let Some(prop) = prop_work.pop() {
            match prop {
                Proposition::LessThan(left_operand, right_operand)
                | Proposition::LessOrEqual(left_operand, right_operand) => {
                    needs.need(IntegerTheoryTier::Core);
                    scalar_work.push(left_operand);
                    scalar_work.push(right_operand);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::Equal(left_operand, right_operand) => {
                    scalar_work.push(left_operand);
                    scalar_work.push(right_operand);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::IntegerMathEqual(left_operand, right_operand)
                | Proposition::IntegerMathLessThan(left_operand, right_operand)
                | Proposition::IntegerMathLessOrEqual(left_operand, right_operand) => {
                    needs.need(IntegerTheoryTier::Core);
                    math_work.push(left_operand);
                    math_work.push(right_operand);
                    scan_math(math_work, scalar_work, needs);
                }
                Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                    needs.need(IntegerTheoryTier::IeeeArith);
                    scalar_work.push(left);
                    scalar_work.push(right);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::FloatIntegerConversion(conv) => {
                    needs.need(IntegerTheoryTier::IeeeArith);
                    scalar_work.push(&conv.source);
                    scalar_work.push(&conv.result);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::IeeeFloatIntegerExact { source, .. } => {
                    needs.need(IntegerTheoryTier::IeeeArith);
                    scalar_work.push(source);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::IntegerIeeeFloatExact { source, .. } => {
                    needs.need(IntegerTheoryTier::Standard);
                    scalar_work.push(source);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::Conjunction(items) | Proposition::Disjunction(items) => {
                    prop_work.extend(items.iter());
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    prop_work.push(premise);
                    prop_work.push(conclusion);
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => {
                    prop_work.push(inner);
                }
                Proposition::PortWritten {
                    port: left,
                    byte: right,
                }
                | Proposition::ModelSpecificWritten {
                    index: left,
                    value: right,
                } => {
                    scalar_work.push(left);
                    scalar_work.push(right);
                    scan_scalars(scalar_work, needs);
                }
                Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                    use numerics::float_semantics::{FloatSemanticName, FloatSemanticOperation};
                    use semantic_vocabulary::FloatMeaningClauseValue;
                    needs.need(IntegerTheoryTier::IeeeArith);
                    for row in clause.float_meaning_rows() {
                        let FloatMeaningClauseValue::Application { contract, .. } = row else {
                            continue;
                        };
                        let Some(operation) =
                            FloatSemanticOperation::for_contract_identity(contract)
                        else {
                            continue;
                        };
                        match operation.name {
                            FloatSemanticName::Fixed(
                                "divide"
                                | "divide_toward_zero"
                                | "divide_toward_positive"
                                | "divide_toward_negative"
                                | "square_root"
                                | "square_root_toward_zero"
                                | "square_root_toward_positive"
                                | "square_root_toward_negative",
                            ) => needs.need(IntegerTheoryTier::IeeeDivSqrt),
                            FloatSemanticName::FromInteger
                            | FloatSemanticName::Fixed(
                                "add"
                                | "add_toward_zero"
                                | "add_toward_positive"
                                | "add_toward_negative"
                                | "subtract"
                                | "subtract_toward_zero"
                                | "subtract_toward_positive"
                                | "subtract_toward_negative"
                                | "multiply"
                                | "multiply_toward_zero"
                                | "multiply_toward_positive"
                                | "multiply_toward_negative"
                                | "multiply_then_add"
                                | "fused_multiply_add"
                                | "fused_multiply_add_toward_zero"
                                | "fused_multiply_add_toward_positive"
                                | "fused_multiply_add_toward_negative",
                            ) => needs.need(IntegerTheoryTier::IeeeArith),
                            FloatSemanticName::Fixed(_)
                            | FloatSemanticName::ToIntegerExact(_)
                            | FloatSemanticName::ToIntegerSaturating(_) => {}
                        }
                    }
                }
                Proposition::DeclarationIdentity(clause) => {
                    for value in &clause.values {
                        if let semantic_vocabulary::ClauseOperand::Scalar(term) = &value.operand {
                            scalar_work.push(term);
                        }
                    }
                    scan_scalars(scalar_work, needs);
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_) => {}
            }
        }
    }

    let mut scalar_work = Vec::<&ScalarTerm>::with_capacity(16);
    let mut math_work = Vec::<&IntegerMathTerm>::new();
    let mut prop_work =
        Vec::<&Proposition>::with_capacity(1 + assumptions.len() + semantic_axioms.len());

    prop_work.push(goal);
    prop_work.extend(assumptions.iter());
    prop_work.extend(semantic_axioms.iter());
    scan_props(&mut prop_work, &mut scalar_work, &mut math_work, &mut needs);

    let mut nodes = Vec::with_capacity(16);
    match proof {
        Some(root_proof) => nodes.push(root_proof),
        None => {
            for proposition in std::iter::once(goal)
                .chain(assumptions)
                .chain(semantic_axioms)
            {
                if matches!(
                    proposition,
                    Proposition::LessThan(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                ) {
                    needs.need(IntegerTheoryTier::Order);
                }
            }
        }
    }
    let mut visited = FlatU64Set::new();
    while let Some(node) = nodes.pop() {
        if !visited.insert(std::ptr::from_ref(node) as usize as u64) {
            continue;
        }
        prop_work.push(&node.conclusion);
        scan_props(&mut prop_work, &mut scalar_work, &mut math_work, &mut needs);
        match &node.rule {
            ProofRule::Primitive(
                PrimitiveJudgment::ClosedIntegerRelation | PrimitiveJudgment::IntegerCarrierBound,
            ) => needs.need(IntegerTheoryTier::Order),
            ProofRule::IntegerOrderWeakening { relation }
            | ProofRule::IntegerOrderDiscreteness { relation } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(relation);
            }
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                needs.need(IntegerTheoryTier::Order);
                math_work.push(addend);
                scan_math(&mut math_work, &mut scalar_work, &mut needs);
                nodes.push(relation);
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => {
                needs.need(IntegerTheoryTier::Standard);
                nodes.push(order);
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => {
                needs.need(IntegerTheoryTier::Standard);
                nodes.push(nonnegative);
                nodes.push(relation);
            }
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(forward);
                nodes.push(backward);
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(difference);
                nodes.push(positive);
            }
            ProofRule::IntegerAddOrder { sum, positive } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(sum);
                nodes.push(positive);
            }
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(smaller);
                nodes.push(larger);
                nodes.push(order);
            }
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(left_less_or_equal_middle);
                nodes.push(middle_less_or_equal_right);
            }
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(left_to_middle);
                nodes.push(middle_to_right);
            }
            ProofRule::IntegerOrderSubstitution {
                relation, equality, ..
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(relation);
                nodes.push(equality);
            }
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => {
                needs.need(IntegerTheoryTier::Standard);
                scalar_work.push(&witness.root);
                scalar_work.push(&witness.target);
                scan_scalars(&mut scalar_work, &mut needs);
                nodes.push(root_bound);
            }
            ProofRule::IntegerCastBound {
                root_bound,
                witness,
            } => {
                needs.need(IntegerTheoryTier::Standard);
                scalar_work.push(&witness.root);
                scalar_work.push(&witness.target);
                scan_scalars(&mut scalar_work, &mut needs);
                nodes.push(root_bound);
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                ..
            }
            | ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                ..
            } => {
                needs.need(IntegerTheoryTier::Order);
                nodes.push(left_bound);
                nodes.push(right_bound);
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
                needs.need(IntegerTheoryTier::Standard);
                scalar_work.push(&witness.dividend.root);
                scalar_work.push(&witness.dividend.target);
                scalar_work.push(&witness.divisor.root);
                scalar_work.push(&witness.divisor.target);
                scan_scalars(&mut scalar_work, &mut needs);
                prop_work.push(&witness.conclusion);
                scan_props(&mut prop_work, &mut scalar_work, &mut math_work, &mut needs);
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                nodes.push(premise);
                nodes.extend(equalities.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::PredicateDenotation { premise }
            | ProofRule::EqualitySymmetry { equality: premise }
            | ProofRule::DisjunctionIntroduction {
                disjunct: premise, ..
            }
            | ProofRule::ImplicationIntroduction { body: premise } => {
                nodes.push(premise);
            }
            ProofRule::ConjunctionElimination { conjunction, .. } => {
                nodes.push(conjunction);
            }
            ProofRule::ConjunctionIntroduction(items) => {
                nodes.extend(items.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::IeeeFloatOrderChain(items) | ProofRule::FloatMeaningNormalization(items) => {
                needs.need(IntegerTheoryTier::IeeeArith);
                nodes.extend(items.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::IntegerMathRemainderZero(items) => {
                needs.need(IntegerTheoryTier::Standard);
                nodes.extend(items.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => {
                nodes.push(disjunction);
                nodes.extend(branches.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => {
                nodes.push(implication);
                nodes.push(premise);
            }
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => {
                nodes.push(left_equals_middle);
                nodes.push(middle_equals_right);
            }
            ProofRule::FloatIntegerConversion { premise, computed } => {
                needs.need(IntegerTheoryTier::IeeeArith);
                nodes.push(premise);
                if let Some(computed) = computed {
                    nodes.push(computed);
                }
            }
            ProofRule::IntegerFloatExact => {
                needs.need(IntegerTheoryTier::Standard);
            }
            ProofRule::StructuralCaseExhaustion
            | ProofRule::Primitive(_)
            | ProofRule::SemanticAxiom { .. }
            | ProofRule::Assumption { .. } => {}
        }
    }
    needs.resolve()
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
#[path = "propositions/float_meaning.rs"]
mod float_meaning;
#[path = "arithmetic/forbidden_root_chains.rs"]
mod forbidden_root_chains;
#[path = "propositions/logical.rs"]
mod logical;
#[path = "arithmetic/multiple_remainder.rs"]
mod multiple_remainder;
#[path = "arithmetic/numerals.rs"]
mod numerals;
mod schema_cache;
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

const FLAT_U64_INLINE_CAP: usize = 16;

/// Inline-16 + open-addressed `u64` set for visited proof nodes and failed equality pairs.
/// Avoids heap allocation on small proofs and replaces `HashSet`/`BTreeSet` on large ones.
pub(crate) enum FlatU64Set {
    Inline {
        keys: [u64; FLAT_U64_INLINE_CAP],
        len: u8,
    },
    Table {
        keys: Vec<u64>,
        buckets: Vec<u32>,
    },
}

impl FlatU64Set {
    #[inline]
    pub(crate) fn new() -> Self {
        Self::Inline {
            keys: [0; FLAT_U64_INLINE_CAP],
            len: 0,
        }
    }

    #[inline]
    fn hash_u64(key: u64) -> usize {
        let mixed = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    pub(crate) fn contains(&self, key: u64) -> bool {
        match self {
            Self::Inline { keys, len } => keys[..usize::from(*len)].contains(&key),
            Self::Table { keys, buckets } => {
                let mask = buckets.len() - 1;
                let mut slot = Self::hash_u64(key) & mask;
                loop {
                    let stored = buckets[slot];
                    if stored == 0 {
                        return false;
                    }
                    if keys[(stored - 1) as usize] == key {
                        return true;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    pub(crate) fn insert(&mut self, key: u64) -> bool {
        match self {
            Self::Inline { keys, len } => {
                let count = usize::from(*len);
                if keys[..count].contains(&key) {
                    return false;
                }
                if count < FLAT_U64_INLINE_CAP {
                    keys[count] = key;
                    *len = (count + 1) as u8;
                    return true;
                }
                let mut spilled = Vec::with_capacity(FLAT_U64_INLINE_CAP * 2);
                spilled.extend_from_slice(keys);
                spilled.push(key);
                let buckets = Self::build_buckets(&spilled, 64);
                *self = Self::Table {
                    keys: spilled,
                    buckets,
                };
                true
            }
            Self::Table { keys, buckets } => {
                if (keys.len() + 1) * 4 >= buckets.len() * 3 {
                    let next_cap = buckets.len() * 2;
                    *buckets = Self::build_buckets(keys, next_cap);
                }
                let mask = buckets.len() - 1;
                let mut slot = Self::hash_u64(key) & mask;
                loop {
                    let stored = buckets[slot];
                    if stored == 0 {
                        keys.push(key);
                        buckets[slot] = keys.len() as u32;
                        return true;
                    }
                    if keys[(stored - 1) as usize] == key {
                        return false;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    fn build_buckets(keys: &[u64], cap: usize) -> Vec<u32> {
        let mut buckets = vec![0u32; cap];
        let mask = cap - 1;
        for (idx, &key) in keys.iter().enumerate() {
            let mut slot = Self::hash_u64(key) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (idx + 1) as u32;
        }
        buckets
    }
}

#[cfg(test)]
#[path = "tests/utilities.rs"]
pub(crate) mod test_utilities;

#[cfg(test)]
impl BoundedDenotation {
    fn denotation_forged_falsehood(&mut self) -> TermHandle {
        let two = self.arena.insert(Term::Two);
        let zero_bit = self.arena.insert(Term::TwoZero);
        let one_bit = self.arena.insert(Term::TwoOne);
        self.arena.insert(Term::Id {
            ty: two,
            left: zero_bit,
            right: one_bit,
        })
    }
}

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;

#[cfg(test)]
mod tier_tests {
    use super::*;
    use mathematical_kernel::arithmetic::IntegerTheoryTier;

    #[test]
    fn required_tier_separates_div_bitwise_and_combined_div_bitwise() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let value_term = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u32_ty));
        let mask = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0xff)).unwrap();
        let shift = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(4)).unwrap();
        let bit_and =
            ScalarTerm::integer_bitwise_and(u32_ty, value_term.clone(), mask.clone()).unwrap();
        let shr = ScalarTerm::exact_integer_shift_right(u32_ty, u32_ty, value_term, shift).unwrap();
        let leaf = ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(crate::PrimitiveJudgment::Truth),
        };

        assert_eq!(
            required_integer_theory_tier(
                &Proposition::Equal(bit_and.clone(), bit_and.clone()),
                &[],
                &[],
                &leaf,
            ),
            Some(IntegerTheoryTier::Bitwise)
        );
        assert_eq!(
            required_integer_theory_tier(
                &Proposition::Equal(shr.clone(), shr.clone()),
                &[],
                &[],
                &leaf,
            ),
            Some(IntegerTheoryTier::Div)
        );
        let math_comb = Proposition::IntegerMathEqual(
            IntegerMathTerm::Embed(Box::new(bit_and)),
            IntegerMathTerm::Quotient(
                Box::new(IntegerMathTerm::Embed(Box::new(shr))),
                Box::new(IntegerMathTerm::Embed(Box::new(mask))),
            ),
        );
        assert_eq!(
            required_integer_theory_tier(&math_comb, &[], &[], &leaf),
            Some(IntegerTheoryTier::DivBitwise)
        );
    }

    #[test]
    fn required_tier_routes_ieee_float_terms_and_combined_div_bitwise() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let f64_ty = semantic_vocabulary::IeeeFloatFormat::Binary64;
        let value_term = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::IeeeFloat(f64_ty));
        let zero = ScalarTerm::IeeeFloatLiteral(semantic_vocabulary::IeeeFloatValue::Binary64(0));
        let flt_cmp = Proposition::ScalarIeeeFloatComparison {
            format: f64_ty,
            kind: semantic_vocabulary::IeeeFloatComparisonKind::LessThan,
            left: value_term.clone(),
            right: zero,
        };
        let leaf = ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(crate::PrimitiveJudgment::Truth),
        };
        assert_eq!(
            required_integer_theory_tier(&flt_cmp, &[], &[], &leaf),
            Some(IntegerTheoryTier::IeeeArith)
        );

        let input_term = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u32_ty));
        let mask = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0xff)).unwrap();
        let bit_and = ScalarTerm::integer_bitwise_and(u32_ty, input_term, mask).unwrap();
        let bit_prem = Proposition::Equal(bit_and.clone(), bit_and);
        assert_eq!(
            required_integer_theory_tier(&flt_cmp, &[bit_prem], &[], &leaf),
            Some(IntegerTheoryTier::IeeeDivSqrt)
        );

        let exact_int = Proposition::IntegerIeeeFloatExact {
            source: ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u32_ty)),
            target: f64_ty,
        };
        assert_eq!(
            required_integer_theory_tier(&exact_int, &[], &[], &leaf),
            Some(IntegerTheoryTier::Standard)
        );
    }

    #[test]
    fn multiply_bounds_verify_on_standard_prefix_without_loading_div() {
        use mathematical_kernel::arithmetic::CheckedIntegerPrefix;

        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let left_term = ScalarTerm::value(a_id, ScalarType::Integer(i32_ty));
        let right_term = ScalarTerm::value(b_id, ScalarType::Integer(i32_ty));
        let ilit =
            |raw_value: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(raw_value)).unwrap();
        let context = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i32_ty)),
            (b_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();

        let mul_target = ScalarTerm::ExactIntegerMultiply {
            scalar_type: i32_ty,
            left: Box::new(left_term.clone()),
            right: Box::new(right_term.clone()),
        };
        let mul_math = IntegerMathTerm::Multiply(
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: a_id,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: b_id,
            }),
        );
        let prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(left_term.clone(), ilit(4)),
            Proposition::LessOrEqual(ilit(-5), left_term.clone()),
            Proposition::LessOrEqual(right_term.clone(), ilit(7)),
            Proposition::LessOrEqual(ilit(-3), right_term),
        ]);
        let goal = Proposition::IntegerMathLessOrEqual(
            mul_math.clone(),
            IntegerMathTerm::big_literal(&BigInt::from_i64(28)),
        );
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: prem.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: std::sync::Arc::new(crate::IntegerAffineWitness {
                    root: left_term.clone(),
                    target: mul_target.clone(),
                    definition_axioms: vec![],
                    literal_axioms: vec![],
                }),
            },
        };
        let (denoted, receipt) = verify_bounded_proof_evidence_with_receipt(
            &context,
            &goal,
            std::slice::from_ref(&prem),
            &[],
            &[],
            &proof,
            &mut Budget::default(),
            false,
        )
        .expect("multiply bound verifies on Standard prefix");
        let div_prefix_len = CheckedIntegerPrefix::get(IntegerTheoryTier::Div)
            .instantiate()
            .1
            .len();
        assert!(
            denoted.proof_evidence.signature.len() < div_prefix_len,
            "multiply bound should stay below Div prefix size ({} < {div_prefix_len})",
            denoted.proof_evidence.signature.len()
        );
        assert_eq!(receipt, denoted.receipt());
        assert_eq!(receipt.assumption_closure, 2);

        // Negative twin: claiming a tighter upper bound (27 < 4 * 7 = 28) must be refused.
        let bad_goal = Proposition::IntegerMathLessOrEqual(
            mul_math,
            IntegerMathTerm::big_literal(&BigInt::from_i64(27)),
        );
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: prem.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: std::sync::Arc::new(crate::IntegerAffineWitness {
                    root: left_term,
                    target: mul_target,
                    definition_axioms: vec![],
                    literal_axioms: vec![],
                }),
            },
        };
        assert!(
            verify_bounded_proof_evidence_with_receipt(
                &context,
                &bad_goal,
                std::slice::from_ref(&prem),
                &[],
                &[],
                &bad_proof,
                &mut Budget::default(),
                false,
            )
            .is_err(),
            "false tighter multiplication bound must be rejected"
        );
    }

    #[test]
    fn flat_u64_set_handles_inline_spill_and_rehash() {
        let mut set = FlatU64Set::new();
        assert!(!set.contains(0));
        assert!(set.insert(0));
        assert!(!set.insert(0));
        assert!(set.contains(0));
        assert!(set.insert(u64::MAX));
        assert!(!set.insert(u64::MAX));
        for key_index in 1u64..80u64 {
            let packed_key = key_index | ((key_index * 7) << 32);
            assert!(!set.contains(packed_key));
            assert!(set.insert(packed_key));
            assert!(!set.insert(packed_key));
            assert!(set.contains(packed_key));
        }
        assert!(set.contains(0));
        assert!(set.contains(u64::MAX));
        assert!(!set.contains(999_999));
    }

    #[test]
    fn pooled_receipt_only_matches_fresh_verification_across_tiers_and_errors() {
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let int_id = ValueId::new(1).unwrap();
        let bool_id = ValueId::new(2).unwrap();
        let context = PropositionContext::from_value_types([
            (int_id, ScalarType::Integer(i32_ty)),
            (bool_id, ScalarType::Boolean),
        ])
        .unwrap();

        // Tier None: pure boolean assumption.
        let bool_goal = Proposition::Equal(
            ScalarTerm::value(bool_id, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        );
        let bool_proof = ProofNode {
            conclusion: bool_goal.clone(),
            rule: ProofRule::Assumption { index: 0 },
        };

        // Tier Order/Standard: integer order weakening.
        let int_lt = Proposition::LessThan(
            ScalarTerm::value(int_id, ScalarType::Integer(i32_ty)),
            ScalarTerm::integer(i32_ty, IntegerValue::Signed(5)).unwrap(),
        );
        let int_le = Proposition::LessOrEqual(
            ScalarTerm::value(int_id, ScalarType::Integer(i32_ty)),
            ScalarTerm::integer(i32_ty, IntegerValue::Signed(5)).unwrap(),
        );
        let int_proof = ProofNode {
            conclusion: int_le.clone(),
            rule: ProofRule::IntegerOrderWeakening {
                relation: std::sync::Arc::new(ProofNode {
                    conclusion: int_lt.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
            },
        };

        // Invalid proof (wrong conclusion) to verify error recovery leaves pool clean.
        let bad_goal = Proposition::LessOrEqual(
            ScalarTerm::value(int_id, ScalarType::Integer(i32_ty)),
            ScalarTerm::integer(i32_ty, IntegerValue::Signed(4)).unwrap(),
        );

        let expected_bool = verify_bounded_proof_evidence_with_receipt(
            &context,
            &bool_goal,
            std::slice::from_ref(&bool_goal),
            &[],
            &[],
            &bool_proof,
            &mut Budget::default(),
            false,
        )
        .unwrap()
        .1;
        let expected_int = verify_bounded_proof_evidence_with_receipt(
            &context,
            &int_le,
            std::slice::from_ref(&int_lt),
            &[],
            &[],
            &int_proof,
            &mut Budget::default(),
            false,
        )
        .unwrap()
        .1;

        for _ in 0..2 {
            assert_eq!(
                verify_bounded_proof_evidence_receipt_only(
                    &context,
                    &bool_goal,
                    std::slice::from_ref(&bool_goal),
                    &[],
                    &[],
                    &bool_proof,
                    &mut Budget::default(),
                    false,
                )
                .unwrap(),
                expected_bool
            );
            assert_eq!(
                verify_bounded_proof_evidence_receipt_only(
                    &context,
                    &int_le,
                    std::slice::from_ref(&int_lt),
                    &[],
                    &[],
                    &int_proof,
                    &mut Budget::default(),
                    false,
                )
                .unwrap(),
                expected_int
            );
            {
                let mut guard = BoundedVerifierGuard::acquire();
                let workspace = guard.get_mut().denotation.as_mut().unwrap();
                let table = &mut workspace.state.declarations;
                let count = table.len();
                assert_eq!(table.materialize_mut().len(), count);
            }
            assert!(
                verify_bounded_proof_evidence_receipt_only(
                    &context,
                    &bad_goal,
                    std::slice::from_ref(&int_lt),
                    &[],
                    &[],
                    &int_proof,
                    &mut Budget::default(),
                    false,
                )
                .is_err()
            );
            assert_eq!(
                verify_bounded_proof_evidence_receipt_only(
                    &context,
                    &int_le,
                    std::slice::from_ref(&int_lt),
                    &[],
                    &[],
                    &int_proof,
                    &mut Budget::default(),
                    false,
                )
                .unwrap(),
                expected_int
            );
        }
    }
}
