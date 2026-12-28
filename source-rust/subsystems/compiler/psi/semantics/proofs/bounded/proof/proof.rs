// Explicit `ProofNode` proof-evidence checker, trust-closure recorder (`ProofEvidenceAcceptance`),
// and mathematical-core re-decision entry point.
//
// `accept_proof_evidence_with_machine_parameters` and `accept_proof_evidence_over_data` run
// a two-phase verification pipeline. First, we validate the goal, assumptions, and semantic
// axioms against `PropositionContext`, then walk the `ProofNode` DAG in scoped postorder
// (`traversal::check_node`), calling `check_node_locally` on each rule while recording used
// rules in a 64-bit `AcceptedRuleSet` bitset and deduplicated ambient assumptions / semantic
// axioms in `PremiseRoster`. Second, after confirming `proof.conclusion == goal`, we re-decide
// the full derivation in the common mathematical core (`verify_bounded_proof_evidence_receipt_only`
// or `verify_bounded_proof_evidence_over_data`) to obtain the `MathematicalJudgmentReceipt`.

// Scope boundary: we verify supplied proof evidence and never search for proofs. Local
// assumptions introduced by `ImplicationIntroduction` or `DisjunctionElimination` are checked
// in scope but excluded from `ProofEvidenceAcceptance.assumptions` (`index < ambient_assumption_count`).
// Sum-type `StructuralCaseExhaustion` is discharged only via `accept_proof_evidence_over_data`,
// where `data_subjects` bind sum inputs to their declarations.

// Local rule checkers live in `propositional_rules.rs`, `equality_rules.rs`,
// `integer_bound_rules.rs`, `integer_math_normalization.rs`, and `integer_order/`;
// scoped DAG traversal lives in `traversal.rs`; tests live in `tests.rs`,
// `disjunction_elimination.rs`, and `integer_order/substitution_tests.rs`.

pub use terminal_psi::{ProofNode, ProofRule};

use semantic_vocabulary::{
    IntegerMathTerm, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralCaseId, ValueId,
};

use crate::bounded_denotation::{
    BoundedDenotationError, DataSubject, verify_bounded_proof_evidence_over_data,
    verify_bounded_proof_evidence_receipt_only,
};
use crate::{
    IntegerAffineBoundConversionError, IntegerAffineWitnessError, IntegerCastBoundConversionError,
    IntegerCastChainWitnessError, IntegerCorrelatedForbiddenRootConversionError,
    IntegerCorrelatedForbiddenRootWitnessError, KernelError,
};
use equality_rules::{check_equality_symmetry, check_equality_transitivity};
use integer_order_rules::{
    check_integer_add_order, check_integer_order_weakening, check_integer_subtract_order,
};
use mathematical_kernel::Budget;
use propositional_rules::{check_assumption, check_conjunction_introduction, check_semantic_axiom};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AcceptedProofRule {
    Primitive,
    SemanticAxiom,
    Assumption,
    ConjunctionIntroduction,
    ConjunctionElimination,
    DisjunctionIntroduction,
    DisjunctionElimination,
    ImplicationIntroduction,
    ImplicationElimination,
    EqualityTransitivity,
    EqualitySymmetry,
    PredicateDenotation,
    ValueEqualityTransport,
    IntegerOrderWeakening,
    IntegerOrderDiscreteness,
    IntegerSubtractOrder,
    IntegerAddOrder,
    IntegerSubtractAntitone,
    IntegerLessOrEqualTransitivity,
    IntegerStrictOrderTransitivity,
    IntegerOrderSubstitution,
    IntegerMathOrderTranslation,
    IntegerMultiplyOrder,
    IntegerOrderAntisymmetry,
    IntegerAffineBound,
    /// The `IntegerAffineBound` form that bounds a remainder by its dividend.
    /// It is a row of its own because it is provisional
    /// (`AcceptedProofRule::is_provisional`).
    IntegerRemainderWithinDividend,
    /// The `IntegerAffineBound` form that relates a quotient to its
    /// dividend; provisional, like the row above.
    IntegerQuotientAtMostDividend,
    /// The `IntegerAffineBound` form that bounds a bitwise AND or OR with a
    /// nonnegative literal from both bounds of its operand; provisional.
    IntegerBitwiseLiteralWithinPrefix,
    /// The `IntegerAffineBound` form that bounds an exact remainder of a
    /// polynomial multiple of its literal divisor at zero; provisional.
    IntegerMultipleRemainder,
    IntegerExactAddDefinitionBound,
    IntegerExactSubtractDefinitionBound,
    IntegerCastBound,
    IntegerCorrelatedForbiddenRoots,
    /// `c <= k |- 2^c <= 2^k` (`power_of_two_order`).
    IntegerPowerOfTwoOrder,
    /// Positive IEEE order composition; provisional until derived in the
    /// mathematical core (foundation.md, kernel-rule-admission).
    IeeeFloatOrderChain,
    /// Congruence and exact widening reversal of float meanings; provisional.
    FloatMeaningNormalization,
    /// Checked finite-nonzero IEEE transport for exact conversion; provisional.
    FloatIntegerConversion,
    IntegerFloatExact,
    /// A sum input is in one of its cases, derived through its recursor.
    StructuralCaseExhaustion,
    /// Mathematical-integer polynomial remainder divisibility (`dividend % d == 0`).
    IntegerMathRemainderZero,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedPremise {
    pub index: usize,
    pub proposition: Proposition,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofEvidenceAcceptance {
    pub rules: Vec<AcceptedProofRule>, // Deduplicated rules used, sorted in `AcceptedProofRule` declaration order.
    pub assumptions: Vec<AcceptedPremise>, // Cited ambient assumptions only (discharged local hypotheses excluded).
    pub semantic_axioms: Vec<AcceptedPremise>, // Cited semantic axioms in first-seen order.
    pub mathematical_core: MathematicalCoreDecision,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MathematicalCoreDecision {
    Judged(MathematicalJudgmentReceipt),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MathematicalJudgmentReceipt {
    pub declarations: u32,
    pub assumption_closure: u32,
    pub context_depth: u32,
    pub arena_slots: u32,
}

/// Inline 64-bit bitset over `AcceptedProofRule` variants, matching
/// `BTreeSet<AcceptedProofRule>` iteration order with zero heap allocation.
#[derive(Default)]
pub(crate) struct AcceptedRuleSet(u64);

impl AcceptedRuleSet {
    // @Volatile: `ALL` and `bit_index` must stay in exact 1:1 declaration order with
    // `AcceptedProofRule` so `into_vec` yields the same order as `BTreeSet<AcceptedProofRule>`.
    const ALL: [AcceptedProofRule; 40] = [
        AcceptedProofRule::Primitive,
        AcceptedProofRule::SemanticAxiom,
        AcceptedProofRule::Assumption,
        AcceptedProofRule::ConjunctionIntroduction,
        AcceptedProofRule::ConjunctionElimination,
        AcceptedProofRule::DisjunctionIntroduction,
        AcceptedProofRule::DisjunctionElimination,
        AcceptedProofRule::ImplicationIntroduction,
        AcceptedProofRule::ImplicationElimination,
        AcceptedProofRule::EqualityTransitivity,
        AcceptedProofRule::EqualitySymmetry,
        AcceptedProofRule::PredicateDenotation,
        AcceptedProofRule::ValueEqualityTransport,
        AcceptedProofRule::IntegerOrderWeakening,
        AcceptedProofRule::IntegerOrderDiscreteness,
        AcceptedProofRule::IntegerSubtractOrder,
        AcceptedProofRule::IntegerAddOrder,
        AcceptedProofRule::IntegerSubtractAntitone,
        AcceptedProofRule::IntegerLessOrEqualTransitivity,
        AcceptedProofRule::IntegerStrictOrderTransitivity,
        AcceptedProofRule::IntegerOrderSubstitution,
        AcceptedProofRule::IntegerMathOrderTranslation,
        AcceptedProofRule::IntegerMultiplyOrder,
        AcceptedProofRule::IntegerOrderAntisymmetry,
        AcceptedProofRule::IntegerAffineBound,
        AcceptedProofRule::IntegerRemainderWithinDividend,
        AcceptedProofRule::IntegerQuotientAtMostDividend,
        AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix,
        AcceptedProofRule::IntegerMultipleRemainder,
        AcceptedProofRule::IntegerExactAddDefinitionBound,
        AcceptedProofRule::IntegerExactSubtractDefinitionBound,
        AcceptedProofRule::IntegerCastBound,
        AcceptedProofRule::IntegerCorrelatedForbiddenRoots,
        AcceptedProofRule::IntegerPowerOfTwoOrder,
        AcceptedProofRule::IeeeFloatOrderChain,
        AcceptedProofRule::FloatMeaningNormalization,
        AcceptedProofRule::FloatIntegerConversion,
        AcceptedProofRule::IntegerFloatExact,
        AcceptedProofRule::StructuralCaseExhaustion,
        AcceptedProofRule::IntegerMathRemainderZero,
    ];

    #[inline]
    const fn bit_index(rule: AcceptedProofRule) -> u32 {
        match rule {
            AcceptedProofRule::Primitive => 0,
            AcceptedProofRule::SemanticAxiom => 1,
            AcceptedProofRule::Assumption => 2,
            AcceptedProofRule::ConjunctionIntroduction => 3,
            AcceptedProofRule::ConjunctionElimination => 4,
            AcceptedProofRule::DisjunctionIntroduction => 5,
            AcceptedProofRule::DisjunctionElimination => 6,
            AcceptedProofRule::ImplicationIntroduction => 7,
            AcceptedProofRule::ImplicationElimination => 8,
            AcceptedProofRule::EqualityTransitivity => 9,
            AcceptedProofRule::EqualitySymmetry => 10,
            AcceptedProofRule::PredicateDenotation => 11,
            AcceptedProofRule::ValueEqualityTransport => 12,
            AcceptedProofRule::IntegerOrderWeakening => 13,
            AcceptedProofRule::IntegerOrderDiscreteness => 14,
            AcceptedProofRule::IntegerSubtractOrder => 15,
            AcceptedProofRule::IntegerAddOrder => 16,
            AcceptedProofRule::IntegerSubtractAntitone => 17,
            AcceptedProofRule::IntegerLessOrEqualTransitivity => 18,
            AcceptedProofRule::IntegerStrictOrderTransitivity => 19,
            AcceptedProofRule::IntegerOrderSubstitution => 20,
            AcceptedProofRule::IntegerMathOrderTranslation => 21,
            AcceptedProofRule::IntegerMultiplyOrder => 22,
            AcceptedProofRule::IntegerOrderAntisymmetry => 23,
            AcceptedProofRule::IntegerAffineBound => 24,
            AcceptedProofRule::IntegerRemainderWithinDividend => 25,
            AcceptedProofRule::IntegerQuotientAtMostDividend => 26,
            AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix => 27,
            AcceptedProofRule::IntegerMultipleRemainder => 28,
            AcceptedProofRule::IntegerExactAddDefinitionBound => 29,
            AcceptedProofRule::IntegerExactSubtractDefinitionBound => 30,
            AcceptedProofRule::IntegerCastBound => 31,
            AcceptedProofRule::IntegerCorrelatedForbiddenRoots => 32,
            AcceptedProofRule::IntegerPowerOfTwoOrder => 33,
            AcceptedProofRule::IeeeFloatOrderChain => 34,
            AcceptedProofRule::FloatMeaningNormalization => 35,
            AcceptedProofRule::FloatIntegerConversion => 36,
            AcceptedProofRule::IntegerFloatExact => 37,
            AcceptedProofRule::StructuralCaseExhaustion => 38,
            AcceptedProofRule::IntegerMathRemainderZero => 39,
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, rule: AcceptedProofRule) {
        self.0 |= 1u64 << Self::bit_index(rule);
    }

    pub(crate) fn into_vec(self) -> Vec<AcceptedProofRule> {
        let mut output_accepted_proof_rules = Vec::with_capacity(self.0.count_ones() as usize);
        let mut bits = self.0;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            output_accepted_proof_rules.push(Self::ALL[bit]);
            bits &= bits - 1;
        }
        output_accepted_proof_rules
    }
}

#[derive(Default)]
pub(crate) struct AcceptanceBuilder {
    pub(crate) ambient_assumption_count: usize, // Cutoff separating ambient assumptions (< count) from scoped locals (>= count).
    pub(crate) rules: AcceptedRuleSet,
    assumptions: PremiseRoster,
    semantic_axioms: PremiseRoster,
}

impl AcceptanceBuilder {
    fn record_assumption(&mut self, index: usize, proposition: &Proposition) {
        if index < self.ambient_assumption_count {
            self.assumptions.record(index, proposition);
        }
    }

    fn record_semantic_axiom(&mut self, index: usize, proposition: &Proposition) {
        self.semantic_axioms.record(index, proposition);
    }

    pub(crate) fn finish(
        self,
        mathematical_core: MathematicalCoreDecision,
    ) -> ProofEvidenceAcceptance {
        ProofEvidenceAcceptance {
            rules: self.rules.into_vec(),
            assumptions: self.assumptions.premises,
            semantic_axioms: self.semantic_axioms.premises,
            mathematical_core,
        }
    }
}

const PREMISE_ROSTER_INLINE_THRESHOLD: usize = 16;

#[derive(Debug, Default)]
pub(crate) struct PremiseRoster {
    pub(crate) premises: Vec<AcceptedPremise>,
    next_same_index: Vec<u32>, // Intrusive singly-linked list (`u32::MAX` = end) for shadowed propositions sharing one `index`.
    /// Open-addressed power-of-two bucket table storing `head_pos + 1` (0 = empty)
    /// keyed by `self.premises[head_pos].index`. Replaces `HashMap<usize, usize>`
    /// with zero separate key storage and zero heap allocation at <= 16 premises.
    index_buckets: Vec<u32>,
    distinct_indices: usize, // Count of occupied slots in `index_buckets`, driving the 75% load-factor rehash.
}

impl PremiseRoster {
    #[inline]
    fn hash_index(index: usize) -> usize {
        let mixed = (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn rebuild_buckets(&mut self, cap: usize) {
        let mut buckets = vec![0u32; cap];
        let mask = cap - 1;
        let mut distinct = 0usize;
        self.next_same_index.clear();
        self.next_same_index.resize(self.premises.len(), u32::MAX);
        for (premise_index, entry) in self.premises.iter().enumerate() {
            let mut slot = Self::hash_index(entry.index) & mask;
            loop {
                let stored = buckets[slot];
                if stored == 0 {
                    buckets[slot] = (premise_index + 1) as u32;
                    distinct += 1;
                    break;
                }
                let head = (stored - 1) as usize;
                if self.premises[head].index == entry.index {
                    self.next_same_index[premise_index] = head as u32;
                    buckets[slot] = (premise_index + 1) as u32;
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        self.index_buckets = buckets;
        self.distinct_indices = distinct;
    }

    pub(crate) fn record(&mut self, index: usize, proposition: &Proposition) {
        if self.index_buckets.is_empty() {
            if self
                .premises
                .iter()
                .any(|entry| entry.index == index && entry.proposition == *proposition)
            {
                return;
            }
            self.premises.push(AcceptedPremise {
                index,
                proposition: proposition.clone(),
            });
            if self.premises.len() > PREMISE_ROSTER_INLINE_THRESHOLD {
                self.rebuild_buckets(64);
            }
            return;
        }
        let mask = self.index_buckets.len() - 1;
        let mut slot = Self::hash_index(index) & mask;
        let existing_head = loop {
            let stored = self.index_buckets[slot];
            if stored == 0 {
                break None;
            }
            let head = (stored - 1) as usize;
            if self.premises[head].index == index {
                let mut cursor = head;
                loop {
                    if self.premises[cursor].proposition == *proposition {
                        return;
                    }
                    let next = self.next_same_index[cursor];
                    if next == u32::MAX {
                        break;
                    }
                    cursor = next as usize;
                }
                break Some((slot, head as u32));
            }
            slot = (slot + 1) & mask;
        };
        let position = self.premises.len();
        self.premises.push(AcceptedPremise {
            index,
            proposition: proposition.clone(),
        });
        if let Some((hit_slot, prev_head)) = existing_head {
            self.next_same_index.push(prev_head);
            self.index_buckets[hit_slot] = (position + 1) as u32;
        } else {
            self.next_same_index.push(u32::MAX);
            // Keep open-addressed probe chains short by doubling at 75% load without float math.
            if (self.distinct_indices + 1) * 4 >= self.index_buckets.len() * 3 {
                let next_cap = self.index_buckets.len() * 2;
                self.rebuild_buckets(next_cap);
            } else {
                self.index_buckets[slot] = (position + 1) as u32;
                self.distinct_indices += 1;
            }
        }
    }
}

pub fn check_proof_evidence(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
) -> Result<(), ProofError> {
    accept_proof_evidence(context, goal, assumptions, semantic_axioms, proof).map(|_| ())
}

pub fn accept_proof_evidence(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
) -> Result<ProofEvidenceAcceptance, ProofError> {
    accept_proof_evidence_with_machine_parameters(
        context,
        goal,
        assumptions,
        semantic_axioms,
        &[],
        proof,
    )
}

/// A closed derivation over a theorem's subjects, its sum inputs bound to
/// their declarations: a case exhaustion is checked only here.
pub fn accept_proof_evidence_over_data(
    context: &PropositionContext,
    goal: &Proposition,
    data_subjects: &[DataSubject],
    proof: &ProofNode,
) -> Result<ProofEvidenceAcceptance, ProofError> {
    #[cfg(test)]
    crate::bounded_observations::record_admission();
    context
        .validate(goal)
        .map_err(ProofError::MalformedProposition)?;
    let mut acceptance = AcceptanceBuilder::default();
    check_node(context, &[], &[], &[], proof, false, &mut acceptance)?;
    if &proof.conclusion != goal {
        return Err(ProofError::ProofEvidenceConclusionMismatch(
            crate::StatementMismatch::between(goal, &proof.conclusion),
        ));
    }
    let denoted = verify_bounded_proof_evidence_over_data(
        context,
        goal,
        data_subjects,
        proof,
        &mut Budget::default(),
    )
    .map_err(|error| ProofError::MathematicalCore(std::sync::Arc::new(error)))?;
    Ok(acceptance.finish(MathematicalCoreDecision::Judged(denoted.receipt())))
}

pub fn accept_proof_evidence_with_machine_parameters(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
) -> Result<ProofEvidenceAcceptance, ProofError> {
    context
        .validate(goal)
        .map_err(ProofError::MalformedProposition)?;
    accept_proof_evidence_validated(
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
    )
}

pub(crate) fn accept_proof_evidence_validated(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
) -> Result<ProofEvidenceAcceptance, ProofError> {
    #[cfg(test)]
    crate::bounded_observations::record_admission();
    for assumption in assumptions {
        context
            .validate(assumption)
            .map_err(ProofError::MalformedProposition)?;
    }
    for axiom in semantic_axioms {
        context
            .validate(axiom)
            .map_err(ProofError::MalformedProposition)?;
    }
    let root_matches_goal = &proof.conclusion == goal;
    let mut acceptance = AcceptanceBuilder {
        ambient_assumption_count: assumptions.len(),
        ..AcceptanceBuilder::default()
    };
    check_node(
        context,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
        root_matches_goal,
        &mut acceptance,
    )?;
    if !root_matches_goal {
        return Err(ProofError::ProofEvidenceConclusionMismatch(
            crate::StatementMismatch::between(goal, &proof.conclusion),
        ));
    }
    let mathematical_core = re_decide_in_mathematical_core(
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
    )?;
    Ok(acceptance.finish(mathematical_core))
}

fn re_decide_in_mathematical_core(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
) -> Result<MathematicalCoreDecision, ProofError> {
    verify_bounded_proof_evidence_receipt_only(
        context,
        goal,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
        proof,
        &mut Budget::default(),
        true,
    )
    .map(MathematicalCoreDecision::Judged)
    .map_err(|error| ProofError::MathematicalCore(std::sync::Arc::new(error)))
}

#[path = "integer_order/add.rs"]
pub(crate) mod add_order;
pub(crate) mod equality_rules;
pub(crate) mod integer_bound_rules;
pub(crate) mod integer_math_normalization;
#[path = "integer_order/integer_order.rs"]
pub(crate) mod integer_order_rules;
#[path = "integer_order/discreteness.rs"]
pub(crate) mod order_discreteness;
mod propositional_rules;
// `c <= k |- 2^c <= 2^k` for a nonnegative literal `c`, stated with `2^x` as
// `1 << x`. A parameter width's range endpoints are powers of two of the width
// (`wiki/spec/language/numeric_values.md`, "Width-indexed integers"), and the
// width's declared lower bound orders them: from `1 <= N`, `2 <= 2^N`, so
// positive one inhabits `u<N>`; nothing orders `2^(N-1)` above one, so it need
// not inhabit `i<N>`. With `c` nonnegative, `k` is too, and both powers are
// the ordinary ones. The premise may be a scalar order, cited in its
// mathematical reading.
//
// The mathematical core derives this row directly from the checked inductive
// `int_pow2_mono` theorem and checked binary power-of-two evaluation.
#[path = "integer_order/math_remainder_zero.rs"]
pub(crate) mod math_remainder_zero;
#[path = "integer_order/power_of_two.rs"]
pub(crate) mod power_of_two_order;
#[path = "integer_order/strict_transitivity.rs"]
pub(crate) mod strict_order_transitivity;
#[path = "integer_order/subtract_antitone.rs"]
pub(crate) mod subtract_antitone;
#[path = "integer_order/subtract.rs"]
pub(crate) mod subtract_order;
/// The caller validates every premise before adding it to these rosters.
/// Reusing that formation check does not establish the premise: the citation
/// rule still checks its index and records it. Different spellings, including
/// normalized citations, retain their own complete validation.
pub(crate) fn cites_validated_premise_split(
    proof: &ProofNode,
    ambient_assumptions: &[Proposition],
    local_assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
) -> bool {
    let retained = match &proof.rule {
        ProofRule::Assumption { index } => {
            if *index < ambient_assumptions.len() {
                ambient_assumptions.get(*index)
            } else {
                local_assumptions.get(*index - ambient_assumptions.len())
            }
        }
        ProofRule::SemanticAxiom { index } => semantic_axioms.get(*index),
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::FloatIntegerConversion { .. }
        | ProofRule::ValueEqualityTransport { .. }
        | ProofRule::PredicateDenotation { .. }
        | ProofRule::Primitive(_)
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
        | ProofRule::IntegerExactAddDefinitionBound { .. }
        | ProofRule::IntegerExactSubtractDefinitionBound { .. }
        | ProofRule::IntegerCastBound { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | ProofRule::IntegerPowerOfTwoOrder { .. }
        | ProofRule::IeeeFloatOrderChain(_)
        | ProofRule::FloatMeaningNormalization(_)
        | ProofRule::IntegerMathRemainderZero(_) => None,
    };
    retained.is_some_and(|retained| *retained == proof.conclusion)
}

#[derive(Clone, Copy)]
pub(crate) struct AssumptionScope<'a> {
    pub(crate) ambient: &'a [Proposition], // Indices `0..ambient.len()`.
    pub(crate) local: &'a [&'a Proposition], // Indices `ambient.len()..`, pushed by enclosing implications/disjunctions.
}

impl<'a> AssumptionScope<'a> {
    fn get(self, index: usize) -> Option<&'a Proposition> {
        if index < self.ambient.len() {
            self.ambient.get(index)
        } else {
            self.local.get(index - self.ambient.len()).copied()
        }
    }

    fn cites_validated_premise(self, proof: &ProofNode, semantic_axioms: &[Proposition]) -> bool {
        let retained = match &proof.rule {
            ProofRule::Assumption { index } => self.get(*index),
            ProofRule::SemanticAxiom { index } => semantic_axioms.get(*index),
            ProofRule::IntegerFloatExact
            | ProofRule::StructuralCaseExhaustion
            | ProofRule::FloatIntegerConversion { .. }
            | ProofRule::ValueEqualityTransport { .. }
            | ProofRule::PredicateDenotation { .. }
            | ProofRule::Primitive(_)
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
            | ProofRule::IntegerExactAddDefinitionBound { .. }
            | ProofRule::IntegerExactSubtractDefinitionBound { .. }
            | ProofRule::IntegerCastBound { .. }
            | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
            | ProofRule::IntegerPowerOfTwoOrder { .. }
            | ProofRule::IeeeFloatOrderChain(_)
            | ProofRule::FloatMeaningNormalization(_)
            | ProofRule::IntegerMathRemainderZero(_) => None,
        };
        retained.is_some_and(|retained| *retained == proof.conclusion)
    }
}

mod traversal;

pub use integer_math_normalization::{
    lift_exact_integer_order, lift_fixed_integer_relation, lower_integer_math_literal,
    lower_integer_math_relation,
};
use traversal::check_node;

macro_rules! dispatched_rule {
    ($proof:expr, $acceptance:expr, $pattern:pat => $accepted:ident) => {
        let $pattern = &$proof.rule else {
            unreachable!(concat!("dispatched ", stringify!($accepted)))
        };
        $acceptance.rules.insert(AcceptedProofRule::$accepted);
    };
}
pub(crate) use dispatched_rule;

#[derive(Clone, Copy)]
struct RuleScope<'a> {
    context: &'a PropositionContext,
    assumptions: AssumptionScope<'a>,
    semantic_axioms: &'a [Proposition],
    machine_parameter_values: &'a [ValueId],
}

/// The two possible values of one Boolean, in either order.
pub(super) fn boolean_case_exhaustion(goal: &Proposition) -> bool {
    let Proposition::Disjunction(cases) = goal else {
        return false;
    };
    let [first, second] = cases.as_slice() else {
        return false;
    };
    fn test(case: &Proposition) -> Option<(&ScalarTerm, bool)> {
        match case {
            Proposition::Equal(subject, ScalarTerm::Boolean(value))
            | Proposition::Equal(ScalarTerm::Boolean(value), subject)
                if subject.scalar_type() == ScalarType::Boolean =>
            {
                Some((subject, *value))
            }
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
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }
    matches!((test(first), test(second)), (Some((a, x)), Some((b, y))) if a == b && x != y)
}

/// The subject and the case each disjunct of a case exhaustion tests: one
/// whole input, each case named once. Whether these are all of its cases is
/// the kernel's to decide, from the sum's declaration.
pub fn case_exhaustion_cases(
    conclusion: &Proposition,
) -> Result<(PlaceId, Vec<StructuralCaseId>), ProofError> {
    const MISMATCH: ProofError = ProofError::RuleConclusionMismatch("structural case exhaustion");
    let disjuncts = match conclusion {
        Proposition::Disjunction(disjuncts) => disjuncts.as_slice(),
        membership @ Proposition::Truth
        | membership @ Proposition::Falsehood
        | membership @ Proposition::Atom(_)
        | membership @ Proposition::CpuSupports(_)
        | membership @ Proposition::Equal(..)
        | membership @ Proposition::LessThan(..)
        | membership @ Proposition::LessOrEqual(..)
        | membership @ Proposition::IntegerMathEqual(..)
        | membership @ Proposition::IntegerMathLessThan(..)
        | membership @ Proposition::IntegerMathLessOrEqual(..)
        | membership @ Proposition::IeeeFloatComparison { .. }
        | membership @ Proposition::ScalarIeeeFloatComparison { .. }
        | membership @ Proposition::StructuralCaseMembership { .. }
        | membership @ Proposition::Conjunction(_)
        | membership @ Proposition::Implication { .. }
        | membership @ Proposition::ContentConservation(_)
        | membership @ Proposition::FloatIntegerConversion(_)
        | membership @ Proposition::IeeeFloatIntegerExact { .. }
        | membership @ Proposition::IntegerIeeeFloatExact { .. }
        | membership @ Proposition::DeclarationIdentity(_)
        | membership @ Proposition::IsMere(_)
        | membership @ Proposition::Squash(_)
        | membership @ Proposition::Boxed(_)
        | membership @ Proposition::Universal { .. }
        | membership @ Proposition::PortWritten { .. }
        | membership @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(membership),
    };
    let mut root = None;
    let mut cases = Vec::with_capacity(disjuncts.len());
    for disjunct in disjuncts {
        let Proposition::StructuralCaseMembership { subject, case } = disjunct else {
            return Err(MISMATCH);
        };
        if !subject.path().is_empty()
            || *root.get_or_insert(subject.root()) != subject.root()
            || cases.contains(case)
        {
            return Err(MISMATCH);
        }
        cases.push(*case);
    }
    Ok((root.ok_or(MISMATCH)?, cases))
}

pub(crate) fn check_node_locally(
    context: &PropositionContext,
    assumptions: AssumptionScope<'_>,
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    let scope = RuleScope {
        context,
        assumptions,
        semantic_axioms,
        machine_parameter_values,
    };
    match &proof.rule {
        ProofRule::StructuralCaseExhaustion => {
            if !boolean_case_exhaustion(&proof.conclusion) {
                case_exhaustion_cases(&proof.conclusion)?;
            }
            acceptance
                .rules
                .insert(AcceptedProofRule::StructuralCaseExhaustion);
            Ok(())
        }
        ProofRule::IntegerFloatExact => {
            crate::check_integer_float_exact(context, &proof.conclusion)
                .map_err(|error| ProofError::FloatIntegerConversion(std::sync::Arc::new(error)))?;
            acceptance
                .rules
                .insert(AcceptedProofRule::IntegerFloatExact);
            Ok(())
        }
        ProofRule::FloatIntegerConversion { premise, computed } => {
            crate::check_float_integer_conversion(
                context,
                &proof.conclusion,
                &premise.conclusion,
                computed.as_ref().map(|proof| &proof.conclusion),
            )
            .map_err(|error| ProofError::FloatIntegerConversion(std::sync::Arc::new(error)))?;
            acceptance
                .rules
                .insert(AcceptedProofRule::FloatIntegerConversion);
            Ok(())
        }
        ProofRule::FloatMeaningNormalization(premises) => {
            crate::check_float_meaning_normalization(
                &proof.conclusion,
                premises.iter().map(|premise| &premise.conclusion),
            )
            .map_err(|error| ProofError::FloatMeaningNormalization(std::sync::Arc::new(error)))?;
            acceptance
                .rules
                .insert(AcceptedProofRule::FloatMeaningNormalization);
            Ok(())
        }
        ProofRule::IeeeFloatOrderChain(premises) => {
            crate::ieee_float_rules::check_chain(
                &proof.conclusion,
                premises.iter().map(|premise| &premise.conclusion),
            )?;
            acceptance
                .rules
                .insert(AcceptedProofRule::IeeeFloatOrderChain);
            Ok(())
        }
        ProofRule::IntegerMathRemainderZero(premises) => {
            math_remainder_zero::check(
                &proof.conclusion,
                premises.iter().map(|premise| &premise.conclusion),
            )?;
            acceptance
                .rules
                .insert(AcceptedProofRule::IntegerMathRemainderZero);
            Ok(())
        }
        ProofRule::Primitive(_) => propositional_rules::check_primitive(&scope, proof, acceptance),
        ProofRule::SemanticAxiom { .. } => check_semantic_axiom(&scope, proof, acceptance),
        ProofRule::Assumption { .. } => check_assumption(&scope, proof, acceptance),
        ProofRule::ConjunctionIntroduction(_) => check_conjunction_introduction(proof, acceptance),
        ProofRule::ConjunctionElimination { .. } => {
            propositional_rules::check_conjunction_elimination(proof, acceptance)
        }
        ProofRule::DisjunctionIntroduction { .. } => {
            propositional_rules::check_disjunction_introduction(proof, acceptance)
        }
        ProofRule::DisjunctionElimination { .. } => {
            propositional_rules::check_disjunction_elimination(proof, acceptance)
        }
        ProofRule::ImplicationIntroduction { .. } => {
            propositional_rules::check_implication_introduction(proof, acceptance)
        }
        ProofRule::ImplicationElimination { .. } => {
            propositional_rules::check_implication_elimination(proof, acceptance)
        }
        ProofRule::EqualitySymmetry { .. } => check_equality_symmetry(proof, acceptance),
        ProofRule::PredicateDenotation { .. } => {
            equality_rules::check_predicate_denotation(&scope, proof, acceptance)
        }
        ProofRule::ValueEqualityTransport { .. } => {
            equality_rules::check_value_equality_transport(&scope, proof, acceptance)
        }
        ProofRule::EqualityTransitivity { .. } => check_equality_transitivity(proof, acceptance),
        ProofRule::IntegerSubtractOrder { .. } => check_integer_subtract_order(proof, acceptance),
        ProofRule::IntegerAddOrder { .. } => check_integer_add_order(proof, acceptance),
        ProofRule::IntegerSubtractAntitone { .. } => {
            integer_order_rules::check_integer_subtract_antitone(proof, acceptance)
        }
        ProofRule::IntegerOrderDiscreteness { .. } => {
            integer_order_rules::check_integer_order_discreteness(proof, acceptance)
        }
        ProofRule::IntegerOrderWeakening { .. } => check_integer_order_weakening(proof, acceptance),
        ProofRule::IntegerLessOrEqualTransitivity { .. } => {
            integer_order_rules::check_integer_less_or_equal_transitivity(proof, acceptance)
        }
        ProofRule::IntegerStrictOrderTransitivity { .. } => {
            integer_order_rules::check_integer_strict_order_transitivity(proof, acceptance)
        }
        ProofRule::IntegerOrderSubstitution { .. } => {
            integer_order_rules::check_integer_order_substitution(proof, acceptance)
        }
        ProofRule::IntegerOrderAntisymmetry { .. } => {
            integer_order_rules::check_integer_order_antisymmetry(proof, acceptance)
        }
        ProofRule::IntegerMathOrderTranslation { .. } => {
            integer_order_rules::check_integer_math_order_translation(proof, acceptance)
        }
        ProofRule::IntegerMultiplyOrder { .. } => {
            integer_order_rules::check_integer_multiply_order(proof, acceptance)
        }
        ProofRule::IntegerAffineBound { .. } | ProofRule::IntegerCastBound { .. } => {
            integer_bound_rules::check_integer_cited_bound(&scope, proof, acceptance)
        }
        ProofRule::IntegerExactAddDefinitionBound { .. }
        | ProofRule::IntegerExactSubtractDefinitionBound { .. } => {
            integer_bound_rules::check_integer_exact_definition_bound(&scope, proof, acceptance)
        }
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {
            integer_bound_rules::check_integer_correlated_forbidden_roots(&scope, proof, acceptance)
        }
        ProofRule::IntegerPowerOfTwoOrder { order } => {
            acceptance
                .rules
                .insert(AcceptedProofRule::IntegerPowerOfTwoOrder);
            power_of_two_order::check(&order.conclusion, &proof.conclusion)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofError {
    MalformedProposition(semantic_vocabulary::PropositionError),
    PrimitiveJudgment(KernelError),
    UnknownSemanticAxiom(usize),
    SemanticAxiomConclusionMismatch(usize, std::sync::Arc<crate::StatementMismatch>),
    UnknownAssumption(usize),
    AssumptionConclusionMismatch(usize, std::sync::Arc<crate::StatementMismatch>),
    UnknownConjunct(usize),
    UnknownDisjunct(usize),
    ConjunctionArityMismatch,
    ConjunctConclusionMismatch,
    DisjunctConclusionMismatch,
    DisjunctionArityMismatch,
    DisjunctionBranchConclusionMismatch,
    ImplicationPremiseMismatch,
    ImplicationConclusionMismatch,
    EqualityMiddleMismatch,
    EqualityAlgebraMismatch,
    EqualityConclusionMismatch,
    PredicateDenotation(std::sync::Arc<crate::PredicateDenotationError>),
    IntegerOrderMiddleMismatch,
    IntegerOrderConclusionMismatch,
    IeeeFloatOrderMismatch(&'static str),
    FloatMeaningNormalization(std::sync::Arc<crate::FloatMeaningNormalizationError>),
    FloatIntegerConversion(std::sync::Arc<crate::FloatIntegerError>),
    UnknownIntegerOrderEndpoint(usize),
    IntegerOrderUnchangedEndpointMismatch,
    IntegerOrderSubstitutionMismatch,
    IntegerAffineWitness(IntegerAffineWitnessError),
    IntegerAffineBoundConversion(IntegerAffineBoundConversionError),
    IntegerCastChainWitness(IntegerCastChainWitnessError),
    IntegerCastBoundConversion(IntegerCastBoundConversionError),
    IntegerCorrelatedForbiddenRootDefinitionBoundary,
    IntegerCorrelatedForbiddenRootRequirementBoundary,
    IntegerCorrelatedForbiddenRootWitness(IntegerCorrelatedForbiddenRootWitnessError),
    IntegerCorrelatedForbiddenRootConversion(IntegerCorrelatedForbiddenRootConversionError),
    ProofEvidenceConclusionMismatch(std::sync::Arc<crate::StatementMismatch>),
    RuleConclusionMismatch(&'static str),
    RulePremiseMismatch(&'static str),
    MathematicalCore(std::sync::Arc<BoundedDenotationError>),
}

impl std::fmt::Display for ProofError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ProofEvidenceConclusionMismatch(detail) => write!(
                formatter,
                "requested {}; proof evidence proves {}",
                detail.required, detail.supplied
            ),
            Self::AssumptionConclusionMismatch(index, detail) => write!(
                formatter,
                "assumption {index}: proof requires {}; supplied {}",
                detail.required, detail.supplied
            ),
            Self::SemanticAxiomConclusionMismatch(index, detail) => write!(
                formatter,
                "semantic axiom {index}: proof requires {}; supplied {}",
                detail.required, detail.supplied
            ),
            Self::MalformedProposition(_)
            | Self::PrimitiveJudgment(_)
            | Self::UnknownSemanticAxiom(_)
            | Self::UnknownAssumption(_)
            | Self::UnknownConjunct(_)
            | Self::UnknownDisjunct(_)
            | Self::ConjunctionArityMismatch
            | Self::ConjunctConclusionMismatch
            | Self::DisjunctConclusionMismatch
            | Self::DisjunctionArityMismatch
            | Self::DisjunctionBranchConclusionMismatch
            | Self::ImplicationPremiseMismatch
            | Self::ImplicationConclusionMismatch
            | Self::EqualityMiddleMismatch
            | Self::EqualityAlgebraMismatch
            | Self::EqualityConclusionMismatch
            | Self::PredicateDenotation(_)
            | Self::IntegerOrderMiddleMismatch
            | Self::IntegerOrderConclusionMismatch
            | Self::IeeeFloatOrderMismatch(_)
            | Self::FloatMeaningNormalization(_)
            | Self::FloatIntegerConversion(_)
            | Self::UnknownIntegerOrderEndpoint(_)
            | Self::IntegerOrderUnchangedEndpointMismatch
            | Self::IntegerOrderSubstitutionMismatch
            | Self::IntegerAffineWitness(_)
            | Self::IntegerAffineBoundConversion(_)
            | Self::IntegerCastChainWitness(_)
            | Self::IntegerCastBoundConversion(_)
            | Self::IntegerCorrelatedForbiddenRootDefinitionBoundary
            | Self::IntegerCorrelatedForbiddenRootRequirementBoundary
            | Self::IntegerCorrelatedForbiddenRootWitness(_)
            | Self::IntegerCorrelatedForbiddenRootConversion(_)
            | Self::RuleConclusionMismatch(_)
            | Self::RulePremiseMismatch(_)
            | Self::MathematicalCore(_) => write!(formatter, "{self:?}"),
        }
    }
}

impl std::error::Error for ProofError {}

#[cfg(test)]
pub(crate) fn assumption_proof(conclusion: Proposition, index: usize) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::Assumption { index },
    }
}

#[cfg(test)]
pub(crate) fn semantic_axiom_proof(conclusion: Proposition, index: usize) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::SemanticAxiom { index },
    }
}

pub(crate) fn scalar_order(proposition: &Proposition) -> Option<(bool, &ScalarTerm, &ScalarTerm)> {
    match proposition {
        Proposition::LessThan(left, right) => Some((true, left, right)),
        Proposition::LessOrEqual(left, right) => Some((false, left, right)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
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
    }
}

pub(crate) fn mathematical_order(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    match proposition {
        Proposition::IntegerMathLessThan(left, right) => Some((true, left, right)),
        Proposition::IntegerMathLessOrEqual(left, right) => Some((false, left, right)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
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
    }
}

pub(crate) fn purge_thread_local_scratch() {
    traversal::purge_thread_local_scratch();
}

#[cfg(test)]
mod disjunction_elimination;

#[cfg(test)]
#[path = "integer_order/substitution_tests.rs"]
mod order_substitution_tests;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod roster_flat_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    #[test]
    fn premise_roster_spills_rehashes_and_dedups_chained_indices() {
        let mut roster = PremiseRoster::default();
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let mk_prop = |value: u128| {
            let term = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(value)).unwrap();
            Proposition::Equal(term.clone(), term)
        };
        // Insert 64 distinct indices (crossing inline 16 -> 64 buckets -> 128 rehash)
        // plus duplicate propositions and chained shadowed propositions on index 3.
        for index in 0..64usize {
            let proposition = mk_prop(index as u128);
            roster.record(index, &proposition);
            roster.record(index, &proposition);
        }
        assert_eq!(roster.premises.len(), 64);

        let shadow_a = mk_prop(1000);
        let shadow_b = mk_prop(2000);
        roster.record(3, &shadow_a);
        roster.record(3, &shadow_a);
        roster.record(3, &shadow_b);
        roster.record(3, &mk_prop(3));
        assert_eq!(roster.premises.len(), 66);
    }
}
