// Constant-RAM online streaming proof verifier (`verify_online_proof_stream`).
//
// Consumes a pre-order `OnlineProofStream` (backed directly by an oracle
// bitstream reader + literal reader) in O(nodes) time and O(depth) stack RAM
// without ever allocating a syntactic `ProofNode` AST tree on the heap.
//
// Supports both top-down synthesized conclusions and bottom-up (post-order)
// deferred conclusions for unscoped deterministic rules. Every streamed node
// is validated against `PropositionContext`, checked by `check_node_locally`,
// elaborated by `Elaboration`, and independently re-checked in
// `mathematical_kernel` through the exact same `CheckedIntegerPrefix` delta /
// `verify_mathematical_proof_evidence` path as `verify_proof_evidence_borrowed`.

use std::sync::Arc;

use mathematical_kernel::{
    Budget, MathematicalProofEvidence, Term, TermHandle, proof_evidence_assumption_closure_count,
    verify_mathematical_proof_evidence,
};
use semantic_vocabulary::{
    EvidenceIdentity, IntegerMathTerm, Proposition, PropositionContext, ValueId,
};
use terminal_psi::{
    IntegerAffineWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
    PrimitiveJudgment, ProofNode, ProofRule, ProofSystemMarker,
};

use super::elaboration::{ChildEvidence, Elaboration, Scope};
use super::{
    BoundedDenotationError, BoundedVerifierGuard, MAX_ELABORATION_NODES,
    required_integer_theory_tier_for_premises,
};
use crate::admission::{AcceptedFactRoute, EvidenceError};
use crate::proof::{
    AcceptanceBuilder, AcceptedProofRule, AssumptionScope, MathematicalCoreDecision,
    MathematicalJudgmentReceipt, ProofError, check_node_locally,
};

/// Shallow, non-recursive rule header streamed from an oracle bitstream
/// (carries zero child `Arc<ProofNode>` pointers).
#[derive(Clone, Debug)]
pub enum OnlineProofRule {
    ValueEqualityTransport {
        equality_count: usize,
    },
    PredicateDenotation,
    Primitive(PrimitiveJudgment),
    SemanticAxiom {
        index: usize,
    },
    Assumption {
        index: usize,
    },
    ConjunctionIntroduction {
        count: usize,
    },
    ConjunctionElimination {
        conjunct: usize,
    },
    DisjunctionIntroduction {
        index: usize,
    },
    DisjunctionElimination {
        branch_count: usize,
    },
    ImplicationIntroduction,
    ImplicationElimination,
    EqualityTransitivity {
        right_first: bool,
    },
    EqualitySymmetry,
    IntegerOrderWeakening,
    IntegerOrderDiscreteness,
    IntegerMathOrderTranslation {
        addend: Arc<IntegerMathTerm>,
    },
    IntegerOrderAntisymmetry,
    IntegerSubtractOrder,
    IntegerAddOrder,
    IntegerSubtractAntitone,
    IntegerLessOrEqualTransitivity {
        right_first: bool,
    },
    IntegerStrictOrderTransitivity {
        right_first: bool,
    },
    IntegerOrderSubstitution {
        endpoint: usize,
        order_mode: u8,
    },
    IntegerAffineBound {
        witness: Arc<IntegerAffineWitness>,
    },
    IntegerExactAddDefinitionBound {
        definition_axiom: usize,
    },
    IntegerExactSubtractDefinitionBound {
        definition_axiom: usize,
    },
    IntegerCastBound {
        witness: Arc<IntegerCastChainWitness>,
    },
    IntegerCorrelatedForbiddenRoots {
        witness: Arc<IntegerCorrelatedForbiddenRootWitness>,
    },
    IntegerPowerOfTwoOrder,
    IeeeFloatOrderChain {
        count: usize,
    },
    FloatMeaningNormalization {
        count: usize,
    },
    FloatIntegerConversion {
        has_computed: bool,
    },
    IntegerFloatExact,
    StructuralCaseExhaustion,
    IntegerMultiplyOrder,
    IntegerMathRemainderZero {
        count: usize,
    },
}

impl OnlineProofRule {
    #[inline]
    pub fn child_count(&self) -> Result<usize, ProofError> {
        match self {
            Self::Primitive(_)
            | Self::SemanticAxiom { .. }
            | Self::Assumption { .. }
            | Self::IntegerCorrelatedForbiddenRoots { .. }
            | Self::IntegerFloatExact
            | Self::StructuralCaseExhaustion => Ok(0),
            Self::PredicateDenotation
            | Self::ConjunctionElimination { .. }
            | Self::DisjunctionIntroduction { .. }
            | Self::ImplicationIntroduction
            | Self::EqualitySymmetry
            | Self::IntegerOrderWeakening
            | Self::IntegerOrderDiscreteness
            | Self::IntegerMathOrderTranslation { .. }
            | Self::IntegerAffineBound { .. }
            | Self::IntegerCastBound { .. }
            | Self::IntegerPowerOfTwoOrder => Ok(1),
            Self::ImplicationElimination
            | Self::EqualityTransitivity { .. }
            | Self::IntegerOrderAntisymmetry
            | Self::IntegerSubtractOrder
            | Self::IntegerAddOrder
            | Self::IntegerLessOrEqualTransitivity { .. }
            | Self::IntegerStrictOrderTransitivity { .. }
            | Self::IntegerOrderSubstitution { .. }
            | Self::IntegerExactAddDefinitionBound { .. }
            | Self::IntegerExactSubtractDefinitionBound { .. }
            | Self::IntegerMultiplyOrder => Ok(2),
            Self::IntegerSubtractAntitone => Ok(3),
            Self::FloatIntegerConversion { has_computed } => Ok(1 + usize::from(*has_computed)),
            Self::ValueEqualityTransport { equality_count } => equality_count
                .checked_add(1)
                .ok_or(ProofError::RulePremiseMismatch("value equality transport")),
            Self::DisjunctionElimination { branch_count } => branch_count
                .checked_add(1)
                .ok_or(ProofError::DisjunctionArityMismatch),
            Self::ConjunctionIntroduction { count }
            | Self::IeeeFloatOrderChain { count }
            | Self::FloatMeaningNormalization { count }
            | Self::IntegerMathRemainderZero { count } => Ok(*count),
        }
    }
}

// A batch introduces a conjunction above the original goals. The premises
// classifier only upgrades top-level order statements from Core to Order
// when it has no proof tree. Keep those theorems available below the root.
fn stream_tier(
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
) -> Option<mathematical_kernel::arithmetic::IntegerTheoryTier> {
    use mathematical_kernel::arithmetic::IntegerTheoryTier;
    let tier = required_integer_theory_tier_for_premises(goal, assumptions, axioms);
    if tier == Some(IntegerTheoryTier::Core) && matches!(goal, Proposition::Conjunction(_)) {
        Some(IntegerTheoryTier::Order)
    } else {
        tier
    }
}

/// Online pre-order proof stream consumed directly by
/// [`verify_online_proof_stream`] without materializing a `ProofNode` AST.
///
/// Child ordering matches canonical oracle decode order:
/// - `ImplicationElimination`: `[premise, implication]`
/// - `IntegerOrderSubstitution`: `[equality, relation]` when `order_mode == 0`,
///   `[relation, equality]` when `order_mode == 1 | 2`
/// - `EqualityTransitivity` / `IntegerLessOrEqualTransitivity` /
///   `IntegerStrictOrderTransitivity`: `[right, left]` when `right_first == true`,
///   `[left, right]` otherwise
/// - `ValueEqualityTransport`: `[equalities..., premise]`
/// - `DisjunctionElimination`: `[disjunction, branches...]`
/// - All other rules: field declaration order.
pub trait OnlineProofStream {
    /// Explicit streams can omit sibling references during decoding. The verifier
    /// still checks every child against the locally reconstructed rule.
    const NEEDS_CHILD_CONCLUSIONS: bool = true;

    /// Scheduling hint only. Admission recomputes the theory from the actual chunk.
    fn integer_theory_bucket(
        goal: &Proposition,
        assumptions: &[Proposition],
        axioms: &[Proposition],
    ) -> u8
    where
        Self: Sized,
    {
        stream_tier(goal, assumptions, axioms).map_or(0, |tier| tier as u8 + 1)
    }

    fn next_root(
        &mut self,
        goal: &Proposition,
    ) -> Result<(Option<Proposition>, OnlineProofRule), ProofError>;

    fn next_child(
        &mut self,
        parent_rule: &OnlineProofRule,
        parent_conclusion: Option<&Proposition>,
        prior_child_conclusions: &[&Proposition],
        position: usize,
    ) -> Result<(Option<Proposition>, OnlineProofRule), ProofError>;

    fn finish_regular_node(
        &mut self,
        rule: &OnlineProofRule,
        conclusion: Option<Proposition>,
        child_conclusions: &[&Proposition],
    ) -> Result<Proposition, ProofError>;

    fn push_local_scope(&mut self, assumption: Option<Proposition>);
    fn pop_local_scope(&mut self);
    fn finish(&mut self) -> Result<(), ProofError>;
}

/// Verifies a streamed oracle proof directly in O(nodes) time and O(depth)
/// stack RAM (zero retained `ProofNode` tree), enforcing local rule checks,
/// step budget, exact stream termination, and independent `mathematical_kernel`
/// re-decision.
#[allow(clippy::too_many_arguments)]
pub fn verify_online_proof_stream<Stream: OnlineProofStream>(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    identity: EvidenceIdentity,
    proof_system_marker: ProofSystemMarker,
    stream: &mut Stream,
) -> Result<AcceptedFactRoute, EvidenceError> {
    #[cfg(test)]
    crate::bounded_observations::record_admission();
    #[cfg(test)]
    crate::bounded_observations::record_denotation();

    context
        .validate(goal)
        .map_err(EvidenceError::MalformedProposition)?;
    for assumption in assumptions {
        context.validate(assumption).map_err(|error| {
            EvidenceError::ProofEvidence(ProofError::MalformedProposition(error))
        })?;
    }
    for axiom in semantic_axioms {
        context.validate(axiom).map_err(|error| {
            EvidenceError::ProofEvidence(ProofError::MalformedProposition(error))
        })?;
    }

    let tier = stream_tier(goal, assumptions, semantic_axioms);
    let prefix = tier.map(mathematical_kernel::arithmetic::CheckedIntegerPrefix::get);
    let mut verifier_guard = BoundedVerifierGuard::acquire();
    let verifier = verifier_guard.get_mut();
    let same_tier = verifier.tier == tier;
    let mut denotation = verifier
        .denotation
        .take()
        .expect("pooled verifier holds a denotation");
    match prefix {
        Some(checked_prefix) => {
            denotation.reset_for_checked_integer_prefix(same_tier, checked_prefix)
        }
        None => denotation.reset_empty(),
    }
    verifier.tier = tier;

    let scratch = std::mem::take(&mut verifier.scratch);
    let machine_parameters: &[ValueId] = &[];
    let mut elaboration = Elaboration::uninitialized(
        denotation,
        scratch,
        context,
        assumptions,
        semantic_axioms,
        machine_parameters,
        true,
    );
    let mut acceptance = AcceptanceBuilder::default();
    acceptance.ambient_assumption_count = assumptions.len();
    let mut budget = Budget::default();

    let stream_outcome = (|| -> Result<TermHandle, EvidenceError> {
        elaboration.initialize(goal).map_err(map_denotation_error)?;
        let initial_scope = Scope::current(&elaboration);
        let result = drive_online_stream(
            &mut elaboration,
            context,
            goal,
            assumptions,
            semantic_axioms,
            &mut acceptance,
            &mut budget,
            stream,
        );
        if result.is_ok() {
            initial_scope.assert_current(&elaboration);
        } else {
            initial_scope.restore(&mut elaboration);
        }
        result
    })();

    let (denotation, scratch, expected) = elaboration.into_reusable_parts();
    verifier.denotation = Some(denotation);
    verifier.scratch = scratch;
    let elaborated_term = stream_outcome?;

    let denotation = verifier
        .denotation
        .as_mut()
        .expect("pooled verifier holds a denotation");
    let receipt = match prefix {
        Some(checked_prefix) => {
            let prefix_len = checked_prefix.signature_len();
            debug_assert!(denotation.declarations.len() >= prefix_len);
            debug_assert_eq!(
                &denotation.declarations[..prefix_len],
                checked_prefix.signature_declarations()
            );
            let assumption_closure = checked_prefix
                .verify_delta_proof_evidence_with_assumption_count(
                    &mut denotation.arena,
                    &denotation.declarations[prefix_len..],
                    0,
                    &verifier.scratch.context_bindings,
                    elaborated_term,
                    expected,
                    &mut budget,
                )
                .map_err(|error| map_denotation_error(BoundedDenotationError::Kernel(error)))?;
            MathematicalJudgmentReceipt::from_counts(
                denotation.declarations.len(),
                assumption_closure,
                verifier.scratch.context_bindings.len(),
                denotation.arena.len(),
            )
        }
        None => {
            let evidence = MathematicalProofEvidence {
                signature: std::mem::take(&mut denotation.declarations),
                level_arity: 0,
                context: std::mem::take(&mut verifier.scratch.context_bindings),
                term: elaborated_term,
                expected,
            };
            let verified =
                verify_mathematical_proof_evidence(&mut denotation.arena, &evidence, &mut budget)
                    .map_err(|error| map_denotation_error(BoundedDenotationError::Kernel(error)));
            let computed = verified.map(|()| {
                let assumption_closure =
                    proof_evidence_assumption_closure_count(&denotation.arena, &evidence);
                MathematicalJudgmentReceipt::with_assumption_closure(
                    &denotation.arena,
                    &evidence,
                    assumption_closure,
                )
            });
            denotation.declarations = evidence.signature;
            verifier.scratch.context_bindings = evidence.context;
            computed?
        }
    };

    Ok(AcceptedFactRoute::ProofEvidenceDerived {
        identity,
        proof_system_marker,
        acceptance: acceptance.finish(MathematicalCoreDecision::Judged(receipt)),
    })
}

#[inline]
fn map_denotation_error(error: BoundedDenotationError) -> EvidenceError {
    match error {
        BoundedDenotationError::ProofEvidence(proof_error) => {
            EvidenceError::ProofEvidence(proof_error)
        }
        BoundedDenotationError::Unsupported(_)
        | BoundedDenotationError::Kernel(_)
        | BoundedDenotationError::DepthLimitExceeded => {
            EvidenceError::ProofEvidence(ProofError::MathematicalCore(Arc::new(error)))
        }
    }
}

type ChildrenBuffer = Vec<(Proposition, TermHandle)>;

#[derive(Default)]
struct StreamScratch {
    free: Vec<ChildrenBuffer>,
    shells: Vec<Arc<ProofNode>>,
}

fn with_references<'a, Output>(
    mut references: impl ExactSizeIterator<Item = &'a Proposition>,
    apply: impl FnOnce(&[&'a Proposition]) -> Output,
) -> Output {
    match references.len() {
        0 => apply(&[]),
        1..=3 => {
            let count = references.len();
            let mut inline = [references.next().expect("nonempty slice"); 3];
            for (slot, reference) in inline[1..].iter_mut().zip(references) {
                *slot = reference;
            }
            apply(&inline[..count])
        }
        _ => apply(&references.collect::<Vec<_>>()),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_and_elaborate_shallow_node(
    elaboration: &mut Elaboration<'_>,
    context: &PropositionContext,
    ambient_assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    acceptance: &mut AcceptanceBuilder,
    budget: &mut Budget,
    conclusion: Proposition,
    header: OnlineProofRule,
    scratch: &mut StreamScratch,
    mut children: ChildrenBuffer,
    skip_disjunction_ascribe: bool,
) -> Result<(Proposition, TermHandle), EvidenceError> {
    // Reorder children from canonical oracle decode order to `ProofRule` field
    // order (matching `PartialNode::new` in `elaboration.rs`).
    match &header {
        OnlineProofRule::ImplicationElimination => {
            if children.len() != 2 {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::RulePremiseMismatch("binary rule arity"),
                ));
            }
            children.swap(0, 1);
        }
        OnlineProofRule::EqualityTransitivity { right_first }
        | OnlineProofRule::IntegerLessOrEqualTransitivity { right_first }
        | OnlineProofRule::IntegerStrictOrderTransitivity { right_first } => {
            if children.len() != 2 {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::RulePremiseMismatch("binary rule arity"),
                ));
            }
            if *right_first {
                children.swap(0, 1);
            }
        }
        OnlineProofRule::IntegerOrderSubstitution { order_mode, .. } => {
            if children.len() != 2 {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::RulePremiseMismatch("binary rule arity"),
                ));
            }
            if *order_mode == 0 {
                children.swap(0, 1);
            }
        }
        OnlineProofRule::ValueEqualityTransport { equality_count } => {
            if children.len() != equality_count.saturating_add(1) {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::RulePremiseMismatch("value equality transport"),
                ));
            }
            children.rotate_right(1);
        }
        OnlineProofRule::PredicateDenotation
        | OnlineProofRule::Primitive(_)
        | OnlineProofRule::SemanticAxiom { .. }
        | OnlineProofRule::Assumption { .. }
        | OnlineProofRule::ConjunctionIntroduction { .. }
        | OnlineProofRule::ConjunctionElimination { .. }
        | OnlineProofRule::DisjunctionIntroduction { .. }
        | OnlineProofRule::DisjunctionElimination { .. }
        | OnlineProofRule::ImplicationIntroduction
        | OnlineProofRule::EqualitySymmetry
        | OnlineProofRule::IntegerOrderWeakening
        | OnlineProofRule::IntegerOrderDiscreteness
        | OnlineProofRule::IntegerMathOrderTranslation { .. }
        | OnlineProofRule::IntegerOrderAntisymmetry
        | OnlineProofRule::IntegerSubtractOrder
        | OnlineProofRule::IntegerAddOrder
        | OnlineProofRule::IntegerSubtractAntitone
        | OnlineProofRule::IntegerAffineBound { .. }
        | OnlineProofRule::IntegerExactAddDefinitionBound { .. }
        | OnlineProofRule::IntegerExactSubtractDefinitionBound { .. }
        | OnlineProofRule::IntegerCastBound { .. }
        | OnlineProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | OnlineProofRule::IntegerPowerOfTwoOrder
        | OnlineProofRule::IeeeFloatOrderChain { .. }
        | OnlineProofRule::FloatMeaningNormalization { .. }
        | OnlineProofRule::FloatIntegerConversion { .. }
        | OnlineProofRule::IntegerFloatExact
        | OnlineProofRule::StructuralCaseExhaustion
        | OnlineProofRule::IntegerMultiplyOrder
        | OnlineProofRule::IntegerMathRemainderZero { .. } => {}
    }

    // The rule borrows shells through Arc clones only until finish_regular.
    // Keep one unique shell per sibling slot between reductions.
    scratch
        .shells
        .resize_with(scratch.shells.len().max(children.len()), || {
            Arc::new(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
            })
        });
    let child_nodes = &mut scratch.shells[..children.len()];
    for (node, (child, _)) in child_nodes.iter_mut().zip(&mut children) {
        Arc::get_mut(node)
            .expect("previous shallow rule dropped")
            .conclusion = std::mem::replace(child, Proposition::Truth);
    }
    let shallow_rule = build_shallow_rule(header, child_nodes)?;
    let shallow_node = ProofNode {
        conclusion,
        rule: shallow_rule,
    };

    with_references(elaboration.local_roster.iter(), |local_refs| {
        let assumption_scope = AssumptionScope {
            ambient: ambient_assumptions,
            local: local_refs,
        };
        check_node_locally(
            context,
            assumption_scope,
            semantic_axioms,
            &[],
            &shallow_node,
            acceptance,
        )
        .map_err(EvidenceError::ProofEvidence)
    })?;

    let pairs: Vec<(&ProofNode, TermHandle)> = child_nodes
        .iter()
        .map(Arc::as_ref)
        .zip(children.drain(..).map(|(_, term)| term))
        .collect();
    let mut child_evidence = ChildEvidence::from_pairs(pairs);
    let term = elaboration
        .finish_regular(
            &shallow_node,
            &mut child_evidence,
            &[],
            budget,
            skip_disjunction_ascribe,
        )
        .map_err(map_denotation_error)?;
    child_evidence.finish();
    if children.capacity() != 0 {
        scratch.free.push(children);
    }
    Ok((shallow_node.conclusion, term))
}

fn build_shallow_rule(
    header: OnlineProofRule,
    children: &[Arc<ProofNode>],
) -> Result<ProofRule, EvidenceError> {
    let at = |position: usize| -> Result<Arc<ProofNode>, EvidenceError> {
        children
            .get(position)
            .cloned()
            .ok_or(EvidenceError::ProofEvidence(
                ProofError::RulePremiseMismatch("online proof stream arity"),
            ))
    };
    let rule = match header {
        OnlineProofRule::ValueEqualityTransport { equality_count } => {
            if children.len() != equality_count + 1 {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::RulePremiseMismatch("value equality transport"),
                ));
            }
            ProofRule::ValueEqualityTransport {
                premise: at(0)?,
                equalities: children[1..].to_vec(),
            }
        }
        OnlineProofRule::PredicateDenotation => ProofRule::PredicateDenotation { premise: at(0)? },
        OnlineProofRule::Primitive(judgment) => ProofRule::Primitive(judgment),
        OnlineProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom { index },
        OnlineProofRule::Assumption { index } => ProofRule::Assumption { index },
        OnlineProofRule::ConjunctionIntroduction { count } => {
            if children.len() != count {
                return Err(EvidenceError::ProofEvidence(
                    ProofError::ConjunctionArityMismatch,
                ));
            }
            ProofRule::ConjunctionIntroduction(children.to_vec())
        }
        OnlineProofRule::ConjunctionElimination { conjunct } => ProofRule::ConjunctionElimination {
            conjunction: at(0)?,
            conjunct,
        },
        OnlineProofRule::DisjunctionIntroduction { index } => ProofRule::DisjunctionIntroduction {
            disjunct: at(0)?,
            index,
        },
        OnlineProofRule::DisjunctionElimination { .. }
        | OnlineProofRule::ImplicationIntroduction => {
            return Err(EvidenceError::ProofEvidence(
                ProofError::RulePremiseMismatch("scoped rule handled by frame machine"),
            ));
        }
        OnlineProofRule::ImplicationElimination => ProofRule::ImplicationElimination {
            implication: at(0)?,
            premise: at(1)?,
        },
        OnlineProofRule::EqualityTransitivity { .. } => ProofRule::EqualityTransitivity {
            left_equals_middle: at(0)?,
            middle_equals_right: at(1)?,
        },
        OnlineProofRule::EqualitySymmetry => ProofRule::EqualitySymmetry { equality: at(0)? },
        OnlineProofRule::IntegerOrderWeakening => {
            ProofRule::IntegerOrderWeakening { relation: at(0)? }
        }
        OnlineProofRule::IntegerOrderDiscreteness => {
            ProofRule::IntegerOrderDiscreteness { relation: at(0)? }
        }
        OnlineProofRule::IntegerMathOrderTranslation { addend } => {
            ProofRule::IntegerMathOrderTranslation {
                relation: at(0)?,
                addend,
            }
        }
        OnlineProofRule::IntegerOrderAntisymmetry => ProofRule::IntegerOrderAntisymmetry {
            forward: at(0)?,
            backward: at(1)?,
        },
        OnlineProofRule::IntegerSubtractOrder => ProofRule::IntegerSubtractOrder {
            difference: at(0)?,
            positive: at(1)?,
        },
        OnlineProofRule::IntegerAddOrder => ProofRule::IntegerAddOrder {
            sum: at(0)?,
            positive: at(1)?,
        },
        OnlineProofRule::IntegerSubtractAntitone => ProofRule::IntegerSubtractAntitone {
            smaller: at(0)?,
            larger: at(1)?,
            order: at(2)?,
        },
        OnlineProofRule::IntegerLessOrEqualTransitivity { .. } => {
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: at(0)?,
                middle_less_or_equal_right: at(1)?,
            }
        }
        OnlineProofRule::IntegerStrictOrderTransitivity { .. } => {
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: at(0)?,
                middle_to_right: at(1)?,
            }
        }
        OnlineProofRule::IntegerOrderSubstitution { endpoint, .. } => {
            ProofRule::IntegerOrderSubstitution {
                relation: at(0)?,
                equality: at(1)?,
                endpoint,
            }
        }
        OnlineProofRule::IntegerAffineBound { witness } => ProofRule::IntegerAffineBound {
            root_bound: at(0)?,
            witness,
        },
        OnlineProofRule::IntegerExactAddDefinitionBound { definition_axiom } => {
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: at(0)?,
                right_bound: at(1)?,
                definition_axiom,
            }
        }
        OnlineProofRule::IntegerExactSubtractDefinitionBound { definition_axiom } => {
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: at(0)?,
                right_bound: at(1)?,
                definition_axiom,
            }
        }
        OnlineProofRule::IntegerCastBound { witness } => ProofRule::IntegerCastBound {
            root_bound: at(0)?,
            witness,
        },
        OnlineProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
            ProofRule::IntegerCorrelatedForbiddenRoots { witness }
        }
        OnlineProofRule::IntegerPowerOfTwoOrder => {
            ProofRule::IntegerPowerOfTwoOrder { order: at(0)? }
        }
        OnlineProofRule::IeeeFloatOrderChain { .. } => {
            ProofRule::IeeeFloatOrderChain(children.to_vec())
        }
        OnlineProofRule::FloatMeaningNormalization { .. } => {
            ProofRule::FloatMeaningNormalization(children.to_vec())
        }
        OnlineProofRule::FloatIntegerConversion { has_computed } => {
            ProofRule::FloatIntegerConversion {
                premise: at(0)?,
                computed: if has_computed { Some(at(1)?) } else { None },
            }
        }
        OnlineProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
        OnlineProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
        OnlineProofRule::IntegerMultiplyOrder => ProofRule::IntegerMultiplyOrder {
            nonnegative: at(0)?,
            relation: at(1)?,
        },
        OnlineProofRule::IntegerMathRemainderZero { .. } => {
            ProofRule::IntegerMathRemainderZero(children.to_vec())
        }
    };
    Ok(rule)
}

#[allow(clippy::too_many_arguments)]
fn drive_online_stream<Stream: OnlineProofStream>(
    elaboration: &mut Elaboration<'_>,
    context: &PropositionContext,
    goal: &Proposition,
    ambient_assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    acceptance: &mut AcceptanceBuilder,
    budget: &mut Budget,
    stream: &mut Stream,
) -> Result<TermHandle, EvidenceError> {
    struct DisjContext {
        parent_rule: OnlineProofRule,
        parent_conclusion: Proposition,
        disjunction_conclusion: Proposition,
        disjuncts: Vec<Proposition>,
        goal_term: TermHandle,
    }

    enum OnlineFrame {
        Regular {
            conclusion: Option<Proposition>,
            header: OnlineProofRule,
            total_children: usize,
            children: Vec<(Proposition, TermHandle)>,
        },
        Imp {
            conclusion: Proposition,
            body_expected: Proposition,
            domain: TermHandle,
            scope: Scope,
        },
        DisjAwait {
            parent_rule: OnlineProofRule,
            conclusion: Proposition,
            branch_count: usize,
            is_root: bool,
        },
        DisjCaseZero {
            shared: Arc<DisjContext>,
            offset: usize,
            scrutinee: TermHandle,
            first_type: TermHandle,
            scope: Scope,
        },
        DisjCaseOne {
            shared: Arc<DisjContext>,
            offset: usize,
            scrutinee: TermHandle,
            first_type: TermHandle,
            rest_type: TermHandle,
            zero_branch: TermHandle,
            scope: Scope,
            nested: bool,
        },
    }

    let validate_streamed_node = |elaboration: &mut Elaboration<'_>,
                                  conclusion: Option<&Proposition>,
                                  header: &OnlineProofRule,
                                  is_root: bool|
     -> Result<(), EvidenceError> {
        elaboration.steps += 1;
        if elaboration.steps > MAX_ELABORATION_NODES {
            return Err(map_denotation_error(
                BoundedDenotationError::DepthLimitExceeded,
            ));
        }
        let Some(conclusion) = conclusion else {
            return Ok(());
        };
        let already_validated = (is_root && conclusion == goal)
            || match header {
                OnlineProofRule::Assumption { index } => {
                    let cited = if *index < ambient_assumptions.len() {
                        ambient_assumptions.get(*index)
                    } else {
                        elaboration
                            .local_roster
                            .get(*index - ambient_assumptions.len())
                    };
                    cited == Some(conclusion)
                }
                OnlineProofRule::SemanticAxiom { index } => {
                    semantic_axioms.get(*index) == Some(conclusion)
                }
                OnlineProofRule::ValueEqualityTransport { .. }
                | OnlineProofRule::PredicateDenotation
                | OnlineProofRule::Primitive(_)
                | OnlineProofRule::ConjunctionIntroduction { .. }
                | OnlineProofRule::ConjunctionElimination { .. }
                | OnlineProofRule::DisjunctionIntroduction { .. }
                | OnlineProofRule::DisjunctionElimination { .. }
                | OnlineProofRule::ImplicationIntroduction
                | OnlineProofRule::ImplicationElimination
                | OnlineProofRule::EqualityTransitivity { .. }
                | OnlineProofRule::EqualitySymmetry
                | OnlineProofRule::IntegerOrderWeakening
                | OnlineProofRule::IntegerOrderDiscreteness
                | OnlineProofRule::IntegerMathOrderTranslation { .. }
                | OnlineProofRule::IntegerOrderAntisymmetry
                | OnlineProofRule::IntegerSubtractOrder
                | OnlineProofRule::IntegerAddOrder
                | OnlineProofRule::IntegerSubtractAntitone
                | OnlineProofRule::IntegerLessOrEqualTransitivity { .. }
                | OnlineProofRule::IntegerStrictOrderTransitivity { .. }
                | OnlineProofRule::IntegerOrderSubstitution { .. }
                | OnlineProofRule::IntegerAffineBound { .. }
                | OnlineProofRule::IntegerExactAddDefinitionBound { .. }
                | OnlineProofRule::IntegerExactSubtractDefinitionBound { .. }
                | OnlineProofRule::IntegerCastBound { .. }
                | OnlineProofRule::IntegerCorrelatedForbiddenRoots { .. }
                | OnlineProofRule::IntegerPowerOfTwoOrder
                | OnlineProofRule::IeeeFloatOrderChain { .. }
                | OnlineProofRule::FloatMeaningNormalization { .. }
                | OnlineProofRule::FloatIntegerConversion { .. }
                | OnlineProofRule::IntegerFloatExact
                | OnlineProofRule::StructuralCaseExhaustion
                | OnlineProofRule::IntegerMultiplyOrder
                | OnlineProofRule::IntegerMathRemainderZero { .. } => false,
            };
        if !already_validated {
            context.validate(conclusion).map_err(|error| {
                EvidenceError::ProofEvidence(ProofError::MalformedProposition(error))
            })?;
        }
        Ok(())
    };

    let mut scratch = StreamScratch::default();
    let mut stack: Vec<OnlineFrame> = Vec::new();
    let (mut current_conclusion, mut current_header) = stream
        .next_root(goal)
        .map_err(EvidenceError::ProofEvidence)?;
    let mut current_is_root = true;

    'drive: loop {
        validate_streamed_node(
            elaboration,
            current_conclusion.as_ref(),
            &current_header,
            current_is_root,
        )?;
        let is_root_now = current_is_root;
        current_is_root = false;

        let (mut finished_conclusion, mut finished_term) = match current_header {
            OnlineProofRule::ImplicationIntroduction => {
                let Some(known_conclusion) = current_conclusion else {
                    return Err(EvidenceError::ProofEvidence(
                        ProofError::RuleConclusionMismatch("implication introduction"),
                    ));
                };
                let Proposition::Implication {
                    premise,
                    conclusion: body_expected,
                } = &known_conclusion
                else {
                    return Err(EvidenceError::ProofEvidence(
                        ProofError::RuleConclusionMismatch("implication introduction"),
                    ));
                };
                let domain = elaboration
                    .denotation
                    .denote(premise)
                    .map_err(map_denotation_error)?;
                let scope = elaboration.push_hypothesis(premise);
                stream.push_local_scope(Some(premise.as_ref().clone()));
                let body_expected_cloned = body_expected.as_ref().clone();
                let (child_conclusion, child_header) = stream
                    .next_child(
                        &OnlineProofRule::ImplicationIntroduction,
                        Some(&known_conclusion),
                        &[],
                        0,
                    )
                    .map_err(EvidenceError::ProofEvidence)?;
                stack.push(OnlineFrame::Imp {
                    conclusion: known_conclusion,
                    body_expected: body_expected_cloned,
                    domain,
                    scope,
                });
                current_conclusion = child_conclusion;
                current_header = child_header;
                continue 'drive;
            }
            OnlineProofRule::DisjunctionElimination { branch_count } => {
                let Some(known_conclusion) = current_conclusion else {
                    return Err(EvidenceError::ProofEvidence(
                        ProofError::RuleConclusionMismatch("disjunction elimination"),
                    ));
                };
                let parent_rule = OnlineProofRule::DisjunctionElimination { branch_count };
                let (disj_conclusion, disj_header) = stream
                    .next_child(&parent_rule, Some(&known_conclusion), &[], 0)
                    .map_err(EvidenceError::ProofEvidence)?;
                stack.push(OnlineFrame::DisjAwait {
                    parent_rule,
                    conclusion: known_conclusion,
                    branch_count,
                    is_root: is_root_now,
                });
                current_conclusion = disj_conclusion;
                current_header = disj_header;
                continue 'drive;
            }
            other_header @ (OnlineProofRule::ValueEqualityTransport { .. }
            | OnlineProofRule::PredicateDenotation
            | OnlineProofRule::Primitive(_)
            | OnlineProofRule::SemanticAxiom { .. }
            | OnlineProofRule::Assumption { .. }
            | OnlineProofRule::ConjunctionIntroduction { .. }
            | OnlineProofRule::ConjunctionElimination { .. }
            | OnlineProofRule::DisjunctionIntroduction { .. }
            | OnlineProofRule::ImplicationElimination
            | OnlineProofRule::EqualityTransitivity { .. }
            | OnlineProofRule::EqualitySymmetry
            | OnlineProofRule::IntegerOrderWeakening
            | OnlineProofRule::IntegerOrderDiscreteness
            | OnlineProofRule::IntegerMathOrderTranslation { .. }
            | OnlineProofRule::IntegerOrderAntisymmetry
            | OnlineProofRule::IntegerSubtractOrder
            | OnlineProofRule::IntegerAddOrder
            | OnlineProofRule::IntegerSubtractAntitone
            | OnlineProofRule::IntegerLessOrEqualTransitivity { .. }
            | OnlineProofRule::IntegerStrictOrderTransitivity { .. }
            | OnlineProofRule::IntegerOrderSubstitution { .. }
            | OnlineProofRule::IntegerAffineBound { .. }
            | OnlineProofRule::IntegerExactAddDefinitionBound { .. }
            | OnlineProofRule::IntegerExactSubtractDefinitionBound { .. }
            | OnlineProofRule::IntegerCastBound { .. }
            | OnlineProofRule::IntegerCorrelatedForbiddenRoots { .. }
            | OnlineProofRule::IntegerPowerOfTwoOrder
            | OnlineProofRule::IeeeFloatOrderChain { .. }
            | OnlineProofRule::FloatMeaningNormalization { .. }
            | OnlineProofRule::FloatIntegerConversion { .. }
            | OnlineProofRule::IntegerFloatExact
            | OnlineProofRule::StructuralCaseExhaustion
            | OnlineProofRule::IntegerMultiplyOrder
            | OnlineProofRule::IntegerMathRemainderZero { .. }) => {
                let total_children = other_header
                    .child_count()
                    .map_err(EvidenceError::ProofEvidence)?;
                if total_children == 0 {
                    let Some(known_conclusion) = current_conclusion else {
                        return Err(EvidenceError::ProofEvidence(
                            ProofError::RuleConclusionMismatch("leaf node"),
                        ));
                    };
                    check_and_elaborate_shallow_node(
                        elaboration,
                        context,
                        ambient_assumptions,
                        semantic_axioms,
                        acceptance,
                        budget,
                        known_conclusion,
                        other_header,
                        &mut scratch,
                        Vec::new(),
                        false,
                    )?
                } else {
                    if let Some(known) = current_conclusion.as_ref() {
                        if let OnlineProofRule::ConjunctionIntroduction { count } = &other_header {
                            let Proposition::Conjunction(conjuncts) = known else {
                                return Err(EvidenceError::ProofEvidence(
                                    ProofError::RuleConclusionMismatch("conjunction introduction"),
                                ));
                            };
                            if conjuncts.len() != *count {
                                return Err(EvidenceError::ProofEvidence(
                                    ProofError::ConjunctionArityMismatch,
                                ));
                            }
                        }
                        if let OnlineProofRule::DisjunctionIntroduction { index } = &other_header {
                            let Proposition::Disjunction(disjuncts) = known else {
                                return Err(EvidenceError::ProofEvidence(
                                    ProofError::RuleConclusionMismatch("disjunction introduction"),
                                ));
                            };
                            if *index >= disjuncts.len() {
                                return Err(EvidenceError::ProofEvidence(
                                    ProofError::UnknownDisjunct(*index),
                                ));
                            }
                        }
                    }
                    let (first_child_conclusion, first_child_header) = stream
                        .next_child(&other_header, current_conclusion.as_ref(), &[], 0)
                        .map_err(EvidenceError::ProofEvidence)?;
                    stack.push(OnlineFrame::Regular {
                        conclusion: current_conclusion,
                        header: other_header,
                        total_children,
                        children: scratch.free.pop().unwrap_or_default(),
                    });
                    current_conclusion = first_child_conclusion;
                    current_header = first_child_header;
                    continue 'drive;
                }
            }
        };

        loop {
            let Some(frame) = stack.pop() else {
                stream.finish().map_err(EvidenceError::ProofEvidence)?;
                if &finished_conclusion != goal {
                    return Err(EvidenceError::ProofEvidence(
                        ProofError::ProofEvidenceConclusionMismatch(
                            crate::StatementMismatch::between(goal, &finished_conclusion),
                        ),
                    ));
                }
                return Ok(finished_term);
            };
            match frame {
                OnlineFrame::Regular {
                    conclusion,
                    header,
                    total_children,
                    mut children,
                } => {
                    children.push((finished_conclusion, finished_term));
                    if children.len() < total_children {
                        let position = children.len();
                        let (next_conclusion, next_header) = with_references(
                            children
                                .iter()
                                .take(if Stream::NEEDS_CHILD_CONCLUSIONS {
                                    children.len()
                                } else {
                                    0
                                })
                                .map(|(child, _)| child),
                            |references| {
                                stream.next_child(
                                    &header,
                                    conclusion.as_ref(),
                                    references,
                                    position,
                                )
                            },
                        )
                        .map_err(EvidenceError::ProofEvidence)?;
                        stack.push(OnlineFrame::Regular {
                            conclusion,
                            header,
                            total_children,
                            children,
                        });
                        current_conclusion = next_conclusion;
                        current_header = next_header;
                        continue 'drive;
                    }
                    let was_deferred = conclusion.is_none();
                    let resolved_conclusion = with_references(
                        children
                            .iter()
                            .take(if Stream::NEEDS_CHILD_CONCLUSIONS {
                                children.len()
                            } else {
                                0
                            })
                            .map(|(child, _)| child),
                        |references| stream.finish_regular_node(&header, conclusion, references),
                    )
                    .map_err(EvidenceError::ProofEvidence)?;
                    if was_deferred {
                        context.validate(&resolved_conclusion).map_err(|error| {
                            EvidenceError::ProofEvidence(ProofError::MalformedProposition(error))
                        })?;
                    }
                    let in_checking_position = stack.iter().all(|ancestor| match ancestor {
                        OnlineFrame::Imp { .. } => true,
                        OnlineFrame::Regular {
                            header: ancestor_header,
                            ..
                        } => matches!(
                            ancestor_header,
                            OnlineProofRule::ConjunctionIntroduction { .. }
                                | OnlineProofRule::DisjunctionIntroduction { .. }
                        ),
                        OnlineFrame::DisjAwait { .. }
                        | OnlineFrame::DisjCaseZero { .. }
                        | OnlineFrame::DisjCaseOne { .. } => false,
                    });
                    let skip_ascribe = in_checking_position
                        && matches!(header, OnlineProofRule::DisjunctionIntroduction { .. });
                    let (done_conclusion, done_term) = check_and_elaborate_shallow_node(
                        elaboration,
                        context,
                        ambient_assumptions,
                        semantic_axioms,
                        acceptance,
                        budget,
                        resolved_conclusion,
                        header,
                        &mut scratch,
                        children,
                        skip_ascribe,
                    )?;
                    finished_conclusion = done_conclusion;
                    finished_term = done_term;
                }
                OnlineFrame::Imp {
                    conclusion,
                    body_expected,
                    domain,
                    scope,
                } => {
                    scope.close_hypothesis(elaboration);
                    stream.pop_local_scope();
                    if finished_conclusion != body_expected {
                        return Err(EvidenceError::ProofEvidence(
                            ProofError::ImplicationConclusionMismatch,
                        ));
                    }
                    acceptance
                        .rules
                        .insert(AcceptedProofRule::ImplicationIntroduction);
                    finished_conclusion = conclusion;
                    finished_term = elaboration.denotation.lam(domain, finished_term);
                }
                OnlineFrame::DisjAwait {
                    parent_rule,
                    conclusion,
                    branch_count,
                    is_root,
                } => {
                    let Proposition::Disjunction(disjuncts) = &finished_conclusion else {
                        return Err(EvidenceError::ProofEvidence(
                            ProofError::RulePremiseMismatch("disjunction elimination"),
                        ));
                    };
                    if branch_count != disjuncts.len() || disjuncts.len() < 2 {
                        return Err(EvidenceError::ProofEvidence(
                            ProofError::DisjunctionArityMismatch,
                        ));
                    }
                    let goal_term = if is_root && elaboration.scope_id == 0 {
                        elaboration.expected
                    } else {
                        elaboration
                            .denotation
                            .denote(&conclusion)
                            .map_err(map_denotation_error)?
                    };
                    let disjuncts_vec = disjuncts.clone();
                    let shared = Arc::new(DisjContext {
                        parent_rule,
                        parent_conclusion: conclusion,
                        disjunction_conclusion: finished_conclusion,
                        disjuncts: disjuncts_vec,
                        goal_term,
                    });
                    let first_type = elaboration
                        .denotation
                        .denote(&shared.disjuncts[0])
                        .map_err(map_denotation_error)?;
                    let scope = elaboration.push_hypothesis(&shared.disjuncts[0]);
                    stream.push_local_scope(Some(shared.disjuncts[0].clone()));
                    let prior = [&shared.disjunction_conclusion];
                    let (branch_conclusion, branch_header) = stream
                        .next_child(
                            &shared.parent_rule,
                            Some(&shared.parent_conclusion),
                            &prior,
                            1,
                        )
                        .map_err(EvidenceError::ProofEvidence)?;
                    stack.push(OnlineFrame::DisjCaseZero {
                        shared,
                        offset: 0,
                        scrutinee: finished_term,
                        first_type,
                        scope,
                    });
                    current_conclusion = branch_conclusion;
                    current_header = branch_header;
                    continue 'drive;
                }
                OnlineFrame::DisjCaseZero {
                    shared,
                    offset,
                    scrutinee,
                    first_type,
                    scope,
                } => {
                    scope.close_hypothesis(elaboration);
                    stream.pop_local_scope();
                    if finished_conclusion != shared.parent_conclusion {
                        return Err(EvidenceError::ProofEvidence(
                            ProofError::DisjunctionBranchConclusionMismatch,
                        ));
                    }
                    let zero_branch = elaboration.denotation.lam(first_type, finished_term);
                    let remaining_slice = &shared.disjuncts[offset + 1..];
                    let rest_type = if remaining_slice.len() == 1 {
                        elaboration
                            .denotation
                            .denote(&remaining_slice[0])
                            .map_err(map_denotation_error)?
                    } else {
                        elaboration
                            .denotation
                            .disjunction(remaining_slice)
                            .map_err(map_denotation_error)?
                    };
                    let next_branch_position = offset + 2;
                    let prior = [&shared.disjunction_conclusion];
                    if remaining_slice.len() == 1 {
                        let scope_one = elaboration.push_hypothesis(&remaining_slice[0]);
                        stream.push_local_scope(Some(remaining_slice[0].clone()));
                        let (branch_conclusion, branch_header) = stream
                            .next_child(
                                &shared.parent_rule,
                                Some(&shared.parent_conclusion),
                                &prior,
                                next_branch_position,
                            )
                            .map_err(EvidenceError::ProofEvidence)?;
                        stack.push(OnlineFrame::DisjCaseOne {
                            shared,
                            offset,
                            scrutinee,
                            first_type,
                            rest_type,
                            zero_branch,
                            scope: scope_one,
                            nested: false,
                        });
                        current_conclusion = branch_conclusion;
                        current_header = branch_header;
                        continue 'drive;
                    } else {
                        let outer_scope = Scope::current(elaboration);
                        elaboration.depth += 1;
                        elaboration.scope_id = elaboration.next_scope;
                        elaboration.next_scope += 1;
                        let nested_scrutinee = elaboration.denotation.var(0);
                        let nested_first = elaboration
                            .denotation
                            .denote(&remaining_slice[0])
                            .map_err(map_denotation_error)?;
                        let inner_scope = elaboration.push_hypothesis(&remaining_slice[0]);
                        stream.push_local_scope(Some(remaining_slice[0].clone()));
                        let (branch_conclusion, branch_header) = stream
                            .next_child(
                                &shared.parent_rule,
                                Some(&shared.parent_conclusion),
                                &prior,
                                next_branch_position,
                            )
                            .map_err(EvidenceError::ProofEvidence)?;
                        stack.push(OnlineFrame::DisjCaseOne {
                            shared: Arc::clone(&shared),
                            offset,
                            scrutinee,
                            first_type,
                            rest_type,
                            zero_branch,
                            scope: outer_scope,
                            nested: true,
                        });
                        stack.push(OnlineFrame::DisjCaseZero {
                            shared,
                            offset: offset + 1,
                            scrutinee: nested_scrutinee,
                            first_type: nested_first,
                            scope: inner_scope,
                        });
                        current_conclusion = branch_conclusion;
                        current_header = branch_header;
                        continue 'drive;
                    }
                }
                OnlineFrame::DisjCaseOne {
                    shared,
                    offset,
                    scrutinee,
                    first_type,
                    rest_type,
                    zero_branch,
                    scope,
                    nested,
                } => {
                    if nested {
                        scope.close_intermediate(elaboration);
                    } else {
                        scope.close_hypothesis(elaboration);
                        stream.pop_local_scope();
                        if finished_conclusion != shared.parent_conclusion {
                            return Err(EvidenceError::ProofEvidence(
                                ProofError::DisjunctionBranchConclusionMismatch,
                            ));
                        }
                    }
                    let one_branch = elaboration.denotation.lam(rest_type, finished_term);
                    let tag = elaboration.proof_term(Term::Fst { pair: scrutinee });
                    let payload = elaboration.proof_term(Term::Snd { pair: scrutinee });
                    let combined = elaboration.denotation.tagged_sum_elim_with(
                        first_type,
                        rest_type,
                        tag,
                        payload,
                        zero_branch,
                        one_branch,
                        shared.goal_term,
                    );
                    if offset == 0 {
                        acceptance
                            .rules
                            .insert(AcceptedProofRule::DisjunctionElimination);
                        finished_conclusion = shared.parent_conclusion.clone();
                    }
                    finished_term = combined;
                }
            }
        }
    }
}
