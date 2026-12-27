// Kernel-checked proof terms and their admission boundary. A proof is a DAG of
// `ProofNode`s (`conclusion` + `ProofRule`) shared via `Arc<ProofNode>` so
// repeated subderivations and diamond graphs do not copy subtrees. Each
// external proof arrives wrapped in an `EvidenceRoute` — either derived
// directly by a `PrimitiveJudgment`, backed by a `ProofEvidenceEnvelope`
// stamped with `ProofSystemMarker` (currently version 11), admitted across a
// boundary via `AdmissionEvidence`, or discharged by `SourceChecked`.
//
// `node_ops` implements `Drop` and `PartialEq` iteratively for `ProofNode` and
// `ProofRule` because generated proof chains routinely reach tens of thousands
// of nodes and would blow the host stack under derived recursion.

// Scope boundary: this module owns only the proof-term data structures,
// witness payloads, and stack-safe drop/equality mechanics. Proof synthesis and
// kernel verification live in the checker crates.

pub(crate) mod admission {
    use super::{EvidenceIdentity, PrimitiveJudgment, ProofNode};
    use semantic_vocabulary::{AdmissionSiteId, ProfileDecisionId};

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct ProofSystemMarker;

    impl ProofSystemMarker {
        pub const CURRENT: Self = Self;

        pub const fn new(raw: u16) -> Option<Self> {
            if raw == Self::CURRENT.get() {
                Some(Self::CURRENT)
            } else {
                None
            }
        }

        pub const fn get(self) -> u16 {
            12 // @Volatile: must match the proof-system version expected by the wire codec and checker.
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum AdmissionKind {
        ForeignBoundaryGuarantee,
        ProviderFact,
        CheckedAssemblyClaim,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ProofEvidenceEnvelope<Proof = ProofNode> {
        pub identity: EvidenceIdentity,
        pub proof_system_marker: ProofSystemMarker,
        pub proof: Proof,
    }

    impl<Proof> ProofEvidenceEnvelope<Proof> {
        /// Verification reads the proof; the stored envelope keeps owning it.
        pub const fn as_ref(&self) -> ProofEvidenceEnvelope<&Proof> {
            ProofEvidenceEnvelope {
                identity: self.identity,
                proof_system_marker: self.proof_system_marker,
                proof: &self.proof,
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct AdmissionEvidence {
        pub site: AdmissionSiteId,
        pub kind: AdmissionKind,
        pub authority_identity: EvidenceIdentity,
        pub evidence_identity: EvidenceIdentity,
        pub profile_decision: ProfileDecisionId,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum EvidenceRoute<Proof = ProofNode> {
        KernelDerived(PrimitiveJudgment),
        ProofEvidenceDerived(ProofEvidenceEnvelope<Proof>),
        Admitted(AdmissionEvidence),
        SourceChecked,
    }

    impl<Proof> EvidenceRoute<Proof> {
        pub const fn as_ref(&self) -> EvidenceRoute<&Proof> {
            match self {
                Self::KernelDerived(judgment) => EvidenceRoute::KernelDerived(*judgment),
                Self::ProofEvidenceDerived(proof_evidence) => {
                    EvidenceRoute::ProofEvidenceDerived(proof_evidence.as_ref())
                }
                Self::Admitted(evidence) => EvidenceRoute::Admitted(*evidence),
                Self::SourceChecked => EvidenceRoute::SourceChecked,
            }
        }
    }
}
pub(crate) mod nodes {
    use super::{
        IntegerAffineWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
        Proposition,
    };
    use semantic_vocabulary::IntegerMathTerm;
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum PrimitiveJudgment {
        Truth,
        ReflexiveEquality,
        ClosedIntegerRelation,
        IntegerCarrierBound,
        ClosedIeeeFloatRelation,
        ClosedFloatIntegerRelation,
    }

    #[derive(Debug, Clone)]
    pub struct ProofNode {
        pub conclusion: Proposition,
        pub rule: ProofRule,
    }

    #[derive(Debug, Clone)]
    pub enum ProofRule {
        /// Exact integer representability, including complete-carrier
        /// embedding. Provisional until derived in the mathematical core.
        // @Incomplete: provisional rule until derived directly in the mathematical core.
        IntegerFloatExact,
        /// The alternatives exhaust the cases of one sum or the two values
        /// of one Boolean. The kernel derives the disjunction by case analysis.
        StructuralCaseExhaustion,
        /// A checked exactness premise entails the converter's entry
        /// conditions. Alternatively, finite nonzero IEEE equality
        /// transports a separately checked computed goal.
        FloatIntegerConversion {
            premise: std::sync::Arc<ProofNode>,
            computed: Option<std::sync::Arc<ProofNode>>,
        },
        ValueEqualityTransport {
            premise: std::sync::Arc<ProofNode>,
            equalities: Vec<std::sync::Arc<ProofNode>>,
        },
        PredicateDenotation {
            premise: std::sync::Arc<ProofNode>,
        },
        Primitive(PrimitiveJudgment),
        SemanticAxiom {
            index: usize,
        },
        Assumption {
            index: usize,
        },
        ConjunctionIntroduction(Vec<std::sync::Arc<ProofNode>>),
        ConjunctionElimination {
            /// Each projection is a separate logical use of this proof.
            conjunction: std::sync::Arc<ProofNode>,
            conjunct: usize,
        },
        DisjunctionIntroduction {
            disjunct: std::sync::Arc<ProofNode>,
            index: usize,
        },
        DisjunctionElimination {
            disjunction: std::sync::Arc<ProofNode>,
            branches: Vec<std::sync::Arc<ProofNode>>,
        },
        ImplicationIntroduction {
            body: std::sync::Arc<ProofNode>,
        },
        ImplicationElimination {
            implication: std::sync::Arc<ProofNode>,
            premise: std::sync::Arc<ProofNode>,
        },
        EqualityTransitivity {
            left_equals_middle: std::sync::Arc<ProofNode>,
            middle_equals_right: std::sync::Arc<ProofNode>,
        },
        EqualitySymmetry {
            equality: std::sync::Arc<ProofNode>,
        },
        IntegerOrderWeakening {
            relation: std::sync::Arc<ProofNode>,
        },
        IntegerOrderDiscreteness {
            relation: std::sync::Arc<ProofNode>,
        },
        IntegerMathOrderTranslation {
            relation: std::sync::Arc<ProofNode>,
            addend: std::sync::Arc<IntegerMathTerm>,
        },
        IntegerMultiplyOrder {
            nonnegative: std::sync::Arc<ProofNode>,
            relation: std::sync::Arc<ProofNode>,
        },
        IntegerOrderAntisymmetry {
            forward: std::sync::Arc<ProofNode>,
            backward: std::sync::Arc<ProofNode>,
        },
        IntegerSubtractOrder {
            difference: std::sync::Arc<ProofNode>,
            positive: std::sync::Arc<ProofNode>,
        },
        IntegerAddOrder {
            sum: std::sync::Arc<ProofNode>,
            positive: std::sync::Arc<ProofNode>,
        },
        IntegerSubtractAntitone {
            smaller: std::sync::Arc<ProofNode>,
            larger: std::sync::Arc<ProofNode>,
            order: std::sync::Arc<ProofNode>,
        },
        IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: std::sync::Arc<ProofNode>,
            middle_less_or_equal_right: std::sync::Arc<ProofNode>,
        },
        IntegerStrictOrderTransitivity {
            left_to_middle: std::sync::Arc<ProofNode>,
            middle_to_right: std::sync::Arc<ProofNode>,
        },
        IntegerOrderSubstitution {
            relation: std::sync::Arc<ProofNode>,
            equality: std::sync::Arc<ProofNode>,
            endpoint: usize,
        },
        IntegerAffineBound {
            root_bound: std::sync::Arc<ProofNode>,
            witness: std::sync::Arc<IntegerAffineWitness>,
        },
        IntegerExactAddDefinitionBound {
            left_bound: std::sync::Arc<ProofNode>,
            right_bound: std::sync::Arc<ProofNode>,
            definition_axiom: usize,
        },
        IntegerExactSubtractDefinitionBound {
            left_bound: std::sync::Arc<ProofNode>,
            right_bound: std::sync::Arc<ProofNode>,
            definition_axiom: usize,
        },
        IntegerCastBound {
            root_bound: std::sync::Arc<ProofNode>,
            witness: std::sync::Arc<IntegerCastChainWitness>,
        },
        IntegerCorrelatedForbiddenRoots {
            witness: std::sync::Arc<IntegerCorrelatedForbiddenRootWitness>,
        },
        /// `c <= k |- 2^c <= 2^k` for a nonnegative literal `c`: a
        /// parameter width's range endpoints are powers of two of the
        /// width, and its declared lower bound orders them.
        IntegerPowerOfTwoOrder {
            order: std::sync::Arc<ProofNode>,
        },
        /// Compose nonempty positive IEEE order premises. Ordered truth
        /// excludes NaN; unordered complements are not order premises.
        IeeeFloatOrderChain(Vec<std::sync::Arc<ProofNode>>),
        /// Normalize meaning equations from independently checked cited
        /// equations, closed catalog evaluation and exact widening reversal.
        FloatMeaningNormalization(Vec<std::sync::Arc<ProofNode>>),
        /// Mathematical-integer polynomial remainder divisibility (`dividend % d == 0`)
        /// derived from equality substitution and factor divisibility premises.
        IntegerMathRemainderZero(Vec<std::sync::Arc<ProofNode>>),
    }
}
pub(crate) mod witnesses {
    use semantic_vocabulary::{Proposition, ScalarTerm};

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct IntegerAffineWitness {
        pub root: ScalarTerm,
        pub target: ScalarTerm,
        pub definition_axioms: Vec<usize>,
        pub literal_axioms: Vec<Option<usize>>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct IntegerCastChainWitness {
        pub root: ScalarTerm,
        pub target: ScalarTerm,
        pub definition_axioms: Vec<usize>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct CorrelatedAffineStepWitness {
        pub definition_axiom: usize,
        pub literal_axiom: Option<usize>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct CorrelatedAffineBranchWitness {
        pub root: ScalarTerm,
        pub target: ScalarTerm,
        pub steps: Vec<CorrelatedAffineStepWitness>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct IntegerCorrelatedForbiddenRootWitness {
        pub dividend: CorrelatedAffineBranchWitness,
        pub divisor: CorrelatedAffineBranchWitness,
        pub definition_axiom_count: usize,
        pub lower_bound_axiom: usize,
        pub upper_bound_axiom: usize,
        pub conclusion: Proposition,
    }
}
mod node_ops;

pub use admission::{
    AdmissionEvidence, AdmissionKind, EvidenceRoute, ProofEvidenceEnvelope, ProofSystemMarker,
};
pub use nodes::{PrimitiveJudgment, ProofNode, ProofRule};
use semantic_vocabulary::{EvidenceIdentity, Proposition};
pub use witnesses::{
    CorrelatedAffineBranchWitness, CorrelatedAffineStepWitness, IntegerAffineWitness,
    IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
};

pub(crate) fn purge_thread_local_scratch() {
    node_ops::purge_thread_local_scratch();
}
