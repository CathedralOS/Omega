/*
    Constructive and classical foundation classification for admitted proof
    rules.

    We assign each `AcceptedProofRule` its `ProofRuleFoundation` so consumers
    can audit whether a certificate remains within the constructive core.
*/

use crate::proof::AcceptedProofRule;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofRuleFoundation {
    Constructive,
    ConstructiveDecidable,
    TrustedAdmission,
    Classical,
}

impl AcceptedProofRule {
    pub const fn foundation(self) -> ProofRuleFoundation {
        match self {
            Self::Primitive => ProofRuleFoundation::ConstructiveDecidable,
            Self::SemanticAxiom => ProofRuleFoundation::TrustedAdmission,
            Self::Assumption
            | Self::ConjunctionIntroduction
            | Self::ConjunctionElimination
            | Self::DisjunctionIntroduction
            | Self::DisjunctionElimination
            | Self::ImplicationIntroduction
            | Self::ImplicationElimination
            | Self::EqualityTransitivity
            | Self::EqualitySymmetry
            | Self::ValueEqualityTransport
            | Self::IntegerOrderWeakening
            | Self::IntegerMathOrderTranslation
            | Self::IntegerMultiplyOrder
            | Self::IntegerOrderAntisymmetry
            | Self::IntegerLessOrEqualTransitivity
            | Self::IntegerStrictOrderTransitivity
            | Self::IntegerOrderSubstitution
            | Self::StructuralCaseExhaustion => ProofRuleFoundation::Constructive,
            Self::PredicateDenotation
            | Self::IeeeFloatOrderChain
            | Self::FloatMeaningNormalization
            | Self::FloatIntegerConversion
            | Self::IntegerFloatExact
            | Self::IntegerOrderDiscreteness
            | Self::IntegerSubtractOrder
            | Self::IntegerAddOrder
            | Self::IntegerSubtractAntitone
            | Self::IntegerAffineBound
            | Self::IntegerRemainderWithinDividend
            | Self::IntegerQuotientAtMostDividend
            | Self::IntegerBitwiseLiteralWithinPrefix
            | Self::IntegerMultipleRemainder
            | Self::IntegerExactAddDefinitionBound
            | Self::IntegerExactSubtractDefinitionBound
            | Self::IntegerCastBound
            | Self::IntegerCorrelatedForbiddenRoots
            | Self::IntegerPowerOfTwoOrder => ProofRuleFoundation::ConstructiveDecidable,
        }
    }

    /// Whether the kernel trusts this rule's arithmetic statement without
    /// the mathematical core deriving it (`wiki/spec/proofs/foundation.md`,
    /// "Admitting an arithmetic rule"). A provisional row was tested against
    /// computed arithmetic and is to be replaced by a checked proof; none may
    /// remain when the kernel is claimed verified. Only rows admitted under
    /// that decision are marked: `false` on an older row does not say the
    /// core derives it.
    pub const fn is_provisional(self) -> bool {
        matches!(
            self,
            Self::IntegerMultiplyOrder
                | Self::IntegerRemainderWithinDividend
                | Self::IntegerQuotientAtMostDividend
                | Self::IntegerBitwiseLiteralWithinPrefix
                | Self::IntegerMultipleRemainder
                | Self::IntegerPowerOfTwoOrder
                | Self::IeeeFloatOrderChain
                | Self::FloatMeaningNormalization
                | Self::FloatIntegerConversion
                | Self::IntegerFloatExact
        )
    }

    pub const fn cites_semantic_axioms(self) -> bool {
        matches!(
            self,
            Self::SemanticAxiom
                | Self::IntegerAffineBound
                | Self::IntegerRemainderWithinDividend
                | Self::IntegerQuotientAtMostDividend
                | Self::IntegerBitwiseLiteralWithinPrefix
                | Self::IntegerMultipleRemainder
                | Self::IntegerExactAddDefinitionBound
                | Self::IntegerExactSubtractDefinitionBound
                | Self::IntegerCastBound
                | Self::IntegerCorrelatedForbiddenRoots
        )
    }
}

#[cfg(test)]
#[path = "tests/classicality.rs"]
mod tests;
