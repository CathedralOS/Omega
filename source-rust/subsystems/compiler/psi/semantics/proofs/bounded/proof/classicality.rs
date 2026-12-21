// Constructive vs. classical foundation classification for each `AcceptedProofRule` so auditors can verify derivations stay in the constructive core.

use crate::proof::AcceptedProofRule;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofRuleFoundation {
    Constructive, // Pure intuitionistic/structural rules with no decision procedure.
    ConstructiveDecidable, // Decidable arithmetic/denotation procedures over bounded inputs.
    TrustedAdmission, // External `SemanticAxiom` citations admitted by the caller.
    Classical,    // Non-constructive principles; no admitted rule currently sits here.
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
            | Self::IntegerPowerOfTwoOrder
            | Self::IntegerMathRemainderZero => ProofRuleFoundation::ConstructiveDecidable,
        }
    }

    #[cfg(test)]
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
