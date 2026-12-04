use super::{AcceptedProofRule, ProofRuleFoundation};

const ALL: [AcceptedProofRule; 39] = [
    AcceptedProofRule::IeeeFloatOrderChain,
    AcceptedProofRule::FloatMeaningNormalization,
    AcceptedProofRule::FloatIntegerConversion,
    AcceptedProofRule::IntegerFloatExact,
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
    AcceptedProofRule::IntegerMathOrderTranslation,
    AcceptedProofRule::IntegerMultiplyOrder,
    AcceptedProofRule::IntegerOrderAntisymmetry,
    AcceptedProofRule::IntegerSubtractOrder,
    AcceptedProofRule::IntegerAddOrder,
    AcceptedProofRule::IntegerSubtractAntitone,
    AcceptedProofRule::IntegerLessOrEqualTransitivity,
    AcceptedProofRule::IntegerStrictOrderTransitivity,
    AcceptedProofRule::IntegerOrderSubstitution,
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
    AcceptedProofRule::StructuralCaseExhaustion,
];

#[test]
fn no_accepted_rule_stands_on_a_classical_foundation() {
    for rule in ALL {
        assert_ne!(
            rule.foundation(),
            ProofRuleFoundation::Classical,
            "{rule:?} must not silently rest on classical reasoning"
        );
    }
}

#[test]
fn only_semantic_axiom_is_a_trusted_admission() {
    for rule in ALL {
        assert_eq!(
            rule.foundation() == ProofRuleFoundation::TrustedAdmission,
            matches!(rule, AcceptedProofRule::SemanticAxiom),
            "{rule:?} foundation drifted across the admission boundary"
        );
    }
}

#[test]
fn exactly_the_bound_rules_and_axiom_citation_carry_axiom_rosters() {
    for rule in ALL {
        assert_eq!(
            rule.cites_semantic_axioms(),
            matches!(
                rule,
                AcceptedProofRule::SemanticAxiom
                    | AcceptedProofRule::IntegerAffineBound
                    | AcceptedProofRule::IntegerRemainderWithinDividend
                    | AcceptedProofRule::IntegerQuotientAtMostDividend
                    | AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix
                    | AcceptedProofRule::IntegerMultipleRemainder
                    | AcceptedProofRule::IntegerExactAddDefinitionBound
                    | AcceptedProofRule::IntegerExactSubtractDefinitionBound
                    | AcceptedProofRule::IntegerCastBound
                    | AcceptedProofRule::IntegerCorrelatedForbiddenRoots
            ),
            "{rule:?} axiom-citation record changed"
        );
    }
}

#[test]
fn only_rules_admitted_as_provisional_are_marked_so() {
    for rule in ALL {
        assert_eq!(
            rule.is_provisional(),
            matches!(
                rule,
                AcceptedProofRule::IntegerMultiplyOrder
                    | AcceptedProofRule::IntegerRemainderWithinDividend
                    | AcceptedProofRule::IntegerQuotientAtMostDividend
                    | AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix
                    | AcceptedProofRule::IntegerMultipleRemainder
                    | AcceptedProofRule::IntegerPowerOfTwoOrder
                    | AcceptedProofRule::IeeeFloatOrderChain
                    | AcceptedProofRule::FloatMeaningNormalization
                    | AcceptedProofRule::FloatIntegerConversion
                    | AcceptedProofRule::IntegerFloatExact
            ),
            "{rule:?} provisional marking changed"
        );
    }
}
