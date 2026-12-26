// Tests `IntegerCastChainWitness` when the chain root is an admitted scalar expression rather than a bare `ScalarTerm::Value`.

use super::{
    IntegerCastChainWitness, IntegerCastChainWitnessError, check_integer_cast_chain_witness,
};
use crate::proof::assumption_proof;
use crate::{MathematicalCoreDecision, ProofNode, ProofRule, accept_proof_evidence};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, PropositionError,
    ScalarTerm, ScalarType, ValueId,
};

macro_rules! check {
    ($context:expr => $axioms:expr => $witness:expr) => {
        check_integer_cast_chain_witness($context, $axioms, $witness)
    };
}

fn unsigned_type(bits: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, bits).unwrap()
}

fn value(identity: u64, integer_type: IntegerType) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(identity).unwrap(),
        ScalarType::Integer(integer_type),
    )
}

fn literal(integer_type: IntegerType, number: u128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Unsigned(number)).unwrap()
}

struct RemainderCast {
    context: PropositionContext,
    source_type: IntegerType,
    target_type: IntegerType,
    root: ScalarTerm,
    target: ScalarTerm,
}

impl RemainderCast {
    fn new() -> Self {
        let source_type = unsigned_type(32);
        let target_type = unsigned_type(8);
        Self {
            context: PropositionContext::from_value_types([
                (ValueId::new(1).unwrap(), ScalarType::Integer(source_type)),
                (ValueId::new(2).unwrap(), ScalarType::Integer(target_type)),
            ])
            .unwrap(),
            source_type,
            target_type,
            root: ScalarTerm::exact_integer_remainder(
                source_type,
                value(1, source_type),
                literal(source_type, 256),
            )
            .unwrap(),
            target: value(2, target_type),
        }
    }

    fn definition(&self) -> Proposition {
        Proposition::Equal(
            self.target.clone(),
            ScalarTerm::IntegerExactCast {
                source_type: self.source_type,
                target_type: self.target_type,
                operand: Box::new(self.root.clone()),
            },
        )
    }

    fn witness(&self) -> IntegerCastChainWitness {
        IntegerCastChainWitness {
            root: self.root.clone(),
            target: self.target.clone(),
            definition_axioms: vec![0],
        }
    }
}

#[test]
fn expression_root_transports_only_independently_proved_endpoints() {
    let fixture = RemainderCast::new();
    let definition = fixture.definition();
    for root_is_left in [false, true] {
        let endpoint = if root_is_left { 42 } else { 1 };
        let relation = |root, endpoint| {
            if root_is_left {
                Proposition::LessOrEqual(root, endpoint)
            } else {
                Proposition::LessOrEqual(endpoint, root)
            }
        };
        let root_bound = relation(fixture.root.clone(), literal(fixture.source_type, endpoint));
        let conclusion = relation(
            fixture.target.clone(),
            literal(fixture.target_type, endpoint),
        );
        let proof = ProofNode {
            conclusion: conclusion.clone(),
            rule: ProofRule::IntegerCastBound {
                root_bound: std::sync::Arc::new(assumption_proof(root_bound.clone(), 0)),
                witness: std::sync::Arc::new(fixture.witness()),
            },
        };
        let acceptance = accept_proof_evidence(
            &fixture.context,
            &conclusion,
            std::slice::from_ref(&root_bound),
            std::slice::from_ref(&definition),
            &proof,
        )
        .expect("the admitted expression's exact bound transports through the cast");
        assert!(matches!(
            acceptance.mathematical_core,
            MathematicalCoreDecision::Judged(_)
        ));
        assert_eq!(acceptance.assumptions.len(), 1);
        assert_eq!(acceptance.assumptions[0].proposition, root_bound);
        assert_eq!(acceptance.semantic_axioms.len(), 1);
        assert_eq!(acceptance.semantic_axioms[0].proposition, definition);
        assert!(
            accept_proof_evidence(
                &fixture.context,
                &conclusion,
                &[],
                std::slice::from_ref(&definition),
                &proof,
            )
            .is_err(),
            "the cast equality cannot supply its own missing root-bound premise"
        );

        let stronger_endpoint = if root_is_left {
            endpoint - 1
        } else {
            endpoint + 1
        };
        let stronger = relation(
            fixture.target.clone(),
            literal(fixture.target_type, stronger_endpoint),
        );
        let stronger_proof = ProofNode {
            conclusion: stronger.clone(),
            rule: proof.rule,
        };
        assert!(
            accept_proof_evidence(
                &fixture.context,
                &stronger,
                &[root_bound],
                std::slice::from_ref(&definition),
                &stronger_proof,
            )
            .is_err(),
            "transport cannot strengthen either endpoint"
        );
    }
}

#[test]
fn expression_root_rejects_unknown_and_mistyped_nested_values() {
    let mut fixture = RemainderCast::new();
    fixture.root = ScalarTerm::exact_integer_remainder(
        fixture.source_type,
        value(9, fixture.source_type),
        literal(fixture.source_type, 256),
    )
    .unwrap();
    assert_eq!(
        check!(&fixture.context => &[fixture.definition()] => &fixture.witness()),
        Err(IntegerCastChainWitnessError::MalformedProposition(
            PropositionError::UnknownValue(ValueId::new(9).unwrap())
        ))
    );

    fixture.root = ScalarTerm::ExactIntegerRemainder {
        scalar_type: fixture.source_type,
        left: Box::new(value(2, fixture.target_type)),
        right: Box::new(literal(fixture.source_type, 256)),
    };
    assert!(matches!(
        check!(&fixture.context => &[fixture.definition()] => &fixture.witness()),
        Err(IntegerCastChainWitnessError::MalformedProposition(_))
    ));

    fixture.root = ScalarTerm::exact_integer_remainder(
        fixture.source_type,
        value(2, fixture.source_type),
        literal(fixture.source_type, 256),
    )
    .unwrap();
    assert!(matches!(
        check!(&fixture.context => &[fixture.definition()] => &fixture.witness()),
        Err(IntegerCastChainWitnessError::MalformedProposition(
            PropositionError::ValueTypeMismatch { .. }
        ))
    ));
}

#[test]
fn expression_root_preserves_cast_identity_policy_and_canonical_order() {
    let fixture = RemainderCast::new();
    let definition = fixture.definition();
    let mut witness = fixture.witness();
    witness.root = ScalarTerm::wrapping_integer_remainder(
        fixture.source_type,
        value(1, fixture.source_type),
        literal(fixture.source_type, 256),
    )
    .unwrap();
    assert_eq!(
        check!(&fixture.context => std::slice::from_ref(&definition) => &witness),
        Err(IntegerCastChainWitnessError::CastChainMismatch(0))
    );

    witness = fixture.witness();
    witness.definition_axioms = vec![0, 0];
    assert_eq!(
        check!(&fixture.context => std::slice::from_ref(&definition) => &witness),
        Err(IntegerCastChainWitnessError::NonCanonicalDefinitionOrder)
    );

    witness = fixture.witness();
    witness.root = ScalarTerm::Boolean(false);
    assert_eq!(
        check_integer_cast_chain_witness(&fixture.context, &[definition], &witness),
        Err(IntegerCastChainWitnessError::RootNotInteger)
    );
}

#[test]
fn expression_root_rejects_cast_targets_nested_in_the_root() {
    let mut fixture = RemainderCast::new();
    let return_to_source = Proposition::Equal(
        value(1, fixture.source_type),
        ScalarTerm::integer_widen(
            fixture.target_type,
            fixture.source_type,
            fixture.target.clone(),
        )
        .unwrap(),
    );
    let mut witness = fixture.witness();
    witness.definition_axioms.push(1);
    witness.target = value(1, fixture.source_type);
    assert_eq!(
        check!(&fixture.context => &[fixture.definition(), return_to_source] => &witness),
        Err(IntegerCastChainWitnessError::CyclicValue(1)),
        "a later cast cannot define a value already used inside the root"
    );

    fixture.root = ScalarTerm::exact_integer_remainder(
        fixture.source_type,
        ScalarTerm::integer_widen(
            fixture.target_type,
            fixture.source_type,
            fixture.target.clone(),
        )
        .unwrap(),
        literal(fixture.source_type, 256),
    )
    .unwrap();
    assert_eq!(
        check!(&fixture.context => &[fixture.definition()] => &fixture.witness()),
        Err(IntegerCastChainWitnessError::CyclicValue(0)),
        "the first cast cannot define a value nested inside the root either"
    );
}

#[test]
fn expression_root_does_not_inherit_source_carrier_truth_bounds() {
    let source_type = unsigned_type(8);
    let target_type = IntegerType::new(IntegerSign::Signed, 16).unwrap();
    let root = ScalarTerm::exact_integer_subtract(
        source_type,
        literal(source_type, 0),
        literal(source_type, 1),
    )
    .unwrap();
    let target = value(1, target_type);
    let context = PropositionContext::from_value_types([(
        ValueId::new(1).unwrap(),
        ScalarType::Integer(target_type),
    )])
    .unwrap();
    let definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::integer_widen(source_type, target_type, root.clone()).unwrap(),
    );
    let witness = IntegerCastChainWitness {
        root,
        target: target.clone(),
        definition_axioms: vec![0],
    };
    let chain = check!(&context => std::slice::from_ref(&definition) => &witness)
        .expect("widening an expression root into a declared value forms a checked chain");
    // Only the declared target `i16` contributes carrier bounds, not the
    // unguarded `u8` expression root (which denotes `-1`).
    assert_eq!(
        chain.surviving_root_interval(),
        Some((i128::from(i16::MIN), i128::from(i16::MAX)))
    );

    let truth = std::sync::Arc::new(ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Primitive(crate::PrimitiveJudgment::Truth),
    });
    let zero_i16 = ScalarTerm::integer(target_type, IntegerValue::Signed(0)).unwrap();
    let max_u8_as_i16 = ScalarTerm::integer(target_type, IntegerValue::Signed(255)).unwrap();
    for unsound_goal in [
        Proposition::LessOrEqual(zero_i16, target.clone()),
        Proposition::LessOrEqual(target.clone(), max_u8_as_i16),
    ] {
        let proof = ProofNode {
            conclusion: unsound_goal.clone(),
            rule: ProofRule::IntegerCastBound {
                root_bound: std::sync::Arc::clone(&truth),
                witness: std::sync::Arc::new(witness.clone()),
            },
        };
        assert!(
            accept_proof_evidence(
                &context,
                &unsound_goal,
                &[],
                std::slice::from_ref(&definition),
                &proof,
            )
            .is_err(),
            "expression root must not assume source carrier truth bound {unsound_goal:?}"
        );
    }

    // Positive twin: the target value's own `i16` carrier bounds still verify.
    let min_i16 =
        ScalarTerm::integer(target_type, IntegerValue::Signed(i128::from(i16::MIN))).unwrap();
    let sound_goal = Proposition::LessOrEqual(min_i16, target);
    let sound_proof = ProofNode {
        conclusion: sound_goal.clone(),
        rule: ProofRule::IntegerCastBound {
            root_bound: truth,
            witness: std::sync::Arc::new(witness),
        },
    };
    accept_proof_evidence(
        &context,
        &sound_goal,
        &[],
        std::slice::from_ref(&definition),
        &sound_proof,
    )
    .expect("target value carrier bound remains derivable");
}
