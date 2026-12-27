// Tests for `ObligationEvidenceSeal` fingerprint sensitivity, iterative deep-proof encoding, and exhaustive `ProofRule`/`PrimitiveJudgment` wire round-trips.

use semantic_vocabulary::EvidenceIdentity;
use terminal_psi::{
    CorrelatedAffineBranchWitness, PrimitiveJudgment, ProofNode, ProofRule, ProofSystemMarker,
};

use super::*;

fn truth() -> ProofNode {
    ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
    }
}

fn seal(proof: ProofNode) -> ObligationEvidenceSeal {
    ObligationEvidenceSeal::seal(
        MachineId::new(1).unwrap(),
        ObligationId::new(2).unwrap(),
        &Proposition::Truth,
        &[],
        &[],
        &ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(2).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof,
        },
    )
    .unwrap()
}

#[test]
fn a_changed_part_no_longer_matches_its_fingerprint() {
    let sealed = seal(truth());
    let parts = sealed.decode_parts().unwrap();
    assert!(sealed.intact().unwrap());
    assert_ne!(sealed.fingerprint, [0; 32]);
    let goal = sealed
        .clone()
        .with_parts(
            &Proposition::Falsehood,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .unwrap();
    assert!(!goal.intact().unwrap());
    let mut changed_assumptions = parts.assumptions.clone();
    changed_assumptions.push(Proposition::Truth);
    let hypotheses = sealed
        .clone()
        .with_parts(
            &parts.goal,
            &changed_assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .unwrap();
    assert!(!hypotheses.intact().unwrap());
    let mut obligation = sealed.clone();
    obligation.obligation = ObligationId::new(3).unwrap();
    assert!(!obligation.intact().unwrap());
    let mut changed_proof = parts.proof_evidence;
    changed_proof.proof = ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::ConjunctionIntroduction(vec![
            std::sync::Arc::new(truth()),
            std::sync::Arc::new(truth()),
        ]),
    };
    let proof_evidence = sealed
        .with_parts(
            &parts.goal,
            &parts.assumptions,
            &parts.axioms,
            &changed_proof,
        )
        .unwrap();
    assert!(!proof_evidence.intact().unwrap());
}

#[test]
fn equal_proof_evidence_encode_equally_and_distinct_rules_do_not() {
    let assumption = |index| ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Assumption { index },
    };
    let axiom = ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::SemanticAxiom { index: 0 },
    };
    assert_eq!(
        canonical_proof_evidence_bytes(&assumption(0)).unwrap(),
        canonical_proof_evidence_bytes(&assumption(0)).unwrap()
    );
    assert_ne!(
        canonical_proof_evidence_bytes(&assumption(0)).unwrap(),
        canonical_proof_evidence_bytes(&assumption(1)).unwrap()
    );
    assert_ne!(
        canonical_proof_evidence_bytes(&assumption(0)).unwrap(),
        canonical_proof_evidence_bytes(&axiom).unwrap()
    );
}

#[test]
fn ordered_rule_fingerprints_cover_each_child_order_and_family() {
    let leaf = |index| ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Assumption { index },
    };
    let mut encodings = Vec::new();
    for meaning in [false, true] {
        let children = vec![std::sync::Arc::new(leaf(0)), std::sync::Arc::new(leaf(1))];
        let proof = ProofNode {
            conclusion: Proposition::Truth,
            rule: if meaning {
                ProofRule::FloatMeaningNormalization(children)
            } else {
                ProofRule::IeeeFloatOrderChain(children)
            },
        };
        let original = canonical_proof_evidence_bytes(&proof).unwrap();
        encodings.push(original.clone());
        for position in 0..2 {
            let mut changed = proof.clone();
            let (ProofRule::IeeeFloatOrderChain(children)
            | ProofRule::FloatMeaningNormalization(children)) = &mut changed.rule
            else {
                unreachable!()
            };
            std::sync::Arc::make_mut(&mut children[position]).rule =
                ProofRule::Assumption { index: 7 };
            assert_ne!(canonical_proof_evidence_bytes(&changed).unwrap(), original);
        }
        let mut reversed = proof.clone();
        let (ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children)) = &mut reversed.rule
        else {
            unreachable!()
        };
        children.reverse();
        assert_ne!(canonical_proof_evidence_bytes(&reversed).unwrap(), original);
        let mut shorter = proof;
        let (ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children)) = &mut shorter.rule
        else {
            unreachable!()
        };
        children.pop();
        assert_ne!(canonical_proof_evidence_bytes(&shorter).unwrap(), original);
    }
    assert_ne!(encodings[0], encodings[1]);
    let mut closed = leaf(0);
    closed.rule = ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation);
    let encoded = canonical_proof_evidence_bytes(&closed).unwrap();
    closed.rule = ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation);
    assert_ne!(canonical_proof_evidence_bytes(&closed).unwrap(), encoded);
}

#[test]
fn integer_float_exact_fingerprint_keeps_source_target_and_rule() {
    use semantic_vocabulary::{
        IeeeFloatFormat, IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId,
    };
    let goal = |raw, target| Proposition::IntegerIeeeFloatExact {
        source: ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        ),
        target,
    };
    let proof = |conclusion, rule| ProofNode { conclusion, rule };
    let original = canonical_proof_evidence_bytes(&proof(
        goal(1, IeeeFloatFormat::Binary64),
        ProofRule::IntegerFloatExact,
    ))
    .unwrap();
    for changed in [
        proof(
            goal(2, IeeeFloatFormat::Binary64),
            ProofRule::IntegerFloatExact,
        ),
        proof(
            goal(1, IeeeFloatFormat::Binary32),
            ProofRule::IntegerFloatExact,
        ),
        proof(
            goal(1, IeeeFloatFormat::Binary64),
            ProofRule::Primitive(PrimitiveJudgment::Truth),
        ),
    ] {
        assert_ne!(canonical_proof_evidence_bytes(&changed).unwrap(), original);
    }
}

#[test]
fn integer_conversion_fingerprint_keeps_each_premise_and_form() {
    let leaf = |index| {
        std::sync::Arc::new(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Assumption { index },
        })
    };
    let proof = |first, second: Option<usize>| ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::FloatIntegerConversion {
            premise: leaf(first),
            computed: second.map(leaf),
        },
    };
    let original = canonical_proof_evidence_bytes(&proof(0, Some(1))).unwrap();
    for changed in [
        proof(7, Some(1)),
        proof(0, Some(7)),
        proof(1, Some(0)),
        proof(0, None),
    ] {
        assert_ne!(canonical_proof_evidence_bytes(&changed).unwrap(), original);
    }
    let mut closed = proof(0, None);
    closed.rule = ProofRule::Primitive(PrimitiveJudgment::ClosedFloatIntegerRelation);
    let integer = canonical_proof_evidence_bytes(&closed).unwrap();
    closed.rule = ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation);
    assert_ne!(canonical_proof_evidence_bytes(&closed).unwrap(), integer);
}

#[test]
fn a_deep_proof_evidence_encodes_without_host_stack_recursion() {
    std::thread::spawn(|| {
        let mut proof = truth();
        for _ in 0..4096 {
            proof = ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::EqualitySymmetry {
                    equality: std::sync::Arc::new(proof),
                },
            };
        }
        let bytes = canonical_proof_evidence_bytes(&proof).unwrap();
        assert_eq!(&bytes[..4], &4097_u32.to_le_bytes());
        assert_eq!(canonical_proof_evidence_bytes(&proof).unwrap(), bytes);
    })
    .join()
    .expect("proof evidence encoding uses an explicit stack");
}

#[test]
fn shared_conjunctions_publish_every_citation_of_the_whole_premise() {
    let children = [Proposition::Truth, Proposition::Falsehood];
    let premise = std::sync::Arc::new(ProofNode {
        conclusion: Proposition::Conjunction(children.to_vec()),
        rule: ProofRule::Assumption { index: 0 },
    });
    let projections = children
        .into_iter()
        .enumerate()
        .map(|(conjunct, conclusion)| {
            std::sync::Arc::new(ProofNode {
                conclusion,
                rule: ProofRule::ConjunctionElimination {
                    conjunction: premise.clone(),
                    conjunct,
                },
            })
        })
        .collect();
    let proof = ProofNode {
        conclusion: premise.conclusion.clone(),
        rule: ProofRule::ConjunctionIntroduction(projections),
    };
    let bytes = canonical_proof_evidence_bytes(&proof).unwrap();
    // The root, both selections and both uses of the premise each get a row.
    assert_eq!(&bytes[..4], &5_u32.to_le_bytes());
}

fn envelope(proof: ProofNode) -> ProofEvidenceEnvelope {
    ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(7).unwrap(),
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    }
}

fn encoded_envelope(proof_evidence: &ProofEvidenceEnvelope) -> Vec<u8> {
    use crate::wire_fields::Field;
    let mut writer = Writer::default();
    ProofEvidence::write(&mut writer, proof_evidence).unwrap();
    writer.finish()
}

/// The writer's tag for each rule. Neither match has a wildcard, so a new
/// `ProofRule` or `PrimitiveJudgment` stops this test compiling until it
/// is named here and listed in the round trip below, which then fails if
/// the reader has no arm for it.
fn rule_tag(rule: &ProofRule) -> u8 {
    match rule {
        ProofRule::ValueEqualityTransport { .. } => 0,
        ProofRule::PredicateDenotation { .. } => 1,
        ProofRule::Primitive(_) => 2,
        ProofRule::SemanticAxiom { .. } => 3,
        ProofRule::Assumption { .. } => 4,
        ProofRule::ConjunctionIntroduction(_) => 5,
        ProofRule::ConjunctionElimination { .. } => 6,
        ProofRule::DisjunctionIntroduction { .. } => 7,
        ProofRule::DisjunctionElimination { .. } => 8,
        ProofRule::ImplicationIntroduction { .. } => 9,
        ProofRule::ImplicationElimination { .. } => 10,
        ProofRule::EqualityTransitivity { .. } => 11,
        ProofRule::EqualitySymmetry { .. } => 12,
        ProofRule::IntegerOrderWeakening { .. } => 13,
        ProofRule::IntegerOrderDiscreteness { .. } => 14,
        ProofRule::IntegerMathOrderTranslation { .. } => 15,
        ProofRule::IntegerOrderAntisymmetry { .. } => 16,
        ProofRule::IntegerSubtractOrder { .. } => 17,
        ProofRule::IntegerAddOrder { .. } => 18,
        ProofRule::IntegerSubtractAntitone { .. } => 19,
        ProofRule::IntegerLessOrEqualTransitivity { .. } => 20,
        ProofRule::IntegerStrictOrderTransitivity { .. } => 21,
        ProofRule::IntegerOrderSubstitution { .. } => 22,
        ProofRule::IntegerAffineBound { .. } => 23,
        ProofRule::IntegerExactAddDefinitionBound { .. } => 24,
        ProofRule::IntegerExactSubtractDefinitionBound { .. } => 25,
        ProofRule::IntegerCastBound { .. } => 26,
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => 27,
        ProofRule::IntegerPowerOfTwoOrder { .. } => 28,
        ProofRule::IeeeFloatOrderChain(_) => 29,
        ProofRule::FloatMeaningNormalization(_) => 30,
        ProofRule::FloatIntegerConversion { .. } => 31,
        ProofRule::IntegerFloatExact => 32,
        ProofRule::StructuralCaseExhaustion => 33,
        ProofRule::IntegerMultiplyOrder { .. } => 34,
        ProofRule::IntegerMathRemainderZero(_) => 35,
    }
}

fn judgment_tag(judgment: PrimitiveJudgment) -> u8 {
    match judgment {
        PrimitiveJudgment::Truth => 0,
        PrimitiveJudgment::ReflexiveEquality => 1,
        PrimitiveJudgment::ClosedIntegerRelation => 2,
        PrimitiveJudgment::IntegerCarrierBound => 3,
        PrimitiveJudgment::ClosedIeeeFloatRelation => 4,
        PrimitiveJudgment::ClosedFloatIntegerRelation => 5,
    }
}

fn assert_every_rule_and_judgment_is_listed(rules: &[ProofRule]) {
    let mut tags = rules.iter().map(rule_tag).collect::<Vec<_>>();
    tags.sort_unstable();
    tags.dedup();
    assert_eq!(tags, (0..=35).collect::<Vec<u8>>(), "a rule is missing");
    let mut judgments = rules
        .iter()
        .filter_map(|rule| {
            if let ProofRule::Primitive(judgment) = rule {
                Some(judgment_tag(*judgment))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    judgments.sort_unstable();
    judgments.dedup();
    assert_eq!(
        judgments,
        (0..=5).collect::<Vec<u8>>(),
        "a judgment is missing"
    );
}

#[test]
fn complete_proof_evidence_rules_and_witness_fields_round_trip() {
    use crate::wire_fields::Field;
    use terminal_psi::{
        CorrelatedAffineStepWitness, IntegerAffineWitness, IntegerCastChainWitness,
        IntegerCorrelatedForbiddenRootWitness,
    };
    let scalar = semantic_vocabulary::ScalarTerm::value(
        semantic_vocabulary::ValueId::new(3).unwrap(),
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        ),
    );
    let branch = || CorrelatedAffineBranchWitness {
        root: scalar.clone(),
        target: scalar.clone(),
        steps: vec![
            CorrelatedAffineStepWitness {
                definition_axiom: 2,
                literal_axiom: Some(4),
            },
            CorrelatedAffineStepWitness {
                definition_axiom: 5,
                literal_axiom: None,
            },
        ],
    };
    let child = || std::sync::Arc::new(truth());
    let rules = vec![
        ProofRule::ValueEqualityTransport {
            premise: child(),
            equalities: vec![child(), child()],
        },
        ProofRule::PredicateDenotation { premise: child() },
        ProofRule::Primitive(PrimitiveJudgment::Truth),
        ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
        ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
        ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation),
        ProofRule::Primitive(PrimitiveJudgment::ClosedFloatIntegerRelation),
        ProofRule::SemanticAxiom { index: 9 },
        ProofRule::Assumption { index: 11 },
        ProofRule::ConjunctionIntroduction(vec![child(), child()]),
        ProofRule::ConjunctionElimination {
            conjunction: child(),
            conjunct: 1,
        },
        ProofRule::DisjunctionIntroduction {
            disjunct: child(),
            index: 2,
        },
        ProofRule::DisjunctionElimination {
            disjunction: child(),
            branches: vec![child(), child()],
        },
        ProofRule::ImplicationIntroduction { body: child() },
        ProofRule::ImplicationElimination {
            implication: child(),
            premise: child(),
        },
        ProofRule::EqualityTransitivity {
            left_equals_middle: child(),
            middle_equals_right: child(),
        },
        ProofRule::EqualitySymmetry { equality: child() },
        ProofRule::IntegerOrderWeakening { relation: child() },
        ProofRule::IntegerOrderDiscreteness { relation: child() },
        ProofRule::IntegerMathOrderTranslation {
            relation: child(),
            addend: std::sync::Arc::new(
                semantic_vocabulary::IntegerMathTerm::embed(scalar.clone()).unwrap(),
            ),
        },
        ProofRule::IntegerOrderAntisymmetry {
            forward: child(),
            backward: child(),
        },
        ProofRule::IntegerSubtractOrder {
            difference: child(),
            positive: child(),
        },
        ProofRule::IntegerAddOrder {
            sum: child(),
            positive: child(),
        },
        ProofRule::IntegerSubtractAntitone {
            smaller: child(),
            larger: child(),
            order: child(),
        },
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: child(),
            middle_less_or_equal_right: child(),
        },
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: child(),
            middle_to_right: child(),
        },
        ProofRule::IntegerOrderSubstitution {
            relation: child(),
            equality: child(),
            endpoint: 1,
        },
        ProofRule::IntegerAffineBound {
            root_bound: child(),
            witness: std::sync::Arc::new(IntegerAffineWitness {
                root: scalar.clone(),
                target: scalar.clone(),
                definition_axioms: vec![1, 3],
                literal_axioms: vec![None, Some(2)],
            }),
        },
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound: child(),
            right_bound: child(),
            definition_axiom: 7,
        },
        ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: child(),
            right_bound: child(),
            definition_axiom: 8,
        },
        ProofRule::IntegerCastBound {
            root_bound: child(),
            witness: std::sync::Arc::new(IntegerCastChainWitness {
                root: scalar.clone(),
                target: scalar.clone(),
                definition_axioms: vec![2, 6],
            }),
        },
        ProofRule::IntegerCorrelatedForbiddenRoots {
            witness: std::sync::Arc::new(IntegerCorrelatedForbiddenRootWitness {
                dividend: branch(),
                divisor: branch(),
                definition_axiom_count: 12,
                lower_bound_axiom: 8,
                upper_bound_axiom: 9,
                conclusion: Proposition::Falsehood,
            }),
        },
        ProofRule::IntegerPowerOfTwoOrder { order: child() },
        ProofRule::IeeeFloatOrderChain(vec![child(), child()]),
        ProofRule::FloatMeaningNormalization(vec![child(), child()]),
        ProofRule::FloatIntegerConversion {
            premise: child(),
            computed: None,
        },
        ProofRule::FloatIntegerConversion {
            premise: child(),
            computed: Some(child()),
        },
        ProofRule::IntegerFloatExact,
        ProofRule::StructuralCaseExhaustion,
        ProofRule::IntegerMultiplyOrder {
            nonnegative: child(),
            relation: child(),
        },
        ProofRule::IntegerMathRemainderZero(vec![child(), child()]),
    ];
    assert_every_rule_and_judgment_is_listed(&rules);
    for rule in rules {
        // This checks wire preservation, independently of kernel validity.
        let original = envelope(ProofNode {
            conclusion: Proposition::Truth,
            rule,
        });
        let bytes = encoded_envelope(&original);
        let mut reader = Reader::new(&bytes);
        let recovered = ProofEvidence::read(&mut reader).unwrap();
        assert_eq!(reader.remaining(), 0);
        assert_eq!(recovered, original);
        assert_eq!(encoded_envelope(&recovered), bytes);
    }
}

#[test]
fn proof_evidence_decoder_rejects_marker_and_noncanonical_child_references() {
    use crate::wire_fields::Field;
    let mut bytes = encoded_envelope(&envelope(ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(truth()),
        },
    }));
    bytes[8..10].copy_from_slice(&0_u16.to_le_bytes());
    assert!(ProofEvidence::read(&mut Reader::new(&bytes)).is_err());
    let mut bytes = encoded_envelope(&envelope(ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(truth()),
        },
    }));
    let last = bytes.len() - 4;
    bytes[last..].copy_from_slice(&1_u32.to_le_bytes());
    assert!(matches!(
        ProofEvidence::read(&mut Reader::new(&bytes)),
        Err(CodecError::TermTableForwardReference(_))
    ));
    let mut bytes = encoded_envelope(&envelope(ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::ConjunctionIntroduction(vec![
            std::sync::Arc::new(truth()),
            std::sync::Arc::new(truth()),
        ]),
    }));
    let last = bytes.len() - 4;
    bytes[last..].copy_from_slice(&0_u32.to_le_bytes());
    assert!(matches!(
        ProofEvidence::read(&mut Reader::new(&bytes)),
        Err(CodecError::NonCanonicalTermTable(_))
    ));
}

#[test]
fn online_oracle_verifier_matches_proof_node_and_rejects_tampered_bitstreams() {
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, PropositionContext, ScalarTerm, ScalarType, ValueId,
    };
    use std::sync::Arc;

    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let val_a = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_ty));
    let val_b = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u64_ty));
    let lit_10 = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(10)).unwrap();

    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(u64_ty)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u64_ty)),
    ])
    .unwrap();

    // Multi-rule proof: a < b, b <= 10 |- a <= 10 (via IntegerOrderWeakening + IntegerStrictOrderTransitivity)
    let a_lt_b = Proposition::LessThan(val_a.clone(), val_b.clone());
    let b_le_10 = Proposition::LessOrEqual(val_b.clone(), lit_10.clone());
    let a_lt_10 = Proposition::LessThan(val_a.clone(), lit_10.clone());
    let goal = Proposition::LessOrEqual(val_a, lit_10);
    let assumptions = vec![a_lt_b.clone(), b_le_10.clone()];
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::IntegerOrderWeakening {
            relation: Arc::new(ProofNode {
                conclusion: a_lt_10,
                rule: ProofRule::IntegerStrictOrderTransitivity {
                    left_to_middle: Arc::new(ProofNode {
                        conclusion: a_lt_b,
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    middle_to_right: Arc::new(ProofNode {
                        conclusion: b_le_10,
                        rule: ProofRule::Assumption { index: 1 },
                    }),
                },
            }),
        },
    };
    let envelope = ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(7).unwrap(),
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    };

    let seal = ObligationEvidenceSeal::seal(
        MachineId::new(1).unwrap(),
        ObligationId::new(9).unwrap(),
        &goal,
        &assumptions,
        &[],
        &envelope,
    )
    .unwrap();

    let decoded = seal.decode_hypotheses_and_oracle().unwrap();
    assert_eq!(decoded.assumptions, assumptions);
    assert!(decoded.axioms.is_empty());
    // Both conclusions of `IntegerOrderWeakening` and `IntegerStrictOrderTransitivity`
    // right child + root goal are synthesized; `Assumption` uses 1 bit; 0 literal bytes!
    assert_eq!(decoded.literal_bytes.len(), 0);

    let online_route = ObligationEvidenceSeal::verify_oracle_streams_online(
        &context,
        &goal,
        &decoded.assumptions,
        &decoded.axioms,
        &decoded.axioms,
        decoded.identity,
        decoded.proof_system_marker,
        decoded.bit_bytes,
        decoded.literal_bytes,
    )
    .expect("online oracle verifier must accept valid proof");
    let tree_route = terminal_semantics::proof_admission::verify_proof_evidence_borrowed(
        &context,
        &goal,
        &assumptions,
        &[],
        envelope.as_ref(),
    )
    .expect("tree verifier must accept valid proof");
    assert_eq!(online_route, tree_route);

    // Every truncation of oracle bit_bytes fails closed.
    for cut in 0..decoded.bit_bytes.len() {
        assert!(
            ObligationEvidenceSeal::verify_oracle_streams_online(
                &context,
                &goal,
                &decoded.assumptions,
                &decoded.axioms,
                &decoded.axioms,
                decoded.identity,
                decoded.proof_system_marker,
                &decoded.bit_bytes[..cut],
                decoded.literal_bytes,
            )
            .is_err(),
            "truncated oracle bitstream at {cut} must fail closed"
        );
    }

    // Every single-bit flip in oracle bit_bytes fails closed at the kernel!
    for byte_idx in 0..decoded.bit_bytes.len() {
        for bit in 0..8u8 {
            let mut flipped = decoded.bit_bytes.to_vec();
            flipped[byte_idx] ^= 1 << bit;
            assert!(
                ObligationEvidenceSeal::verify_oracle_streams_online(
                    &context,
                    &goal,
                    &decoded.assumptions,
                    &decoded.axioms,
                    &decoded.axioms,
                    decoded.identity,
                    decoded.proof_system_marker,
                    &flipped,
                    decoded.literal_bytes,
                )
                .is_err(),
                "bit-flip at byte {byte_idx} bit {bit} must fail closed"
            );
        }
    }

    // Trailing garbage byte in either stream fails closed.
    let mut extra_bits = decoded.bit_bytes.to_vec();
    extra_bits.push(0);
    assert!(
        ObligationEvidenceSeal::verify_oracle_streams_online(
            &context,
            &goal,
            &decoded.assumptions,
            &decoded.axioms,
            &decoded.axioms,
            decoded.identity,
            decoded.proof_system_marker,
            &extra_bits,
            decoded.literal_bytes,
        )
        .is_err()
    );

    let mut extra_lits = decoded.literal_bytes.to_vec();
    extra_lits.push(0);
    assert!(
        ObligationEvidenceSeal::verify_oracle_streams_online(
            &context,
            &goal,
            &decoded.assumptions,
            &decoded.axioms,
            &decoded.axioms,
            decoded.identity,
            decoded.proof_system_marker,
            decoded.bit_bytes,
            &extra_lits,
        )
        .is_err()
    );

    // Goal substitution with the same oracle bitstream fails closed.
    assert!(
        ObligationEvidenceSeal::verify_oracle_streams_online(
            &context,
            &Proposition::Falsehood,
            &decoded.assumptions,
            &decoded.axioms,
            &decoded.axioms,
            decoded.identity,
            decoded.proof_system_marker,
            decoded.bit_bytes,
            decoded.literal_bytes,
        )
        .is_err()
    );
}
